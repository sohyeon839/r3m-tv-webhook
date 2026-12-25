"""투빗(Toobit) USDT-M 선물 미러 매매.

OKX 봇이 신호를 받아 진입 조건(실제 진입 꺼짐·방향 필터·멈춤 설정·BTC 급변동)을 통과하면,
같은 신호·같은 크기·같은 익절/손절 거리로 투빗에도 진입한다.
투빗 포지션은 따로 관리한다: 본절(+1.2%), 절반 익절(+1.2%), 단계 손절(+2% → +1% 확보),
동시 포지션 한도, 하루 손실 한도, 종료 알림과 투빗 성적.

API 키는 Railway Variables의 TOOBIT_API_KEY / TOOBIT_API_SECRET 로만 넣는다 (코드·채팅에 쓰지 않기).
"""
from __future__ import annotations

import hashlib
import hmac
import logging
import math
import threading
import time
import urllib.parse
from datetime import datetime, timedelta, timezone
from typing import Callable, Optional

import requests

log = logging.getLogger("toobit")
KST = timezone(timedelta(hours=9))

BASE_URL = "https://api.toobit.com"

# ---------------------------------------------------------------- 설정
ENABLED = True               # 키가 있을 때만 실제로 켜짐
MAX_POSITIONS = 6            # 투빗 봇 포지션 동시 최대 (BTC 클러스터 제외)
DAILY_LOSS_USD = 50.0        # 투빗 하루 손실 한도 (한국시간 0시 초기화)
MARGIN_TYPE = "CROSS"
MANAGE_POLL_SEC = 5
CLOSE_POLL_SEC = 30

BE_TRIGGER = 0.012           # +1.2% → 손절을 진입가로 (본절)
BE_BUFFER = 0.001
PARTIAL_TRIGGER = 0.012      # +1.2% → 절반 익절
PARTIAL_RATIO = 0.5
STEP_TRIGGER = 0.020         # +2% → 손절을 +1% 자리로
STEP_LOCK = 0.010


class ToobitError(Exception):
    pass


class ToobitClient:
    def __init__(self, key: str, secret: str):
        self.key, self.secret = key, secret
        self._contracts: dict = {}
        self._contracts_t = 0.0
        self._lev_done: set = set()

    # 서명: 쿼리 문자열 전체를 HMAC-SHA256 (바이낸스 방식), 헤더 X-BB-APIKEY
    def _req(self, method: str, path: str, params: Optional[dict] = None, signed: bool = True):
        params = {k: v for k, v in (params or {}).items() if v is not None}
        if signed:
            params["timestamp"] = int(time.time() * 1000)
            params.setdefault("recvWindow", 5000)
            qs = urllib.parse.urlencode(params)
            sig = hmac.new(self.secret.encode(), qs.encode(), hashlib.sha256).hexdigest()
            qs += "&signature=" + sig
        else:
            qs = urllib.parse.urlencode(params)
        url = BASE_URL + path + (("?" + qs) if qs else "")
        headers = {"X-BB-APIKEY": self.key} if signed else {}
        resp = requests.request(method, url, headers=headers, timeout=15)
        try:
            data = resp.json()
        except ValueError:
            raise ToobitError(f"HTTP {resp.status_code}: {resp.text[:200]}")
        if isinstance(data, dict) and "code" in data and data.get("code") not in (0, 200, "0", "200") and "msg" in data:
            raise ToobitError(f"{data.get('code')}: {data.get('msg')}")
        if resp.status_code >= 400:
            raise ToobitError(f"HTTP {resp.status_code}: {str(data)[:200]}")
        if isinstance(data, dict) and "data" in data and data.get("code") in (0, 200, "0", "200"):
            return data["data"]
        return data

    # ---------------------------------------------------------- 시장 정보
    def contracts(self) -> dict:
        if not self._contracts or time.time() - self._contracts_t > 3600:
            info = self._req("GET", "/api/v1/exchangeInfo", signed=False)
            out = {}
            for c in info.get("contracts", []) or []:
                if c.get("quoteAsset") != "USDT" or c.get("status") != "TRADING":
                    continue
                f = {x.get("filterType"): x for x in c.get("filters", []) or []}
                out[c["symbol"]] = {
                    "mult": float(c.get("contractMultiplier") or 1),
                    "tick": float((f.get("PRICE_FILTER") or {}).get("tickSize") or 0) or None,
                    "min_qty": float((f.get("LOT_SIZE") or {}).get("minQty") or 0),   # 코인 단위
                    "step": float((f.get("LOT_SIZE") or {}).get("stepSize") or 0),    # 코인 단위
                }
            if out:
                self._contracts, self._contracts_t = out, time.time()
        return self._contracts

    def price(self, symbol: str) -> float:
        d = self._req("GET", "/quote/v1/contract/ticker/price", {"symbol": symbol}, signed=False)
        row = d[0] if isinstance(d, list) else d
        return float(row["p"])

    def round_px(self, symbol: str, px: float) -> str:
        tick = (self.contracts().get(symbol) or {}).get("tick")
        if not tick:
            return f"{px:.6g}"
        n = round(px / tick) * tick
        dec = max(0, -int(math.floor(math.log10(tick)))) if tick < 1 else 0
        return f"{n:.{dec}f}"

    def contracts_for(self, symbol: str, notional: float, px: float) -> int:
        c = self.contracts()[symbol]
        coins = notional / px
        n = int(math.floor(coins / c["mult"] + 1e-9))
        min_n = int(math.ceil((c["min_qty"] or 0) / c["mult"] - 1e-9)) if c["mult"] else 1
        return n if n >= max(1, min_n) else 0

    # ---------------------------------------------------------- 계좌
    def balance(self) -> dict:
        d = self._req("GET", "/api/v1/futures/balance")
        rows = d if isinstance(d, list) else [d]
        for r in rows:
            if r.get("coin") == "USDT" or r.get("asset") == "USDT":
                return {"balance": float(r.get("balance") or 0), "available": float(r.get("availableBalance") or 0),
                        "upl": float(r.get("crossUnRealizedPnl") or 0)}
        return {"balance": 0.0, "available": 0.0, "upl": 0.0}

    def positions(self) -> list:
        d = self._req("GET", "/api/v1/futures/positions")
        rows = d if isinstance(d, list) else []
        return [r for r in rows if abs(float(r.get("position") or 0)) > 0]

    def open_tpsl(self) -> dict:
        """걸려 있는 익절·손절 주문 (수동으로 건 것 포함) → {(심볼, LONG/SHORT): {"tp": 가격, "sl": 가격}}. 15초 캐시"""
        now = time.time()
        if getattr(self, "_tpsl_cache", None) and now - self._tpsl_cache[0] < 15:
            return self._tpsl_cache[1]
        d = self._req("GET", "/api/v2/futures/open-algo-orders", {"stopCategory": "STOP_PROFIT_LOSS", "limit": 500})
        rows = d if isinstance(d, list) else ((d or {}).get("list") or (d or {}).get("rows") or [])
        out: dict = {}
        for r in rows:
            ps = r.get("positionSide") or ("LONG" if str(r.get("side", "")).startswith("SELL") else "SHORT")
            key = (r.get("symbol"), ps)
            try:
                px = float(r.get("stopPrice") or 0)
            except (TypeError, ValueError):
                continue
            if not px:
                continue
            kind = "tp" if r.get("stopOrderType") == "TAKE_PROFIT" else "sl"
            out.setdefault(key, {})[kind] = px
        self._tpsl_cache = (now, out)
        return out

    def history_positions(self, symbol: str, limit: int = 5) -> list:
        d = self._req("GET", "/api/v1/futures/historyPositions", {"symbol": symbol, "limit": limit})
        return d if isinstance(d, list) else []

    def prepare(self, symbol: str, leverage: int) -> None:
        key = (symbol, leverage)
        if key in self._lev_done:
            return
        try:
            self._req("POST", "/api/v1/futures/marginType", {"symbol": symbol, "marginType": MARGIN_TYPE})
        except ToobitError as e:
            log.info("투빗 %s 마진 방식 설정 건너뜀: %s", symbol, e)
        self._req("POST", "/api/v1/futures/leverage", {"symbol": symbol, "leverage": int(leverage)})
        self._lev_done.add(key)

    def market_open(self, symbol: str, side: str, qty: int, tp: Optional[float], sl: float) -> dict:
        return self._req("POST", "/api/v1/futures/order", {
            "symbol": symbol, "side": "BUY_OPEN" if side == "L" else "SELL_OPEN",
            "type": "LIMIT", "priceType": "MARKET", "quantity": int(qty),
            "newClientOrderId": f"zbot{int(time.time() * 1000)}",
            "takeProfit": self.round_px(symbol, tp) if tp else None,
            "stopLoss": self.round_px(symbol, sl),
        })

    def market_close(self, symbol: str, side: str, qty: int) -> dict:
        return self._req("POST", "/api/v1/futures/order", {
            "symbol": symbol, "side": "SELL_CLOSE" if side == "L" else "BUY_CLOSE",
            "type": "LIMIT", "priceType": "MARKET", "quantity": int(qty),
            "newClientOrderId": f"zbotc{int(time.time() * 1000)}",
        })

    def set_stop(self, symbol: str, side: str, tp: Optional[float], sl: float) -> None:
        self._req("POST", "/api/v1/futures/position/trading-stop", {
            "symbol": symbol, "side": "LONG" if side == "L" else "SHORT",
            "takeProfit": self.round_px(symbol, tp) if tp else None,
            "stopLoss": self.round_px(symbol, sl),
        })


def to_toobit_symbol(okx_inst: str) -> str:
    """'SOL-USDT-SWAP' → 'SOL-SWAP-USDT'"""
    base = okx_inst.replace("-USDT-SWAP", "").replace("-SWAP", "").replace("-USDT", "")
    return f"{base}-SWAP-USDT"


class ToobitMirror:
    def __init__(self, key: str, secret: str, state: dict, lock, save: Callable, notify: Callable):
        self.c = ToobitClient(key, secret)
        self.state, self.lock, self.save, self.notify = state, lock, save, notify

    # ---------------------------------------------------------- 상태
    def _st(self) -> dict:
        st = self.state.setdefault("toobit", {})
        st.setdefault("positions", {})
        st.setdefault("cum", {"win": 0, "loss": 0, "pnl": 0.0})
        today = datetime.now(KST).strftime("%Y-%m-%d")
        d = st.setdefault("daily", {"date": today, "pnl": 0.0, "win": 0, "loss": 0, "notified": False})
        if d.get("date") != today:
            st["daily"] = {"date": today, "pnl": 0.0, "win": 0, "loss": 0, "notified": False}
        return st

    def _day(self, date: str) -> dict:
        j = self._st().setdefault("journal", {})
        return j.setdefault(date, {"win": 0, "be": 0, "loss": 0, "pnl": 0.0, "by_source": {},
                                   "start_eq": None, "end_eq": None})

    def snapshot(self) -> None:
        """투빗 잔고를 기록지용으로 저장 (시작 잔고·0시 잔액·실제 잔고 카드)"""
        b = self.c.balance()
        today = datetime.now(KST).strftime("%Y-%m-%d")
        with self.lock:
            st = self._st()
            if not st.get("start_balance"):
                st["start_balance"] = round(b["balance"] - b["upl"], 2)
                st["journal_start"] = today
            day = self._day(today)
            total = round(b["balance"], 2)
            if day.get("start_total") is None:
                day["start_total"] = total
            day["end_total"] = total
            st["last_account"] = {"eq": total, "upl": round(b["upl"], 2), "bot_upl": round(b["upl"], 2),
                                  "t": int(time.time() * 1000)}
            self.save()

    def positions_snapshot(self) -> dict:
        """실시간 포지션 화면용 (OKX 화면과 같은 모양)"""
        raw = self.c.positions()
        try:
            b = self.c.balance()
        except Exception:  # noqa: BLE001
            b = None
        with self.lock:
            tracked = {k: dict(v) for k, v in self._st()["positions"].items()}
        try:
            live_tpsl = self.c.open_tpsl()
        except Exception as e:  # noqa: BLE001
            log.info("투빗 익절·손절 주문 조회 실패: %s", e)
            live_tpsl = {}

        def f(x):
            try:
                return float(x)
            except (TypeError, ValueError):
                return None
        items = []
        for p in raw:
            sym = p.get("symbol", "")
            side = "L" if p.get("side") == "LONG" else "S"
            e = tracked.get(sym) or {}
            is_bot = bool(e) and e.get("side") == side and not e.get("pending")
            avg, mark = f(p.get("avgPrice")), f(p.get("markPrice")) or f(p.get("lastPrice"))
            mv = None
            if avg and mark:
                mv = (mark - avg) / avg * 100 * (1 if side == "L" else -1)
            pr = f(p.get("profitRate"))
            items.append({
                "inst": sym.replace("-SWAP-USDT", ""), "side": side, "sz": f(p.get("position")),
                "avg": avg, "mark": mark, "upl": f(p.get("unrealizedPnL")) or 0.0,
                "roe": (pr * 100 if pr is not None and abs(pr) < 50 else pr) or 0.0,
                "lever": f(p.get("leverage")), "liq": f(p.get("flp")), "margin": f(p.get("margin")),
                "notional": f(p.get("positionValue")), "bot": is_bot,
                "src": (e.get("src") or "자동") if is_bot else "수동",
                "tp": (live_tpsl.get((sym, p.get("side"))) or {}).get("tp") or (e.get("tp") if is_bot else None),
                "sl": (live_tpsl.get((sym, p.get("side"))) or {}).get("sl") or (e.get("sl") if is_bot else None),
                "be": bool(e.get("be")) and not e.get("hands_off"), "partial": bool(e.get("partial")) and not e.get("hands_off"),
                "step": False, "step_ok": False, "opened": e.get("t"), "move": mv,
            })
        items.sort(key=lambda x: -abs(x["upl"]))
        return {"t": int(time.time() * 1000), "items": items,
                "upl_total": round(sum(x["upl"] for x in items), 2),
                "upl_bot": round(sum(x["upl"] for x in items if x["bot"]), 2),
                "cash": b["balance"] if b else None,                       # 실현 잔고 (포지션 닫혀야 바뀜)
                "eq": (b["balance"] + sum(x["upl"] for x in items)) if b else None}   # 평가 잔고 (미실현 포함)

    def summary_line(self) -> str:
        with self.lock:
            st = self._st()
            d, c = st["daily"], st["cum"]
            n = len(st["positions"])
        return (f"🟣 투빗: 오늘 {d['win']}승 {d['loss']}패 {d['pnl']:+.2f} · 누적 {c['win']}승 {c['loss']}패 "
                f"{c['pnl']:+.2f} · 열린 포지션 {n}개")

    def report_text(self, status_lines: str = "") -> str:
        """정기 리포트 본문 (투빗 기준)"""
        b = self.c.balance()
        pos = self.c.positions()
        try:
            self.snapshot()
        except Exception:  # noqa: BLE001
            pass
        with self.lock:
            st = self._st()
            d, c = dict(st["daily"]), dict(st["cum"])
            tracked = set(st["positions"])
        n = c["win"] + c["loss"]
        rate = c["win"] / n * 100 if n else 0
        room = DAILY_LOSS_USD + d["pnl"] if DAILY_LOSS_USD else None
        lines = []
        for p in pos:
            sym = p.get("symbol", "")
            side = "🟢 롱" if p.get("side") == "LONG" else "🔴 숏"
            tag = "" if sym in tracked else " (수동)"
            lines.append(f"{side} {sym.replace('-SWAP-USDT', '')}{tag}\n"
                         f"   수량: {p.get('position')} | 손익: {float(p.get('unrealizedPnL') or 0):+.2f} USDT")
        upl = b["upl"] or sum(float(p.get("unrealizedPnL") or 0) for p in pos)
        stop_line = ""
        if DAILY_LOSS_USD:
            stop_line = (f"\n🧯 오늘 멈춤 기준: 손익 -{DAILY_LOSS_USD:.0f} USDT 되면 중지"
                         f"\n    (지금 {d['pnl']:+.2f} → 앞으로 {max(room, 0):.2f} 더 잃으면 멈춤)")
            if d["pnl"] <= -DAILY_LOSS_USD:
                stop_line += "\n⛔ 오늘 손실 한도 도달 — 투빗 신규 진입 중지 중"
        return (f"━━━━━━━━━━\n🟣 투빗\n💰 USDT 잔고: {b['balance']:.2f}\n"
                f"{'📈' if upl >= 0 else '📉'} 미실현 손익: {upl:+.2f}\n━━━━━━━━━━\n"
                f"🗓 오늘 성적 (한국시간 0시 기준)\n"
                f"💵 당일 실현손익: {d['pnl']:+.2f} USDT{stop_line}{status_lines}\n━━━━━━━━━━\n"
                f"📒 투빗 누적 성적\n🏆 {c['win']}승 {c['loss']}패 (승률 {rate:.0f}%)\n"
                f"💵 누적 실현손익: {c['pnl']:+.2f} USDT\n━━━━━━━━━━\n\n"
                f"📌 보유 포지션\n" + ("\n\n".join(lines) if lines else "보유 포지션 없음"))

    # ---------------------------------------------------------- 시작 확인
    def startup_check(self) -> None:
        try:
            b = self.c.balance()
            n = len(self.c.contracts())
            self.snapshot()
            self.notify("🟣 투빗 연결 완료",
                        f"선물 잔고 {b['balance']:.2f} USDT (쓸 수 있는 돈 {b['available']:.2f})\n"
                        f"거래 가능한 USDT 선물 {n}개\n"
                        f"이제 OKX와 같은 신호·같은 크기로 투빗에도 진입해요.")
        except Exception as e:  # noqa: BLE001
            self.notify("⚠️ 투빗 연결 실패",
                        f"사유: {str(e)[:200]}\nRailway Variables의 TOOBIT_API_KEY / TOOBIT_API_SECRET와 "
                        f"API 키 권한(선물 거래)을 확인해 주세요.")

    # ---------------------------------------------------------- 진입
    def enter(self, okx_inst: str, side: str, source: str, margin: float, leverage: int,
              tp_px_pct: Optional[float], sl_px_pct: float, hands_off: bool) -> None:
        sym = to_toobit_symbol(okx_inst)
        name = sym.replace("-SWAP-USDT", "")
        label = "🔴 숏" if side == "S" else "🟢 롱"
        try:
            cons = self.c.contracts()
            if sym not in cons:
                log.info("투빗에 %s 선물이 없어서 건너뜀", sym)
                return
            with self.lock:
                st = self._st()
                if sym in st["positions"]:
                    return
                if not hands_off:
                    n = sum(1 for p in st["positions"].values() if not p.get("hands_off"))
                    if MAX_POSITIONS and n >= MAX_POSITIONS:
                        self.notify("⏭ 투빗 진입 건너뜀", f"{label} {name} · {source}\n❕ 투빗 포지션 {n}개로 꽉 참")
                        return
                if DAILY_LOSS_USD and st["daily"]["pnl"] <= -DAILY_LOSS_USD:
                    return
                st["positions"][sym] = {"pending": True, "side": side, "t": int(time.time() * 1000)}
            # 같은 방향 포지션이 이미 있으면(수동 등) 안 들어감
            for p in self.c.positions():
                if p.get("symbol") == sym and (p.get("side") == ("LONG" if side == "L" else "SHORT")):
                    with self.lock:
                        self._st()["positions"].pop(sym, None)
                    log.info("투빗 %s 에 이미 같은 방향 포지션이 있어 건너뜀", sym)
                    return
            px = self.c.price(sym)
            notional = margin * leverage
            qty = self.c.contracts_for(sym, notional, px)
            if qty <= 0:
                raise ToobitError("최소 수량보다 작아요")
            sgn = 1 if side == "L" else -1
            tp = px * (1 + sgn * tp_px_pct) if tp_px_pct else None
            sl = px * (1 - sgn * sl_px_pct)
            self.c.prepare(sym, leverage)
            self.c.market_open(sym, side, qty, tp, sl)
            with self.lock:
                self._st()["positions"][sym] = {
                    "side": side, "src": source, "entry": px, "qty": qty, "tp": tp, "sl": sl,
                    "lev": leverage, "margin": margin, "t": int(time.time() * 1000),
                    "be": hands_off, "partial": hands_off, "step": hands_off, "hands_off": hands_off,
                }
                self.save()
            with self.lock:
                dd = self._st()["daily"]
                dd["entries"] = dd.get("entries", 0) + 1
                n_ent = dd["entries"]
            self.notify("🚀 신규 진입 (투빗)",
                        f"{label} 진입 완료 · {source}\n━━━━━━━━━━\n📊 종목: {sym}\n📦 수량: {qty}계약\n"
                        f"💵 증거금: {margin:.0f} × {leverage}배 = 포지션 {notional:.0f} USDT\n"
                        f"💰 진입가: {px:g}\n"
                        f"🛑 손절가: {sl:g} ({sl_px_pct * 100:.2f}%, 약 -{notional * sl_px_pct:.0f} USDT)\n"
                        + (f"🎯 익절가: {tp:g} ({tp_px_pct * 100:.2f}%, 약 +{notional * tp_px_pct:.0f} USDT)\n" if tp
                           else "🎯 익절: 직접 하세요 (익절 주문 없음)\n")
                        + f"━━━━━━━━━━\n📈 투빗 오늘 진입: {n_ent}회")
        except Exception as e:  # noqa: BLE001
            with self.lock:
                p = self._st()["positions"].get(sym)
                if p and p.get("pending"):
                    self._st()["positions"].pop(sym, None)
            log.warning("투빗 진입 실패 %s: %s", sym, e)
            self.notify("⚠️ 진입 실패 (투빗)", f"📊 종목: {sym}\n{label} · {source}\n❗ 사유: {str(e)[:200]}")

    # ---------------------------------------------------------- 관리 (본절·절반 익절·단계 손절)
    def manage_loop(self) -> None:
        while True:
            time.sleep(MANAGE_POLL_SEC)
            try:
                with self.lock:
                    targets = {s: dict(p) for s, p in self._st()["positions"].items()
                               if not p.get("pending") and not (p.get("be") and p.get("partial") and p.get("step"))}
                if not targets:
                    continue
                live = {(p["symbol"], p.get("side")): p for p in self.c.positions()}
                for sym, p in targets.items():
                    lp = live.get((sym, "LONG" if p["side"] == "L" else "SHORT"))
                    if not lp:
                        continue
                    entry = float(lp.get("avgPrice") or p["entry"])
                    mark = float(lp.get("markPrice") or lp.get("lastPrice") or 0)
                    if not entry or not mark:
                        continue
                    sgn = 1 if p["side"] == "L" else -1
                    gain = sgn * (mark - entry) / entry
                    upd = {}
                    if not p["partial"] and gain >= PARTIAL_TRIGGER:
                        half = int(math.floor(float(lp.get("available") or lp.get("position") or 0) * PARTIAL_RATIO))
                        if half >= 1:
                            self.c.market_close(sym, p["side"], half)
                            mult = (self.c.contracts().get(sym) or {}).get("mult", 1)
                            est = gain * entry * half * mult
                            self.notify("💰 분할 익절 (투빗)",
                                        f"📊 종목: {sym} · {p.get('src', '')}\n"
                                        f"가격 +{gain * 100:.2f}%에서 {int(PARTIAL_RATIO * 100)}% 청산 (약 {est:+.2f} USDT)\n"
                                        f"나머지는 익절가까지 가져가요.")
                        upd["partial"] = True
                    if not p["be"] and gain >= BE_TRIGGER:
                        be = entry * (1 + sgn * BE_BUFFER)
                        self.c.set_stop(sym, p["side"], p.get("tp"), be)
                        upd["be"] = True
                        upd["sl"] = be
                        self.notify("🛡 본절 손절 설정 (투빗)",
                                    f"📊 종목: {sym} · {p.get('src', '')}\n"
                                    f"가격이 +{gain * 100:.2f}% 가서 손절을 진입가로 올렸어요.\n"
                                    f"이제 다시 내려와도 손실 없이 끝나요.")
                    tp_dist = abs(p["tp"] - entry) / entry if p.get("tp") else 1
                    if not p["step"] and tp_dist <= STEP_TRIGGER + 0.002:
                        upd["step"] = True
                    elif not p["step"] and gain >= STEP_TRIGGER:
                        lock_px = entry * (1 + sgn * STEP_LOCK)
                        self.c.set_stop(sym, p["side"], p.get("tp"), lock_px)
                        upd.update({"step": True, "be": True, "sl": lock_px})
                        self.notify("🔒 수익 확보 (투빗)",
                                    f"📊 종목: {sym} · {p.get('src', '')}\n"
                                    f"가격이 +{gain * 100:.2f}% 가서 손절을 +{STEP_LOCK * 100:.1f}% 자리로 올렸어요.\n"
                                    f"이제 돌아와도 수익을 챙기고 끝나요.")
                    if upd:
                        with self.lock:
                            cur = self._st()["positions"].get(sym)
                            if cur:
                                cur.update(upd)
                                self.save()
            except Exception as e:  # noqa: BLE001
                log.warning("투빗 포지션 관리 오류: %s", e)

    # ---------------------------------------------------------- 종료 감지
    def close_loop(self) -> None:
        while True:
            time.sleep(CLOSE_POLL_SEC)
            try:
                with self.lock:
                    tracked = {s: dict(p) for s, p in self._st()["positions"].items() if not p.get("pending")}
                if not tracked:
                    continue
                live = {(p["symbol"], p.get("side")) for p in self.c.positions()}
                for sym, p in tracked.items():
                    if (sym, "LONG" if p["side"] == "L" else "SHORT") in live:
                        continue
                    pnl = 0.0
                    try:
                        for h in self.c.history_positions(sym, 5):
                            if int(h.get("closeTime") or 0) >= p["t"] - 60_000:
                                pnl += float(h.get("realizedPnL") or 0)
                    except Exception as e:  # noqa: BLE001
                        log.warning("투빗 %s 종료 손익 조회 실패: %s", sym, e)
                    with self.lock:
                        st = self._st()
                        st["positions"].pop(sym, None)
                        kind = "loss" if pnl < 0 else ("be" if pnl < 1.0 else "win")
                        day = self._day(datetime.now(KST).strftime("%Y-%m-%d"))
                        day[kind] += 1
                        day["pnl"] += pnl
                        src_ = day["by_source"].setdefault(p.get("src") or "기타", {"win": 0, "be": 0, "loss": 0, "pnl": 0.0})
                        src_[kind] += 1
                        src_["pnl"] += pnl
                        tl = st.setdefault("trade_log", [])
                        tl.append({"t": int(time.time() * 1000), "inst": sym.replace("-SWAP-USDT", "-USDT-SWAP"),
                                   "src": p.get("src") or "기타", "side": p["side"], "pnl": round(pnl, 4), "kind": kind,
                                   "entry": p.get("entry"), "margin": p.get("margin"), "lev": p.get("lev")})
                        del tl[:-20000]
                        key = "win" if pnl >= 0 else "loss"
                        st["daily"][key] += 1
                        st["daily"]["pnl"] += pnl
                        st["cum"][key] += 1
                        st["cum"]["pnl"] += pnl
                        hit = DAILY_LOSS_USD and st["daily"]["pnl"] <= -DAILY_LOSS_USD and not st["daily"]["notified"]
                        if hit:
                            st["daily"]["notified"] = True
                        d = dict(st["daily"])
                        c = dict(st["cum"])
                        self.save()
                    if kind == "loss":
                        title = "🛑 손절"
                    elif kind == "be":
                        title = "➖ 본절 종료 (분할 익절분 포함)" if p.get("partial") and pnl > 0 else "➖ 본절 종료"
                    else:
                        title = "✅ 익절"
                    n = c["win"] + c["loss"]
                    self.notify(f"{title} (투빗)",
                                f"📊 종목: {sym} · {p.get('src', '')}\n💰 손익: {pnl:+.2f} USDT\n━━━━━━━━━━\n"
                                f"🏆 오늘 {d['win']}승 {d['loss']}패\n"
                                f"💵 당일 실현손익: {d['pnl']:+.2f} USDT\n━━━━━━━━━━\n"
                                f"📒 투빗 누적 성적\n🏆 {c['win']}승 {c['loss']}패 (승률 {c['win'] / n * 100 if n else 0:.0f}%)\n"
                                f"💵 누적 실현손익: {c['pnl']:+.2f} USDT\n"
                                f"📊 거래당 평균: {c['pnl'] / n if n else 0:+.2f} USDT")
                    if hit:
                        self.notify("⛔ 오늘 자동매매 중지 (투빗)",
                                    f"투빗 오늘 손실 {d['pnl']:+.2f}로 한도(-{DAILY_LOSS_USD:.0f})에 닿았어요. 0시에 다시 시작해요.")
            except Exception as e:  # noqa: BLE001
                log.warning("투빗 종료 확인 오류: %s", e)

    def start(self) -> None:
        threading.Thread(target=self.startup_check, daemon=True).start()
        threading.Thread(target=self.manage_loop, daemon=True).start()
        threading.Thread(target=self.close_loop, daemon=True).start()
