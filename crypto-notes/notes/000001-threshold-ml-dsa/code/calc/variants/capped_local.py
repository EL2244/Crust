"""Local tests, the mixed test and Nunatak under a cap on signatures.

Run: python3 capped_local.py [--rows FILE]   (--rows also writes the rows as JSON)
Rime's Lemma 10 is priced at Q signatures, with the order a, the Hoelder split r and the tilt free, and a total loss of at most
LOSS bits (exp(Lambda/a) and the exponent at 204 bits). Control: a = 4096, r = 256, Lambda = 1640, 2^64 sessions returns printed rows.
Rounds and trips count from the message on. Where a design commits before the message, spare commitments are ready for the repeats of failed sessions.
Nunatak is priced on direct links between dealer and signers.
The statistics of the key check are stored in _capped_local_keys.json, which _capped_local_keys.py writes.
"""
import importlib
import json
import sys
from bisect import bisect_left
from functools import lru_cache
from math import ceil, comb, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr, ndtri
from scipy.stats import binom, poisson

from _window import partner, price, widen

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
R, F, SH = (importlib.import_module(x) for x in ("_renyi", "_fit", "_sharing"))
q, D0, EPS, LOSS = 8380417, 2.0**-58, 2.0**-110, 2.0
KC = json.loads((HERE / "_capped_local_keys.json").read_text())
curve = lru_cache(None)(F.hint_curve(65)[0])
zr = lru_cache(None)(lambda s: (1 - 2*ndtr(-(2**19 - 196)/s))**1280)
quant = lambda m, p: m[0] + m[1]*(-ndtri(p) + (ndtri(p)**2 - 1)*max(m[2], 0.05)/6)
BS, KS = np.geomspace(0.003, 0.45, 30), np.arange(0.3, 12.5, 0.1); BL = BS.tolist()

XS = np.linspace(0, 2.6, 131)
@lru_cache(None)
def log_tail(i, a):
    with np.errstate(all="ignore"):
        return R.tails(BS[i]*np.sqrt(XS[None, 1:]), KS[:, None]*BS[i], a, 0.01)[1] - KS[:, None]*BS[i]
@lru_cache(None)
def tilted(i, a, t, cells): return np.nanmax((log_tail(i, a) - t*XS[None, :-1])[:, :cells], axis=1, initial=-np.inf)

@lru_cache(None)
def allowed(law, n, hmin, hmax, picks, mode, la=0):
    """log2 of the attempts that Lemma 10 covers, on the grid of typical shifts BS and slopes KS = ln M / shift."""
    k = KC[law]; S = quant(k["y336"], 0.002/n)/4 + 0.05
    ts = sorted(k["o"], key=float); clean = [t for t in ts if k["bad"][t]*min(n, 150) <= 0.11]; clean = clean[:len(clean) - (n > 300) - (n > 10**4) - (n > 10**6)]
    tilts = [(float(t), quant(k["o"][t], 0.013/n)) for t in clean]
    plans = [(4096, 256, 1640.0)] if mode == "control" else [(a, r, a*log(2)*(LOSS - 204/(a*(1 - 1/r)))) for a in (128, 192, 256, 512, 1024, 4096) for r in (8, 32, 256)]
    if mode == "resp": plans, tilts = [(a, 0, a*log(2)*(LOSS - 204/a)) for a in (128, 192, 256, 512, 1024, 4096)], tilts[:1]
    if mode == "floor": tilts = [(float(t), o[0]) for t, o in k["o"].items() if float(t) <= 24]
    out = np.full((len(BS), len(KS)), -99.0); hs = np.arange(hmin, hmax + 1)
    for i, b in enumerate(BS):
        lm = KS*b; M = np.exp(lm); psi = (hs[None]*M[:, None]**(1 - hs[None])).max(axis=1)
        for a in sorted({p[0] for p in plans}):
            for t, o in tilts:
                xm = o/t + 64/336*(4*S - o/t) if mode == "control" else quant(k["y64"], 0.002/n)
                gbar = picks*np.exp(o + 0.01 + tilted(i, a, t, int((XS[:-1] < xm).sum())))
                with np.errstate(all="ignore"):
                    lp, lmg = R.tails(b*sqrt(xm), lm, a, 0.01)
                    clip = np.exp(lp) + M*D0; flag = 3*EPS + clip
                    ff = a*a*flag**2/(2*(M - 1))*np.exp(np.minimum(a*flag*np.maximum(1, 1/(M - 1)), 600))
                    fr = np.exp(np.minimum(2*a*clip, 600))*(np.exp(lmg) + a*a*D0*D0*M*M*exp(b*b*xm)/2)
                    for aa, r, lam in plans:
                        if aa != a or lam <= 0: continue
                        if mode == "resp": cost = hmax*(1.3*fr + 2.0**la*(ff + 2*a*EPS))
                        else: cost = psi*gbar if mode == "floor" else psi*np.exp(np.minimum(r*hmax*fr + 2*a*clip, 600))*(gbar + 3*a*a*D0*D0) + hmax*(ff + 2*a*EPS)
                        out[i] = np.maximum(out[i], np.nan_to_num(np.log2(lam/cost), nan=-99))
    return np.maximum.accumulate(out, axis=1) + 1e-9*np.arange(len(KS))

def ln_m(b, lq, law, n, hmin, hmax, picks=8, mode="cap", la=0):
    if b <= 0: return 0.0
    t = allowed(law, n, hmin, hmax, picks, mode, la); j = min(max(bisect_left(BL, b), 1), len(BL) - 1)
    k0, k1 = (np.interp(lq, t[i], KS, right=99) for i in (j - 1, j))
    u = log(b/BL[j-1])/log(BL[j]/BL[j-1]); return (k0 + (k1 - k0)*u)*b

def session(p, c, k, ask, bits):
    """Accept bits first: bytes, rounds with spare commitments, attempts and releases for one signature."""
    j = np.arange(min(k, 40) + 1); pm = binom.pmf(j, k, p); asked = np.minimum(j, ask)
    s = 1/(1 - float(pm @ (1 - c)**asked))
    return s*(176 + 192*bits*k + ceil(k/8) + 3680*float(pm @ asked)), s*(3 - pm[0]), s*k, s*float(pm @ asked)
def schedules(p, c, kmin, bits):
    ks = sorted({kmin} | {max(kmin, round(x/p)) for x in (.02, .05, .1, .2, .3, .4, .55, .7, .85, 1, 1.2, 1.4, 1.7, 2, 2.5)})
    all_ = [session(p, c, k, a, bits) + (k,) for k in ks for a in (1, 2, 4)]
    pick = lambda lim: min((x for x in all_ if x[1] <= lim), default=None)
    return {"least": min(all_), "r8": pick(8.05), "r4": pick(4.05)}
def tight(p, c, bits, lim):
    """For each number of responses asked, the session at the least K within lim rounds, which the grid of schedules() can miss."""
    for a in (1, 2, 4):
        lo, hi = 0, ceil(6/p)
        if session(p, c, hi, a, bits)[1] > lim: continue
        while hi - lo > 1:
            k = (lo + hi)//2; lo, hi = (lo, k) if session(p, c, k, a, bits)[1] <= lim else (k, hi)
        yield session(p, c, hi, a, bits) + (hi,)
glaw = lambda w: "g%.2f" % min((0, .03, .2, .4, .6, .8, 1), key=lambda x: abs(x - w))
# hard pairs on rung 3: core-SVP parity, raised so that the curve meets Whiteout's pair (7.25, 1.42)
PAIRS = [(1, 11.2*1.15), (1.42, 7.25), (2, 3.7*1.06), (2.58, 2.58), (4, 1.63), (8, 0.83)]
a1_of = lambda a2: exp(np.interp(log(a2), [log(x) for x, y in PAIRS], [log(y) for x, y in PAIRS]))

def rime(T, m, n, lq, law=None, pair=None, hmin=1, hmax=None, partial=False, helpers=0, f=None, div=1, lone=False, mode="cap", passes=2):
    """The busiest party's bytes at three schedules. law: stock pieces; pair: fixed widths; else the best hard pair on rung 3.
    partial: the test keeps a share of the shift, priced as hints. helpers add untested noise, handed over once per release.
    div: the proof covers div times the signatures of one signer set (counts kept apart); lone: each count is one honest signer's. passes: steps toward the fixed point of the count of attempts."""
    hmax = 1 if lone else hmax or T; f = T - 1 if f is None else f; ctl = mode == "control"; cand = []
    pairs = [(sqrt(20/3),)*2] if law else [pair] if pair else [(a1_of(x), x) for x in (1.3, 1.42, 1.55, 1.7, 1.9, 2.1, 2.3, 2.58, 3)]
    for bits in ((10,) if ctl or T < 5 else (10, 11)):
      rnd = (q/2**bits)**2/12
      for u in ((0, .2, .4, .7, 1) if helpers and partial else (0,)):
        parts = T + u*helpers; share = min((T - f + j) + u*(helpers - j) for j in range(min(f, helpers) + 1)) if u else T - f
        for hid in range(18000, 26600, 250 if ctl else 500):
          V2 = (hid*hid - (T + (helpers if u else 0))*rnd)/parts
          if V2 < 4e6: continue
          for s1 in ([sqrt(32*V2*T)] if ctl else range(108000, 137000, 4000)):
            V1 = s1*s1/parts; c = curve(hid)*zr(s1) - 0.005
            if c < 0.35: continue
            th = max(1183**2/V2, 6692**2/V1)
            for a1, a2 in pairs:
                e1, e2 = 1280*a1*a1/V1, 1536*a2*a2/V2
                if partial:
                    Q = 2.0**lq*div*49*1.02/c
                    e1 *= max(0, 1 - share*V1/(a1*a1*Q)); e2 *= max(0, 1 - share*V2/(a2*a2*Q))
                b = sqrt(49*m*(e1 + e2)*0.99/(1 - th)); A = 4.0
                if T*3.5*b > 17: continue
                lw = law or glaw(e1/(e1 + e2) if b else 0)
                for _ in range(3 if ctl else passes):
                    if mode == "floor": lm = ln_m(b, lq + log2(div/c), lw, n, 1, 1, 1, mode)
                    else: lm = ln_m(b, lq + log2(A*div), lw, n, hmin, hmax, 8, "cap" if mode == "resp" else mode)
                    if mode == "resp": lm = min(lm, ln_m(b, lq + log2(div/c), lw, n, hmin, hmax, 8, mode, 2*ceil(log2(A)/2)))
                    p = exp(-T*lm)
                    if p < 1e-9: break
                    A = max(2, round(2/(c*p))) if ctl else 1.6/(c*p)
                if p >= 2e-8: cand.append((p, c, bits, u, dict(mean=1/(p*c), M=exp(lm), shift=b, slope=lm/b if b else 0, hid=hid, s1=round(s1), a=(round(a1, 2), round(a2, 2)), u=u, bits=bits)))
    if ctl:
        p, c, bits, u, d = max(cand, key=lambda x: x[0]*x[1]); k = max(2, round(2/(c*p))); x = session(p, c, k, 4, bits)
        return dict(d, kB=x[0]/1e3, rounds=x[1], attempts=x[2], K=k)
    out = {}; top = lambda w: sorted(cand, key=lambda x: w*192*x[2]/(x[0]*x[1]) + 3700/x[1])[:6]
    sent = lambda x, bits, u: (max(x[0], (192*bits + 3776)*x[3] if u else 0) + 64*helpers*x[2]/x[4])/1e3
    for name, w, kmin in (("least", 1.0, 1), ("leastK", 1.2, T + 1), ("r8", 1.3, 1), ("r4", 1.8, 1)):
        best = None
        for p, c, bits, u, d in top(w):
            x = ((176 + 192*bits + 3680)/c, 2/c, 1/c, 1/c, 1) if p == 1 else schedules(p, c, kmin, bits)[name[:5]]
            if x is None: continue
            kb = sent(x, bits, u)
            if best is None or kb < best["kB"]: best = dict(d, kB=kb, rounds=x[1], attempts=x[2], K=x[4])
        out[name] = best
    found = list(out.items())      # each column also takes a row of another search that meets its limit
    for name, fits in (("least", lambda x: True), ("leastK", lambda x: x["K"] > T or x["M"] == 1), ("r8", lambda x: x["rounds"] <= 8.05), ("r4", lambda x: x["rounds"] <= 4.05)):
        k, out[name] = min(((k, x) for k, x in found if x and (k == name or fits(x))), key=lambda y: (y[1]["kB"], y[0] != name), default=(name, None)); TAKEN.append((name, k))
    for name, w, lim in (("r8", 1.3, 8.05), ("r4", 1.8, 4.05)):      # what a K between the points of the grid would save, on cells that are printed
        if out[name] and out[name]["kB"] <= 2e5: GAP[name].append(max([0] + [1 - sent(x, bits, u)/out[name]["kB"] for p, c, bits, u, d in top(w) if p < 1 for x in tight(p, c, bits, lim)]))
    return out
TAKEN, GAP = [], {"r8": [], "r4": []}

# margins on c s: the tilt step (Gaussian key parts, rung 3), and an additive error (stock key parts, rung 2)
W1, W2, cell = 1280*16/q, 1536*32/q, lambda b: -(-q >> b)
def first_order(a, w, lq, nats):
    s = 7*a; return max(0.0, -s*ndtri(min(0.5, nats/(2.0**lq*w*s*sqrt(2*pi)))))
# pairs (a1, a2) of the capped window, and margins at width 2.71 for 2^20 to 2^66 attempts, which the first-order margin is raised to meet.
# They lie at most one under the margins of _window.py (102, 109, 116, 123, 129, 135, 152, 171, 193, 217), which favours the forms priced here.
STORED = {x["a20"]: x["m"] for x in json.loads((HERE / "_window_rows.json").read_text())["rung3"]}
PR = [(widen(partner(a, price(sqrt(20/3), sqrt(20/3)) + 1)), widen(a)) for a in STORED]
MID = {20: 101, 22: 108, 24: 116, 26: 122, 28: 129, 30: 135, 36: 152, 44: 171, 54: 193, 66: 217}
_up = [(k, v/first_order(widen(2.6), W2, k, 0.35)) for k, v in MID.items()]
def tilt_margin(a, w, lq, nats=0.175): return first_order(a, w, lq, nats)*np.interp(lq, [x for x, y in _up], [y for x, y in _up])
_p = np.array([1.0])
for _ in range(49): _p = np.convolve(_p, np.ones(9)/9)
_t = np.cumsum(_p[::-1])[::-1][196:]                                  # chance of c s >= 0, 1, ..., 196
add_err = lambda m, w: w*_t[m + 1:].sum()
add_margin = lambda lq, total, w=W1 + W2: next(m for m in range(197) if m == 196 or log2(add_err(m, w)) + lq <= total)
win = lambda lost, n=1536: (1 - lost/q)**n
adder = lambda b, nu, first: ((b + nu - 1) + (1 if first == 2 else 4) + (b - first), (b - first) + nu)
TAG, PT, MAC, KEYTAG, CD, CE = 26, 32, 32, 256*9*23/8, 300, 200
def ywin(cells, S, Sm, b, W, m1):
    lo, hi, Z = cells*cell(b) + S + 8*m1, q - S - 8*m1, 2**19 - 197
    return (min(hi - lo, 16*Z - 6 - 8*Sm*(W - 1) - 7*Sm)/q)**1280
def nunatak3(K=1, seeds=False, m1=196, m2=196, W=342, b2=14):
    p1 = win(2*cell(b2) + 32*m2 + 127)*0.9961; p2 = ywin(2, 0, 3, 16, W, m1) if W != 342 else win(2*cell(16) + 16*m1, 1280)      # 0.9961: the share with at most 55 hints in nunatak_costs.out
    (dy, ey), (dw, ew) = adder(16, 3, 3), adder(b2, 4, 3); eta, masks = (64, 64) if seeds else (800, 1920)
    wv = 1/(1 - (1 - p1*p2)**K); a = K*wv; o = a*p1; fl = wv*(2 - (1 - p1)**K)
    D = a*(192*dw + 4*TAG + 2*PT + CD + 2*KEYTAG/32) + o*160*dy; E = a*(192*ew + CE) + o*160*ey
    return max(D, E + a*eta + o*(8096 + TAG) + MAC*fl, E + a*(eta + 3072) + 1344 + 3680 + TAG + masks + MAC*fl)/1e3, a, fl
def window3(M, nh, beta, b, K, j=16):
    lost = 2*cell(b) + 32*beta; p2 = 0.9989/M**2; p3 = p2/M*win(lost + 2**(23 - j) - 1)
    wv = 1/((1 - (1 - p3)**K)*nh); a = K*wv; o = 1/nh; dw, ew = adder(b, 4, 2)
    D = a*(192*dw + 2*PT + CD + 2*TAG + 2*KEYTAG/32); E = a*(192*ew + CE); t = wv + o
    return max(D, E + a*80 + o*(4416 + TAG) + MAC*t, E + a*p2*(80 + 192*j) + o*(3200 + 48 + TAG) + MAC*t)/1e3, a, t
EL, KT = 32, 8096
def fold(rows): r = ceil(log(rows, 16)); return (30*r + (r + 1) + 6)*EL
def tree(leaves): n = ceil(log2(leaves)); return (sum(2*i for i in range(1, n)) + 2*n + 1)*EL + (2*ceil(log2(n)) + 6)*EL + 11*44/8
def rel(rows): return (2*ceil(log2(rows)) + 4)*EL
hint = lambda T: poisson.cdf(55, 38.4*sqrt(1 + T*1673**2/16500**2))
def lead(f, pf, share, m2, b, j):
    m, T = 2*f + 1, f + 1; lost = f*cell(b) + 2*T; p3 = pf*win(lost + 32*m2)*0.9989; h = hint(T)
    A = 1/(p3*h); o = 1.03/h; aw = f*(b + 3) - 1; one = pf**(1/T); band = 1536*(T*2**(23 - j) + lost + 32*m2)/q
    fixed = 32 + fold(32*aw*1536) + tree(32*27*1536 + comb(m - 1, f)) + rel(32*4*1536) + m*(9*23/8 + 7*EL) + 96*(m - 1) + EL + T*KT
    up = A*(192*aw + 2*T*EL + EL*(T - 1) + fixed/32 + share*9600 + 768 + one*192*j + pf*band*(23 - j)/8) + o*(192*(23 - j) + EL*(T - 1) + 3680)
    return up/1e3, A, A*(2 + pf) + 2*o
mlead = lambda f: sum(comb(f - 1, k)*comb(f + 1, f - k)/(f - k)**2 for k in range(f))
def prog(f, b, bp, W, j, m1=196, m2=196):
    m, T = 2*f + 1, f + 1; pz = ywin(f, T, T, b, W, m1); lost = f*cell(bp) + 2*T; pr = win(lost + 32*m2)*0.995; A, n = 1/(pz*pr), 1/pz
    ay, aw = f*(b + 2) - 1, f*(bp + 3) - 1; band = 1536*(T*2**(23 - j) + lost + 32*m2)/q
    fixed = 32 + fold(32*(aw*1536 + ay*1280*n/A)) + tree(32*f/m*40*1536) + rel(32*f/m*5*1536) + m*(9*23/8 + 7*EL) + 96*(m - 1) + EL + T*KT
    base = n*(ay*160 + T*EL + T*480/m) + A*(aw*192 + 2*T*EL + fixed/32); L = f*(n*4000 + A*9600)
    on = A*(768 + EL*(T - 1) + 192*j + band*(23 - j)/8) + n*(192*(23 - j) + 3680 + EL*(T - 1)) + f*1900
    return max((m*base + L + T*on)/m, base + on)/1e3, A, 3*A + n + 1
def ztests(ms, var, n, lq, law, hmax, partial=False, helpers=0, mode="cap", att=6):
    """Best chance that local tests on z pass and z fits, for shares of squared lengths ms on parts of variance var."""
    best = (0, 0, 0); T = len(ms)
    for u in ((0, .3, .6, 1) if helpers else (0,)):
        S = sum(x**(1/3) for x in ms) + u*helpers
        for s in range(106000, 141000, 2000):
            lm = 0
            for x in ms:
                V = s*s*x**(1/3)/S; e = 1280*var*x/V
                if partial: e *= max(0, 1 - min(s*s*(min(y**(1/3) for y in ms) + u*helpers)/S, s*s*T/S)/(var*49*1.02*1.03*2.0**lq))
                lm += ln_m(sqrt(49*e*0.99/(1 - 6692**2/V)), lq + log2(att), law, n, 1, hmax, 1, mode)
            best = max(best, (exp(-lm)*zr(s), exp(-lm), s, u))
    return best
def committee3(lq, law=None, mode="cap"):
    """3 of 3, f = 1: three committees of two, each one party of Rime at 3 of 3."""
    out = {}
    for name, lim in (("least", 99), ("r8", 8.05), ("r4", 4.05)):
        best = None
        for hid in ([22369 if law else 21702] if mode == "control" else range(19000, 25000, 250)):
            V2 = hid*hid/3 - (q/1024)**2/12
            for s1 in ([sqrt(96*V2)] if mode == "control" else range(108000, 133000, 4000)):
                c = (0.888 if law else 0.945) if mode == "control" else curve(hid)*zr(s1) - 0.005
                for a1, a2 in ([(sqrt(20/3),)*2] if law else [(7.47, 1.476)] if mode == "control" else [(a1_of(x), x) for x in (1.3, 1.42, 1.55, 1.7)]):
                    e1, e2 = 1280*a1*a1*3/s1**2, 1536*a2*a2/V2; b = sqrt(49*(e1 + e2))
                    lm = ln_m(b, lq + (log2(264) if mode == "control" else 2.5), law or glaw(e1/(e1 + e2)), 3, 1, 1, 8, mode); p = c*exp(-3*lm)
                    for k in ([12 if law else 7] if mode == "control" else range(1, 13)):
                        s = 1/(1 - (1 - p)**k); kb = s*(1952*k + 3232*k*exp(-2*lm) + 2*ceil(k/8) + 64)/1e3
                        if 2*s <= lim and (best is None or (kb < best["kB"] if mode != "control" else p > best["p"])): best = dict(kB=kb, rounds=2*s, attempts=s*k, mean=1/p, K=k, p=p, M=exp(lm))
        out[name] = best
    return out
if __name__ == "__main__":
    ROWS = []; ok = []
    def check(name, got, printed, tol): ok.append(abs(got/printed - 1) <= tol); print("  %s %s: %.1f [%s]" % ("ok  " if ok[-1] else "FAIL", name, got, printed), flush=True)
    def put(setting, f, design, core, mach, cap, sched, r, mark, note=""):
        if r: ROWS.append(dict(setting=setting, f=f, design=design, core=core, machinery=mach, cap=cap, schedule=sched, attempts=round(r["attempts"], 2), kB=round(r["kB"], 1), rounds=round(r["rounds"], 1), mark=mark, note=note, **{k: r[k] for k in ("a", "u", "K", "m") if k in r}))
    CAPS = (20, 21, 22, 23, 24, 26, 30, 64)
    print("controls at 2^64 (printed kB in brackets)")
    E = dict(pair=(7.17, 1.471))
    for name, args, kw, printed in (("Rime stock 2 of 3", (2, 1.25, 6), dict(law="u2_3_2"), 21.3), ("stock 3 of 3", (3, 1, 3), dict(law="u1"), 35.2), ("stock 3 of 5", (3, SH.even(3, 5), 30), dict(law="u3_5_3"), 71.2),
            ("stock 5 of 5", (5, 1, 5), dict(law="u1"), 207.5), ("stock 4 of 7", (4, SH.even(4, 7), 140), dict(law="u4_7_4"), 1408.9),
            ("estimates 3 of 5", (3, 1.50, 30), E, 30.3), ("estimates 4 of 7", (4, 1.71, 140), E, 64.3), ("estimates 5 of 9", (5, 1.96, 630), E, 209.6)):
        check(name, rime(*args, 64, mode="control", **kw)["kB"], printed, 0.04)
    check("committee 3 of 3, stock", committee3(64, "u1", "control")["least"]["kB"], 41, 0.04); check("the same, Gaussian", committee3(64, None, "control")["least"]["kB"], 26, 0.06)
    check("Nunatak, as in nunatak_costs.out", nunatak3()[0], 57.4, 0.005); z = ztests([1]*3, 20/3, 3, 64, "u1z", 1, mode="control")
    check("mixed, three parties, beside atlas/mixed-three.out", window3(z[1]**(-1/3), zr(z[2])*0.994, 196, 15, 1)[0], 32.5, 0.03)
    for f, pr in ((2, 95.7),):
        T, N = f + 1, 2*f + 1
        check("mixed on leaders, f = %d, beside atlas/mixed-tests.out" % f, min(lead(f, ztests(ms, 20/3, T*comb(N, T), 64, "u3_5_3z", T, mode="control", att=8)[0], s, 196, b, j) for ms, s in (([SH.even(T, N)]*T, 1), ([mlead(f)]*f + [1], f/T)) for b in range(14, 19) for j in range(4, 10))[0], pr, 0.08)
    check("additive margin 173 errs by 2^-100.8", -log2(add_err(173, W1 + 2*W2)), 100.8, 0.01)
    check("margins at width 2.71, the least share of a stored one in percent", min(100*v/STORED[2.6][str(k)] for k, v in MID.items() if k < 28), 100, 0.011)
    check("the margin at width 2.71 and 2^64 attempts, as in window_core.py", tilt_margin(2.71, W2, 64, 0.35), 213, 0.01)
    far = first_order(2.71, W2, 64, 0.35)*_up[5][1]; ok.append(abs(far/213 - 1) > 0.01); print("  %s control seen to fail: the factor at 2^30 gives %.0f there" % ("ok  " if ok[-1] else "FAIL", far))
    bad = rime(3, SH.even(3, 5)*1.2, 30, 64, law="u3_5_3", mode="control")["kB"]; ok.append(bad > 71.2*1.2); print("  %s control seen to fail: a share a fifth longer in energy gives %.1f" % ("ok  " if ok[-1] else "FAIL", bad))
    print("17 of 17 at 2^24 within 8 rounds, MB (mean attempts) after 2, 12 and 24 passes on the count; the rows below take 2:", ", ".join("%.0f (%.0f)" % (r["kB"]/1e3, r["mean"]) for n in (2, 12, 24) for r in [rime(17, 1, 17, 24, f=16, lone=True, passes=n)["r8"]]))
    print("slope ln M / typical shift at 3 of 5 (stock; Gaussian; floor with all costs at the mean):", *["2^%d: %.1f; %.1f; %.1f |" % (c, ln_m(.07, c + 3.5, "u3_5_3", 30, 1, 3)/.07, ln_m(.05, c + 2.5, "g0.40", 30, 1, 3)/.05, ln_m(.05, c + 2.5, "g0.40", 30, 1, 3, 1, "floor")/.05) for c in CAPS])
    print("margins at a cap (attempts = 4 Q): tilt on a Gaussian part of deviation 1.42, 2.0, 2.58, 4.0 | stock part, total error 2^-36, 2^-64, 2^-100, 2^-128 (low bits only)")
    for c in CAPS + (44,): print("  2^%d:" % c, [round(tilt_margin(a, W2, c + 2, 0.35)) for a in (1.42, 2, 2.58, 4)], "|", [add_margin(c + 2, t, W2) for t in (-36, -64, -100, -128)])
    show = lambda x: "%.1f kB, %.1f attempts, %.1f rounds" % x[:3]
    pack = lambda x, **k: dict(kB=x[0], attempts=x[1], rounds=x[2], **k)
    print("  pairs of the capped window:", [(round(x, 2), round(y, 2)) for x, y in PR], "margins raised by", [round(float(y), 2) for x, y in _up])
    for c in CAPS + (44,):
        print("cap 2^%d" % c)
        for law, core in (("u1", "2"), (None, "3")):
            r = committee3(c, law)
            for k in r: put("3 of 3", 1, "committee signer", core, "1", c, k, r[k], "computed")
            print("  committee, rung %s: %.1f kB least, %.1f in four rounds" % (core, r["least"]["kB"], r["r4"]["kB"]))
        ma = add_margin(c + 2.5, -64)
        for name, core, opts in (("Nunatak, margin 196", "2", [(196, 196)]), ("Nunatak, hash programmed, total error 2^-64", "2", [(ma, ma)] if c < 64 else []),
                                 ("Nunatak, hash programmed, tilt", "3", [(tilt_margin(a1, W1, c + 1), tilt_margin(a2, W2, c + 2)) for a1, a2 in PR])):
            if not opts: continue
            W = 54 if c <= 30 else 108 if c <= 44 else 342
            for sched, Ks, lim in (("least", (1,), 99), ("r4", range(1, 9), 4.05)):
                x = min(y for y in (nunatak3(K, True, m1, m2, W, b) + (m1, m2) for m1, m2 in opts for b in (14, 15, 16) for K in Ks) if y[2] <= lim)
                put("2 of 3", 1, name, core, "1", c, sched, pack(x, m=(round(x[3]), round(x[4]))), "estimated")
            row = ["2 of 3 %.1f" % min(nunatak3(1, True, m1, m2, W, b)[0] for m1, m2 in opts for b in (14, 15, 16))]
            for f in (2, 3, 4, 6):
                x = min(prog(f, b, bp, min(W, 144), j, m1, m2) + (m1, m2) for m1, m2 in opts for b in (17, 18, 19, 20) for bp in (15, 16, 17) for j in (4, 5, 6))
                put("%d of %d" % (f + 1, 2*f + 1), f, name.replace("Nunatak", "Nunatak with leaders"), core, "1", c, "least", pack(x, m=(round(x[3]), round(x[4]))), "estimated"); row.append("%d of %d %.0f (%.1f)" % (f + 1, 2*f + 1, x[0], x[1]))
            print("  %s:" % name, ", ".join(row))
        for name, core in (("mixed form, margin 196", "2"), ("mixed form, tilt", "3"), ("mixed form, tilt, partial tests", "3")):
            part_ = "partial" in name; row = []
            opts = [(sqrt(20/3), 196)] if core == "2" else [(a1, tilt_margin(a2, W2, c + 1.5, 0.35)) for a1, a2 in PR]
            zs = [(ztests([1]*3, a1*a1, 3, c, "u1z" if core == "2" else "g1.00", 1, part_, att=4), m2) for a1, m2 in opts]
            for sched, Ks, lim in (("least", (1,), 99), ("r4", range(1, 7), 4.05)):
                x = min(y for y in (window3(z[1]**(-1/3), zr(z[2])*0.994, m2, b, K) + (m2,) for z, m2 in zs for b in (14, 15, 16) for K in Ks) if y[2] <= lim)
                put("2 of 3", 1, name, core, "1", c, sched, pack(x, m=round(x[3])), "computed" if core == "2" else "estimated")
                if sched == "least": row.append("2 of 3 %.1f (%.1f)" % x[:2])
            for f, me in ((2, 1.50), (3, 1.71), (4, 1.96), (6, 2.2)):
                T, N = f + 1, 2*f + 1; n = T*comb(N, T)
                sh = (([SH.even(T, N)]*T, 1), ([mlead(f)]*f + [1], f/T)) if core == "2" else (([me]*T, f/T),)
                zs = [(ztests(ms, a1*a1, n, c, "u3_5_3z" if core == "2" else "g1.00", T, part_, att=5)[0], s, m2) for ms, s in sh for a1, m2 in opts]
                x = min(lead(f, pf, s, m2, b, j) + (m2,) for pf, s, m2 in zs if pf > 1e-6 for b in (15, 16, 17, 18) for j in (4, 5, 6))
                put("%d of %d" % (T, N), f, name + ", on leaders", core, "1", c, "least", pack(x, m=round(x[3])), "estimated"); row.append("%d of %d %.0f (%.1f)" % (T, N, x[0], x[1]))
            print("  %s:" % name, ", ".join(row), flush=True)
    print("two signers in one trip, 2 of 3 (K, kB, trips); control at 2^64: 17.9 kB in 1.44")
    for c, kw in [(64, dict(law="u2_3_2", mode="control"))] + [(c, kw) for c in (20, 24, 30) for kw in (dict(law="u2_3_2"), {})]:
        r = rime(2, 1.25, 6, c, **kw); r = r if c == 64 else r["r8"]; M, ps_ = r["M"], 1/r["mean"]; o = []
        for K in (1, 2, 3):
            s = 1/(1 - (1 - ps_)**K); x = (s*(177 + 1920*K + 3680*K/M)/1e3, s*K, s); o.append("(%d, %.1f, %.2f)" % (K, x[0], x[2]))
            put("2 of 3", 1, "Rime for two signers", "2" if kw else "3", "1", c, "K=%d" % K, pack(x), "computed")
        print("  2^%d, rung %s:" % (c, "2" if kw else "3"), *o)
    print("attempts of the capped window with all 2f + 1 making noise and partial local tests on z (tilt, rung 3), at caps 2^22 to 2^64: attempts (a1, margin)")
    for f, me in ((1, 1.0), (2, 1.50), (3, 1.71), (4, 1.96), (6, 2.2)):
        T, N = (3, 3) if f == 1 else (f + 1, 2*f + 1); lost = 2*cell(15) if f == 1 else f*cell(17) + 2*T; o = []
        for c in (22, 24, 26, 28, 30, 36, 44, 64):
            x = min((1/(ztests([me]*T, a1*a1, T*comb(N, T), c, "g1.00", 1 if f == 1 else T, True, 0 if f == 1 else f, att=4)[0]*win(lost + 32*m2)*0.99), a1, m2) for a1, m2 in [(x_, tilt_margin(y, W2, c + 1.5, .35)) for x_, y in PR])
            o.append("%.1f (%.1f, %d)" % x); ROWS.append(dict(setting="2 of 3" if f == 1 else "%d of %d" % (T, N), f=f, design="capped window with partial local tests", core="3", machinery="1", cap=c, schedule="attempts only", attempts=round(x[0], 2), kB=None, rounds=None, mark="estimated"))
        print("  f = %d:" % f, " | ".join(o), flush=True)
    print("kB: least / least with K > T / within 8 rounds / within 4 rounds (mean attempts), at caps", CAPS)
    G = lambda T, N: T*comb(N, T)
    # setting, f, T that sign, helpers, div, lone, hmin | rung 2: m, law | rung 3: m | shares
    SET = [("2 of 3", 1, 2, 1, 1, False, 1, 1.25, "u2_3_2", 1.25, 6), ("3 of 5", 2, 3, 2, 1, False, 1, SH.even(3, 5), "u3_5_3", 1.50, 30), ("4 of 7", 3, 4, 3, 1, False, 1, SH.even(4, 7), "u4_7_4", 1.71, 140),
           ("5 of 9", 4, 5, 4, 1, False, 1, SH.even(5, 9), "g0.03", 1.96, 630), ("7 of 13", 6, 7, 6, 1, False, 1, SH.even(7, 13), "g0.03", 2.2, G(7, 13)), ("13 of 25", 12, 13, 12, 1, False, 1, None, None, 2.5, G(13, 25)),
           ("3 of 5, unaided", 2, 3, 0, 3, True, 1, SH.even(3, 5), "u3_5_3", 1.50, 30), ("17 of 17", 16, 17, 0, 1, True, 1, 1, "u1", 1, 17), ("17 of 25, unaided", 16, 17, 0, 9, True, 1, None, None, 2.40, G(17, 25)),
           ("3 of 5, all answer", 2, 5, 0, 1, False, 3, SH.even(3, 5, 5), "u3_5_5", 1/3, 5), ("5 of 9, all answer", 4, 9, 0, 1, False, 5, SH.even(5, 9, 9), "g0.03", 1/5, 9), ("13 of 25, all answer", 12, 25, 0, 1, False, 13, None, None, 1/13, 25),
           ("5 of 7, three answer", 2, 3, 0, 5/3, False, 1, SH.even(3, 7), "u3_7_3", 1.84, G(3, 7)), ("5 of 7", 2, 5, 0, 5/3, False, 3, SH.even(3, 7, 5), "u3_7_5", 0.388, G(5, 7)),
           ("7 of 10, four answer", 3, 4, 0, 7/4, False, 1, SH.even(4, 10), "g0.03", 2.36, G(4, 10)), ("7 of 10", 3, 7, 0, 7/4, False, 4, SH.even(4, 10, 7), "g0.03", 0.330, G(7, 10)), ("9 of 13", 4, 9, 0, 9/5, False, 5, SH.even(5, 13, 9), "g0.03", 0.309, G(9, 13)),
           ("13 of 19", 6, 13, 0, 13/7, False, 7, None, None, 0.18, G(13, 19)), ("17 of 25", 8, 17, 0, 17/9, False, 9, None, None, 0.139, G(17, 25))]
    for x in (TAKEN, *GAP.values()): x.clear()      # the counts below are of this table's cells
    for name, f, T, hp, div, lone, hmin, m2, law, m3, n in SET:
        kw = dict(f=f, div=div, lone=lone, hmin=hmin, helpers=hp)
        forms = [("Rime, stock pieces", "2", m2, dict(law=law)), ("Rime, stock pieces, count by responses", "2", m2, dict(law=law, mode="resp")), ("Rime, stock pieces, floor", "2", m2, dict(law=law, mode="floor")),
                 ("partial rejection, wide pieces", "2", m3, dict(pair=(6.0, 6.0), partial=True, mode="resp")),
                 ("Rime, Gaussian pieces and estimates", "3", m3, {}), ("partial rejection", "3", m3, dict(partial=True)),
                 ("partial rejection, count by responses", "3", m3, dict(partial=True, mode="resp")), ("partial rejection, floor", "3", m3, dict(partial=True, mode="floor"))]
        for design, core, m, extra in forms:
            if m is None: continue
            cells = []
            for c in CAPS:
                if c == 64 and design not in ("Rime, stock pieces", "Rime, Gaussian pieces and estimates"): continue
                r = rime(T, m, n, c, **kw, **extra)
                for k in r: put(name, f, design, core, "1", c, k, r[k], "computed" if design == "Rime, stock pieces" and T <= 5 else "estimated")
                fm = lambda x: "-" if x is None or x["kB"] > 2e5 else "%.0f" % x["kB"] if x["kB"] >= 100 else "%.1f" % x["kB"]
                cells.append("%s/%s/%s/%s" % (fm(r["least"]), fm(r["leastK"]), fm(r["r8"]), fm(r["r4"])) + (" (%.3g)" % r["r8"]["mean"] if r["r8"] else ""))
            print("%s | %s | rung %s | m %.2f | " % (name, design, core, m) + " | ".join(cells), flush=True)
    took = [(a, b) for a, b in TAKEN if a != b]; fromK = [a for a, b in took if b == "leastK" and a != "least"]; ok.append(len(fromK) > 0)
    print("%s control seen to fail: in %d cells a column's own search lay above a row of another search that meets its limit, which it takes; %d of these go from K > T to a limit on rounds" % ("ok  " if ok[-1] else "FAIL", len(took), len(fromK)))
    g8, g4 = GAP["r8"], GAP["r4"]; ok.append(max(g8) < .04 and max(g4) < .065)
    print("%s a K between the points of the grid saves at most %.1f%% within 8 rounds and %.1f%% within 4" % ("ok  " if ok[-1] else "FAIL", 100*max(g8), 100*max(g4)))
    ok.append(max(g8) > .01); print("%s control seen to fail: the grid is over 1%% from the best K in %d of %d cells within 8 rounds and %d of %d within 4" % ("ok  " if ok[-1] else "FAIL", sum(x > .01 for x in g8), len(g8), sum(x > .01 for x in g4), len(g4)))
    if "--rows" in sys.argv: Path(sys.argv[sys.argv.index("--rows") + 1]).write_text(json.dumps(ROWS))
    print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
