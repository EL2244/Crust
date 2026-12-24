"""The rivals of the capped signers at one schedule (eight rounds or fewer after the message) and near one level of security.

Run: python3 capped_level.py [--all]
--all computes every row (about an hour) and stores it in _capped_level_rows.json, which longer_caps.py reads. Otherwise a sample and all
rows on transfers are computed again. Rime: Lemma 10 and the sessions written a second time, at 0.6 or 1.7 bits lost on rung 2, and on rung 3 at widths (7.2, 1.475)
and 0.8 bit lost, which is level with a stock key in gates. Tests on masked sums: the exponent is charged at 204 bits, at 1.2 bits lost on stock
pieces, and at 1.9 bits on narrow pieces that are 7.5% wider. Glaze, Moulin and Nunatak: their own models. A centred row takes the measured pass (_centred.py). A row is written if a note states the form.
One row of Glaze lies just past the range of its proof (B over 0.157), and is priced a second time with the search held to this range.
Each row of Glaze takes the widths that send least in eight rounds, and Glaze on transfers is held to this range throughout.
Rounds of Rime, of tests on masked sums and of Glaze take it that spare commitments wait for the repeats of failed sessions and blocks.
"""
import importlib
import json
import re
import sys
from functools import lru_cache
from math import ceil, comb, exp, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import erfcx, ndtr, ndtri
from scipy.stats import binom, norm

import _capped_joint_glaze as GL
import _centred as CN
import _rounding_costs as CE
import capped_joint as CJ
from _all_live import SENT

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "rime"))
F, SH = (importlib.import_module(x) for x in ("_fit", "_sharing"))
q, STORE, checks = 8380417, HERE / "_capped_level_rows.json", []
GAPS = []      # log2 of the attempts of each row of Rime or Glaze over those that its level covers
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
bits = lambda a1, a2, model="classical": min(v["bits"] for v in CJ.lwe(1280, log2(q), [(a1, 1280), (a2, 1536)], model).values())
# ---- Rime ----
KC = json.loads((HERE / "_capped_local_keys.json").read_text())
curve, pz = F.hint_curve(65)[0], lambda s: 1 - 2*ndtr(-(2**19 - 196)/s)
mills = lambda x: sqrt(pi/2)*erfcx(x/sqrt(2))
def parts(nu, lnM, a, zeta):
    s = nu/sqrt(1 - zeta); chi = (lnM - nu*nu/2)/s; phi = np.exp(-chi*chi/2)/sqrt(2*pi); psi = 1 - chi*mills(chi)
    return phi*s*psi, np.maximum(phi*(mills(chi + a*s) - mills(chi) + a*s*psi), 0)
qt = lambda m, p: m[0] + m[1]*(-ndtri(p) + (ndtri(p)**2 - 1)*max(m[2], 0.05)/6)
AS, RS, KS = (32, 48, 64, 96, 128, 160, 192, 256, 320, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 8192), (4, 8, 16, 32, 64, 256), np.arange(2.5, 12.01, 0.05)
@lru_cache(None)
def cost(b, law, n, h, zeta, test=None):
    """The cost per attempt in Lemma 10, on the slopes KS, for each order a and split r. A test gives tilt, offset and cap of a printed key check, in units of the mean energy. Its second clause, with the constant 336, is read at 64 for filtered challenges as in capped_local.py."""
    k = KC[law]; ts = [t for t in sorted(k["o"], key=float) if k["bad"][t]*min(n, 150) <= 0.11]; ts = ts[:len(ts) - (n > 300) - (n > 10**4) - (n > 10**6)]
    lm = KS*b; M = np.exp(lm); psi = np.max([j*M**(1 - j) for j in range(1, h + 1)], axis=0); x = np.linspace(0, 2.6, 105); xm = qt(k["y64"], 0.002/n); out = {}
    tilts = [(float(t), qt(k["o"][t], 0.013/n)) for t in ts]
    if test: t, o, cap = test; tilts = [(t, o)]; xm = o/t + 64/336*(cap - o/t)
    u = x[:-1] < xm
    for a in AS:
        g = parts(b*np.sqrt(x[None, 1:]), lm[:, None], a, zeta)[1]/M[:, None]
        gb = np.min([8*exp(o + 0.01)*np.max(g[:, u]*np.exp(-t*x[None, :-1][:, u]), axis=1) for t, o in tilts], axis=0)
        ep, mg = parts(b*sqrt(xm), lm, a, zeta); ff = a*a*ep*ep/(2*(M - 1))*np.exp(np.minimum(a*ep*np.maximum(1, 1/(M - 1)), 600)); fr = np.exp(np.minimum(2*a*ep, 600))*mg
        ok = (ep <= .5) & (M*exp(b*b*xm) <= 6)
        with np.errstate(over="ignore"):
            for r in RS: out[a, r] = np.where(ok, psi*np.exp(np.minimum(r*h*fr + 2*a*ep, 600))*gb + h*ff, np.inf)
    return out
def losses(b, lqa, law, n, h, zeta, test=None):
    with np.errstate(over="ignore"): return np.min([2.0**lqa*v/(a*log(2)) + 204/(a*(1 - 1/r)) for (a, r), v in cost(round(b, 5), law, n, h, round(zeta, 4), test).items()], axis=0)
def least(b, lqa, L, *k):
    v = np.minimum.accumulate(losses(b, lqa, *k)); i = int(np.argmax(v <= L))
    if v[i] > L: return 99
    if i == 0: return KS[0]*b
    return (KS[i-1] + 0.05*((log(v[i-1]) - log(L))/(log(v[i-1]) - log(v[i])) if np.isfinite(v[i-1]) else 1))*b
def sched(p, c, helpers, nb, kmin=1):
    best = None
    for k in sorted({max(kmin, round(x/p)) for x in np.arange(0.02, 3, 0.05)}):
        j = np.arange(min(k, 30) + 1); pm = binom.pmf(j, k, p)
        for ask in (1, 2, 4):
            a = np.minimum(j, ask); s = 1/(1 - float(pm @ (1 - c)**a)); R = s*(3 - pm[0]); by = s*(176 + 192*nb*k + ceil(k/8) + 3680*float(pm @ a) + 64*helpers)
            if R <= 8.05 and (best is None or by < best[0]): best = (by, R, s*k)
    return best
glaw = lambda w: "g%.2f" % min((0, .03, .2, .4, .6, .8, 1), key=lambda x: abs(x - w))
def rime(T, m, n, law, lq, L, pair, div=1, helpers=0, shaped=False, centred=False, passes=16):
    """kB, rounds, attempts, mean attempts, shift, slope, law, smoothing share and the gap of the count. A shaped nonce lowers ln M by 8.5%.
    With centred = "even" the centred row is as wide as the others."""
    cand = []; a1, a2 = pair; even = centred == "even"
    for nb in ((10,) if T < 5 and not centred else (10, 11)):
        rnd = (q/2**nb)**2/12
        for hid in (range(23000, 33001, 500) if centred else range(19000, 25501, 500)):
            for hw in ((30000, 40000, 50000, 60000) if centred and not even else (hid,)):
                V2, Vw = hid*hid/T - rnd, hw*hw/T - rnd
                for s1 in range(104000 if centred else 108000, 137000, 4000):
                    if centred:
                        c = float((CN.even(hid) if even else CN.hints(hid, hw))*CN.box(s1)) - 0.005
                        e1, e2, z, b = 1280*a1*a1*T/s1**2, 256*a2*a2*(5/V2 + 1/Vw), max(1183**2/V2, 6692**2*T/s1**2), 1 if even else 1.02
                    else: c, e1, e2, z, b = curve(hid)*pz(s1)**1280 - 0.005, 1280*a1*a1*T/s1**2, 1536*a2*a2/V2, max(1183**2/V2, 6692**2*T/s1**2), 1
                    if c < 0.35: continue
                    b = sqrt(49*m*(e1 + e2)*b)
                    cand.append((log(192*nb*1.3*exp(T*(10 if lq > 40 else 5.6)*b/sqrt(1 - z))/c + 3700/c), b, c, z, nb, law or glaw(e1/(e1 + e2))))
    best = None
    for _, b, c, z, nb, lw in sorted(cand)[:4]:
        A = 4.0
        for i in range(passes):
            lm = least(b, lq + log2(A*div), L, lw, n, T, z)*(.915 if shaped else 1); x = sched(exp(-T*lm), c, helpers, nb); gap = log2(x[2]/A); A = x[2]
            if GL.settled(gap, i): break
        if best is None or x[0] < best[0]*1e3: best = (x[0]/1e3, x[1], A, exp(T*lm)/c, b, lm/b, lw, z, gap)
    GAPS.append(best[8]); return best
def printed(T, N):
    """The row of Table 1 in specs/rime.md: K of suite 1, V, M, and the key check as a test for cost()."""
    k1, _, v, _, _, nom, tilt, off, _, _, M = map(float, re.search(r"^\| %d of %d \| (.*) \|$" % (T, N), (HERE.parents[2] / "specs" / "rime.md").read_text(), re.M)[1].split(" | "))
    s = nom*1e3/F.nominal(F.SETS[65], None, T, N); return k1, v*1e5, M, (tilt/s, off/2**30, 4*s)
def rime_printed(st, lq, L, tags=True):
    """Stock pieces with the printed key check and ratio 32 of variances, in sessions of more than T attempts, with or without the tags of helpers: kB, rounds and attempts."""
    T, m, n, law, div, hp = R2[st]; test, best = printed(T, int(st[-1]))[3], None
    for hid in range(19000, 25501, 250):
        V = hid*hid/T - (q/1024)**2/12; c = curve(hid)*pz(sqrt(32*V*T))**1280 - 0.005; A = 4.0
        if c < 0.35: continue
        for i in range(16):
            lm = least(sqrt(49*m*20/3*(40 + 1536)/V), lq + log2(A), L, law, n, T, max(1183**2, 6692**2/32)/V, test); x = sched(exp(-T*lm), c, hp*tags, 10, T + 1); gap = log2(x[2]/A); A = x[2]
            if GL.settled(gap, i): break
        if best is None or x[0] < best[0]*1e3: best = (x[0]/1e3, x[1], A)
    return best
STOCK, NARROW = (sqrt(20/3),)*2, (7.2, 1.475)
R2 = {"2 of 3": (2, 1.25, 6, "u2_3_2", 1, 1), "3 of 5": (3, SH.even(3, 5), 30, "u3_5_3", 1, 2), "4 of 7": (4, SH.even(4, 7), 140, "u4_7_4", 1, 3), "5 of 9": (5, SH.even(5, 9), 630, "g0.03", 1, 4), "5 of 7, f 2": (3, SH.even(3, 7), 105, "u3_7_3", 5/3, 2)}
R3 = {"2 of 3": (2, 1.25, 6, None, 1, 1), "3 of 5": (3, 1.5, 30, None, 1, 2), "4 of 7": (4, 1.71, 140, None, 1, 3), "5 of 9": (5, 1.96, 630, None, 1, 4), "7 of 13": (7, 2.2, 7*comb(13, 7), None, 1, 6), "9 of 17": (9, 2.3, 9*comb(17, 9), None, 1, 8), "5 of 7, f 2": (3, 1.84, 105, None, 5/3, 2)}
def rime_row(st, rung, lq, sh, ce, passes=16):
    T, m, n, law, div, hp = (R2 if rung == 2 else R3)[st]
    return rime(T, m, n, law, lq, (1.7 if lq == 19 else 0.6) if rung == 2 else 0.8, STOCK if rung == 2 else NARROW, div, hp, sh, ce, passes)[:2]
# ---- tests on masked sums: the family is scaled to its printed row as in capped_joint.py ----
SUMS = {("17 of 25, f 8", "Rime on a ramp"): (25, 17, 8, .139, 0, 1.0, CJ.ON_RAMP[17]), ("9 of 13, f 4", "Rime on a ramp"): (13, 9, 4, .238, 0, 1.0, CJ.ON_RAMP[9]),
        ("5 of 9, all answer", "all-live"): (9, 9, 4, 1/5, 0, 1.06, SENT["narrow", 5]), ("7 of 13, all answer", "all-live"): (13, 13, 6, 1/7, 0, 1.06, None), ("13 of 25, all answer", "all-live"): (25, 25, 12, 1/13, 0, 1.06, 353),
        ("4 of 7, all answer", "all-live, stock pieces"): (7, 7, 3, 0, 4/7, 1, SENT["stock", 4]), ("5 of 9, all answer", "all-live, stock pieces"): (9, 9, 4, 0, 5/9, 1, SENT["stock", 5])}
@lru_cache(None)
def at64(key, ce): CJ.LEVEL[0] = 116; N, T, f, e, stock, cal, _ = SUMS[key]; return CJ.local(N, T, f, e, 64, "matched", 1.2, ce, stock, 0, cal)[0]
def sums_row(key, lq, ce, level=True):
    N, T, f, e, stock, cal, pr = SUMS[key]; top = at64(key, ce); ratio = pr[ce]/top if isinstance(pr, tuple) else pr/at64(key, 0) if pr else 1.18      # the ramp has a printed centred row
    CJ.LEVEL[0], tg, e = (204, 1.2 if stock else 1.9, e*1.075**2) if level else (116, 1.2, e)
    four, eight = (CJ.local(N, T, f, e, lq, "matched", tg, ce, stock, 0, cal, mode) for mode in ("four", "eight")); CJ.LEVEL[0] = 116
    return eight[0]*ratio**min(1, max(0, log(four[0]/5)/log(top/5))), eight[1]
# ---- Glaze in eight rounds; on oblivious transfer ----
GZ = {("9 of 13, f 4", 2, "Glaze on a ramp at width 6"): (9, 13, 9, 4, .2376*1.007, "hm", 10, 3.7, 72.1, 2, 1), ("17 of 25, f 8", 2, "Glaze on a ramp at width 6"): (17, 25, 17, 8, .1394*1.007, "hm", 11, 3.7, 72.1, 2, 1),
      ("17 of 17, ring", 3, "Glaze"): (17, 17, 17, 16, 1.0, "ring", 11, 3.2, 72.1, 0, 1),
      ("17 of 25, ring", 3, "Glaze"): (17, 25, 17, 16, (17, 25, 17), "ring", 11, 3.2, 72.1, 0, 9)}
HELD = ((("17 of 25, ring", 3, "Glaze"), 1),)
def glaze_row(key, lq, ce, passes=12, top=1, short=None):
    T, N, Tp, f, e, eng, nb, resp, proof, stock, div = GZ[key]; r = CJ.glaze((key[0], T, N, Tp, f, e, eng, ce, nb, resp, proof, stock, div, lq, 0, key[2], (key[1], "")), passes, top); x = r["eight"](short)
    GAPS.append(x[4]); return x[0][0], x[0][3], x[5]
partners = lambda T: 0 if T == 1 else (T - 1) + partners((T + 1)//2)
ot_level = lru_cache(None)(lambda T, B, LQ, tol: brentq(lambda L: GL.clip_mass(T, B, L, (32, 2), tol, T - 1) + LQ*log(2) - log(0.25), 0.3*sqrt(T)*B, 30*sqrt(T)*B, xtol=2e-3))
ot_chain = lru_cache(None)(GL.levels)
def glaze_ot(T, ce, lq, nb=11, pool=0, passes=12, short=None, guess=7, wide=False):
    """Stock pieces, T of T: kB and rounds with blocks of one expected pass; then B, kB, rounds and GB of a pool for the least row in eight rounds with B inside the range of the proof. Each row has widths
    of its own and a level that covers its own attempts. The row in eight rounds is the least over the whole front of widths. For controls, short = n keeps the n widths that rank
    best at a guessed level, and short = 0 the widths of the first row. The first row is the least of two widths, or of the whole front if wide. With pool = 0 all rows of the engine are full, in pools of 10,000 attempts. Else second coins take whole rows, one element each."""
    rd, unit, tol, LN2 = (q/2**nb)**2/12, 289*1.41/0.9/8e3, 0.004 + log(2)/256, log(2); r2 = 20/3
    cp0 = float(np.polyval((0.00116394, 0.0504631, 1.3415686), -ndtri(0.02/T)))
    passing = lambda L: exp(-L)*(1 - exp(-GL.W))*0.712
    def price(pf, L, mm, ks=1.0):
        p = passing(L); K = max(1, round(ks/p)); Pb = 1 - (1 - p)**K; att = K/Pb/pf
        e, s2 = unit*(15*partners(T) + (3 + mm)*(T - 1)), unit*(11*partners(T) + (17 + 1.15*301)*(T - 1))
        if not pool: return att*(1536*nb/8e3 + 0.09 + e + 0.19*(T - 1)) + (74.7 + 1.4*s2)/pf, (2/Pb + 3.4)/pf, att, 0
        each = e + (1900*(T - 1) + ceil(1.4*pool/att/pf/1430)*7*1430*unit*(11*partners(T) + 64*(T - 1)))/pool
        return att*(1536*nb/8e3 + 0.09 + each) + 74.7/pf, (2/Pb + 3.4)/pf, att, pool*each/1e6
    c = []
    for s1 in np.arange(95000, 140001, 2500):
        for h in (np.arange(23000, 33001, 500) if ce else np.arange(20000, 27001, 250)):
            for hw in ((40000, 50000, 60000) if ce else (h,)):
                V, Vw = h*h/T - rd, hw*hw/T - rd; om2 = max(GL.OM**2/V, 32*1183**2*T/s1**2); cp = CN.raised(cp0, 0.03, V/Vw)
                if ce: b2, pf = 1280*r2*T/s1**2 + 256*r2*(5/V + 1/Vw), float(CN.hints(h, hw)*CN.box(s1))
                else: b2, pf = 1280*r2*T/s1**2 + 1536*r2/V, GL.p_hint(h)*pz(s1)**1280
                if pf > 0.3: c.append((max(49*b2*cp*GL.ETA/(1 - om2), 49*b2*cp + 0.016**2)**.5, pf))
    k0 = 9.2 if lq == 64 else sqrt(2*LN2*(lq + 6)) - 0.8; best = None
    def solve(B, pick):
        LQ, gap = 72 if lq == 64 else lq + guess, 0
        for i in range(passes):
            LQ += gap; L = ot_level(T, B, LQ, tol)
            p = pick(L, ot_chain(B*T**.5, L, LQ, 0.03) + 1); gap = 0 if lq == 64 else lq + log2(p[2]) - LQ
            if GL.settled(gap, i): break
        return p, gap
    def unbeaten(top):      # widths inside the range that no other beats in both B and the pass, with a pass over top
        out = []
        for x in sorted(c):
            if x[1] > top and x[0] <= GL.RANGE: out.append(x); top = x[1]
        return out
    for B, pf in unbeaten(0) if wide else sorted(c, key=lambda x: exp(k0*x[0]*T**.5 + T*x[0]**2/2)/x[1])[:2]:
        p = solve(B, lambda L, mm: price(pf, L, mm))
        if best is None or p[0][0] < best[0][0][0]: best = p, B, pf
    (p, gap), B, pf = best; GAPS.append(gap)
    if lq == 64: return p[:2] + (B,) + p[:2] + p[3:]
    eight = lambda pf, L, mm: min(y for y in (price(pf, L, mm, K*passing(L)) for K in range(1, ceil(4/passing(L)) + 1)) if y[1] <= 8.05)      # blocks of each size up to four expected passes
    front = [(B, pf)] if short == 0 else unbeaten((2/(1 - exp(-3.9)) + 3.4)/8.05)      # those that can reach eight rounds
    if short: front = sorted(front, key=lambda x: eight(x[1], k0*x[0]*T**.5 + T*x[0]**2/2, 16)[0])[:short]
    (y, gap), B = min((solve(B, lambda L, mm: eight(pf, L, mm)), B) for B, pf in front); GAPS.append(gap)
    return p[:2] + (B,) + y[:2] + y[3:]
POOLS = {"full rows": (0,), "pools of 10,000": (10000,), "pools of 20,000": (20000,), "long pools": (30000, 40000, 50000, 60000)}
ot_row = lambda name, lq, ce, short=None: min((x[3], x[4], x[2]) for x in (glaze_ot(17, ce, lq, 11, p, short=short) for p in POOLS[name]))
# ---- Nunatak with leaders, with masks sized for the cap ----
dev = lambda w: sqrt((w*w - 1)/12)
gap = lru_cache(None)(lambda W, Wp: bits(dev(W), dev(Wp), "quantum") - bits(dev(9), dev(9), "quantum"))
def nbits(W):
    k, free = W//9, 0
    while k % 2 == 0: k, free = k//2, free + 1
    return ceil(log2(9*k)), free
def leaders(f, b, bp, W, Wp, M=None):
    T = f + 1; low = 32*196 + max(f*CE.cell(bp) + 2*T, 16*T*(Wp - 1) + 15*T); z = 16*196 + max(f*CE.cell(b) + 2*T, 8*max(0, T*(W - 1) - 1022) + 7*T)
    n = (1 - z/q)**-1280; A = n/((1 - low/q)**1536*0.995); ur, (uy, fy), E = nbits(Wp)[0], nbits(W), 32
    e = CE.Eng(M or 2*f + 1, f, T); ands = A*(f*(bp + 3) - 1)*192 + n*(f*(b + 2) - 1)*160; lead = n*25*160 + A*((50 + ur)*192 + uy*160)
    each = (n + 2*A)*T*E + n*T*480/e.M + A/32*(NFIX(e, 32*ands*8/A, 32*f*1536*50) + T*8096)
    return e.busiest(1, (ands, f*lead, lead, each), A*(768 + 4416 + E*f) + n*(3680 + E*f) + (uy + fy + 3)*160*(f/2 + 1), 0)[0]/1e3, 2*A + 2*n
NFIX = lambda e, rows, leaves: e.fixed(rows, leaves) - 1100
def nunatak(f, M, lq): return min(leaders(f, b, bp, W, Wp, M) for W in (36, 54, 72, 90, 108, 126, 144, 180, 216, 288) for Wp in (9, 18, 27, 36) if gap(W, Wp) >= lq + log2(21) for b in range(17, 21) for bp in range(14, 18))
# ---- Moulin: the clip alone moves, at half a bit lost ----
def clip(lq, div=1):
    B = 0.0523; lost = lambda k: norm.sf(k - B/2)/exp(k*B) - norm.sf(k + B/2)
    return exp(B*(brentq(lambda x: log(2**lq*div*1.45*lost(x)/0.35), 1, 9) - 9))
def moulin():
    """Setting, form, kB with no cap, written or not, division of the count. The kB are those of helped_lines.out and ../graupel/costs.out, and for one block per session the measured row in benchmarks/rows."""
    row = lambda pattern, name="helped_lines.out": [float(x) for x in re.search(pattern, (HERE / name).read_text(), re.M).groups()]
    pairs = {st: row(r"^ +%s: (\d+); \d+; (\d+);" % st) for st in ("5 of 9", "7 of 13", "9 of 17", "13 of 25")}      # on lines, and on fresh signs
    keys = {k: row(r"^ +%d: \S+ (\d+)," % g)[0] for k, g in (("keys of 2", 2), ("keys of 3", 3), ("keys of 7", 7), ("seeds", 13))}
    seeds = row(r"all seeds at 3 of 5 to 11 of 21: \[\d+, \d+, \d+, \d+, (\d+),")[0]
    packed = dict(zip(("keys of 2", "keys of 3", "seeds"), row(r"packed lines, batches of 1,200, 17 sign:.*\[(\d+), (\d+), \d+, (\d+)\]")))
    graupel = row(r"^ +17 of 25: .* = (\S+) kB", "../graupel/costs.out")[0]
    block = row(r'#bytes-later-t17-n25-f16-.*?"value":(\d+)', "../../../benchmarks/rows/block-sessions-ring.jsonl")[0]/1e3
    return [(st, "helped Moulin", pairs[st][1], 1, 1) for st in ("5 of 9", "7 of 13", "9 of 17")] + [("9 of 17", "helped Moulin on lines", pairs["9 of 17"][0], 1, 1), ("9 of 17", "helped Moulin on lines, seeds", seeds, 0, 1)] + \
           [("13 of 25, " + k, "helped Moulin", pairs["13 of 25"][1], 1, 1) for k in keys] + \
           [("13 of 25, " + k, "helped Moulin on lines, same keys", v, int(k == "keys of 2"), 1) for k, v in keys.items()] + \
           [("17 of 25, f 8, " + k, "packed Moulin on lines", packed["keys of 2"], 1, 1) for k in packed] + \
           [("17 of 25, f 8, " + k, "packed Moulin on lines, same keys", packed[k], 0, 1) for k in ("keys of 3", "seeds")] + \
           [("17 of %d, ring" % N, "Moulin, one block per session", block, 1, N - 16) for N in (17, 25)] + [("17 of %d, FHE" % N, "Graupel with no key cycle", graupel, 1, N - 16) for N in (17, 25)]
C2, C3 = (19, 22), (21, 22, 23, 24, 25)
def jobs():
    tag = lambda sh, ce: ", shaped"*sh + ", centred"*ce
    for rung, T, caps in ((2, R2, C2), (3, R3, C3)):
        for st in T:
            for sh in (0, 1):
                for ce in (0, 1): yield (st, rung, "Rime" + tag(sh, ce), int(not ce and (rung == 2 or not sh))), caps, lambda lq, a=(st, rung), b=(sh, ce): rime_row(*a, lq, *b)
    for key in SUMS:
        for ce in (0, 1): yield (key[0], 2 if SUMS[key][4] else 3, key[1] + tag(0, ce), 1 - ce), C2 if SUMS[key][4] else C3, lambda lq, k=key, c=ce: sums_row(k, lq, c)
    for key in GZ:
        caps = (14, 16, 17, 20) if key[0] == "17 of 25, ring" else (16, 19, 20, 22) if "ring" in key[0] else C2 if key[1] == 2 else C3
        for ce in (0, 1): yield (*key[:2], key[2] + tag(0, ce), int(not ce and "width 6" not in key[2])), caps, lambda lq, k=key, c=ce: glaze_row(k, lq, c)
        for ce in (c for k, c in HELD if k == key): yield (*key[:2], key[2] + tag(0, ce) + ", held to its range", 1 - ce), caps, lambda lq, k=key, c=ce: glaze_row(k, lq, c, top=GL.RANGE)
    for name, pools in POOLS.items():
        for ce in (0, 1): yield ("17 of 17, transfers", 2, "Glaze on transfers, " + name + tag(0, ce), int(not ce and pools[0] > 0)), (16, 17, 19, 20, 22), lambda lq, short=None, a=name, c=ce: ot_row(a, lq, c, short)
    for st, f, M in (("3 of 5", 2, None), ("4 of 7", 3, None), ("5 of 9", 4, None), ("7 of 13", 6, None), ("9 of 17", 8, None), ("9 of 13, f 4", 4, 13)): yield (st, 2, "Nunatak with leaders", 1), C2, lambda lq, a=(f, M): nunatak(*a, lq)
    for st, name, kb, w, div in moulin(): yield (st, 2, name, w), (14, 16, 17, 19, 20) + C3, lambda lq, a=(kb, div): ((a[0] - 4)*clip(lq, a[1]) + 4, 0)
if __name__ == "__main__":
    J = list(jobs())
    if "--all" in sys.argv:
        part = [int(x) for x in sys.argv[sys.argv.index("--all") + 1:]] or (0, 1); rows = []
        for i, (key, caps, fn) in enumerate(J):
            if i % part[1] == part[0]: rows.append([*key, [[lq] + [float("%.4g" % v) for v in fn(lq)] for lq in caps]]); print(json.dumps(rows[-1]), flush=True)
        assert max(GAPS, default=0) < .02
        if part[1] == 1: STORE.write_text("[\n" + ",\n".join(json.dumps(r, separators=(",", ":")) for r in rows) + "\n]\n")
        sys.exit(0)
    S = {tuple(r[:4]): {x[0]: x[1:] for x in r[4]} for r in json.loads(STORE.read_text())}
    a, b = (rime(5, 1, 5, "u1", 64, 0.63, STOCK, centred=c)[3] for c in (0, 1)); c = rime(7, 1.94, 840, None, 64, 0.63, (7.17, 1.471), centred=True)[3]
    row = importlib.import_module("_table").row("STOCK_65", 5, 5); row = row.M**5/row.c
    check("control: Rime takes %.1f attempts at 5 of 5, where the row of its suite takes %.1f; with a centred row %.1f, and %.0f at 7 of 10" % (a, row, b, c), abs(a/row - 1) < .15 and b < a)
    print("   pools of Glaze on transfers at 17 of 17 and 2^19: %.1f GB for 10,000 attempts, %.1f for 20,000 and %.1f for 60,000" % tuple(glaze_ot(17, 0, 19, 11, p)[5] for p in (10000, 20000, 60000)))
    x = [leaders(*y)[0] for y in ((2, 19, 15, 288, 18), (3, 19, 14, 216, 27), (4, 19, 14, 180, 27), (6, 20, 14, 144, 36), (8, 17, 14, 126, 36))]
    from _leaders_rows import TABLE
    check("control: Nunatak with leaders sends %.0f, %.0f, %.0f, %.0f and %.0f kB (nunatak_leaders_costs.out: %.0f, %.0f, %.0f, %.0f, %.0f)" % (*x, *(v[1] for v in TABLE.values())), all(abs(u/v[1] - 1) < .02 for u, v in zip(x, TABLE.values())))
    x = {}
    for st in ("2 of 3", "3 of 5"):      # the proof's loss at 2^64 sessions of K attempts: 1,640 at the order 4,096 and the split 256
        T, m, n, law = R2[st][:4]; k1, V, M, test = printed(T, int(st[-1]))
        x[st] = [exp(least(sqrt(49*m*20/3*1576/V), lq + log2(k1), 1640/(4096*log(2)) + 204/4080, law, n, T, max(1183**2, 6692**2/32)/V, test)) for lq in (64, 60)] + [M]
    check("control: on the printed key check the model returns M = %.3f and %.3f at 2 of 3 and 3 of 5 (printed %.3f and %.3f); at 2^60 sessions it gives %.3f and %.3f (seen to fail)" % tuple(y[i] for i in (0, 2, 1) for y in x.values()), all(abs(a/M - 1) < .01 < abs(b/M - 1) for a, b, M in x.values()))
    print("   Rime on stock pieces at 2^22 and 0.6 bit lost, with the printed key check and ratio of widths and sessions of more than T attempts, kB (rounds; kB with no tags of helpers):", ", ".join("%s %.1f (%.1f; %.1f)" % (st, *rime_printed(st, 22, 0.6)[:2], rime_printed(st, 22, 0.6, False)[0]) for st in x))
    some = [(k, 22, fn) for k, caps, fn in J if k[:3] in (("4 of 7", 2, "Rime, shaped"), ("7 of 13", 3, "Rime, shaped, centred"), ("9 of 13, f 4", 3, "Rime on a ramp, centred"), ("17 of 25, f 8", 2, "Glaze on a ramp at width 6"), ("17 of 17, ring", 3, "Glaze"), ("7 of 13", 2, "Nunatak with leaders"), ("17 of 25, f 8, seeds", 2, "packed Moulin on lines, same keys"))]
    check("a sample of %d stored rows is computed again" % len(some), len(some) == 7 and all(abs(fn(lq)[0]/S[k][lq][0] - 1) < .02 for k, lq, fn in some))
    check("all %d stored rows of Moulin and Graupel follow within 2%% from the figures with no cap" % len(moulin()), all(abs(fn(lq)[0]/S[k][lq][0] - 1) < .02 for k, caps, fn in J[-len(moulin()):] for lq in caps) and list(S) == [k for k, caps, fn in J])
    check("control: at a cap 16 times higher the sample is missed", all(fn(26)[0]/S[k][lq][0] > 1.02 for k, lq, fn in some[:4]))
    for name, k, lq, fn in (("Rime at 5 of 9 and 2^22", ("5 of 9", 2, "Rime", 1), 22, lambda n: rime_row("5 of 9", 2, 22, 0, 0, n)[0]), ("Glaze at 17 of 25 and 2^20", ("17 of 25, ring", 3, "Glaze", 1), 20, lambda n: glaze_row(("17 of 25, ring", 3, "Glaze"), 20, 0, n)[0]), ("Glaze on transfers at 2^22, from a first count of 64 attempts", ("17 of 17, transfers", 2, "Glaze on transfers, pools of 10,000", 1), 22, lambda n: glaze_ot(17, 0, 22, 11, 10000, n, guess=6)[3])):
        x = [(fn(n), GAPS[-1]) for n in (12, 2)]
        check("%s: stored %.0f kB, computed again %.0f at a level that covers the attempts of the row within %.3f bit; after two passes on the count %.0f, %.2f bit short (seen to fail)" % (name, S[k][lq][0], x[0][0], max(x[0][1], 0), *x[1]), abs(x[0][0]/S[k][lq][0] - 1) < .002 < abs(x[1][0]/S[k][lq][0] - 1) and x[0][1] < .02 < x[1][1])
    held = [(S[(*k[:2], k[2] + ", centred"*ce, 1 - ce)][lq], S[(*k[:2], k[2] + ", centred"*ce + ", held to its range", 1 - ce)][lq], glaze_row(k, lq, ce, top=GL.RANGE), glaze_row(k, lq, ce, top=.16)) for (k, ce), lq in zip(HELD, (17,))]
    check("held to B <= 0.157, Glaze with a centred row sends %.0f kB for %.0f at 17 of 25 and 2^17, as stored; held to 0.16 it keeps B = %.4f (seen to fail)" % (held[0][1][0], held[0][0][0], held[0][3][2]),
          all(abs(c[0]/b[0] - 1) < .002 and c[2] <= GL.RANGE < d[2] for a, b, c, d in held) and all(y[2] <= GL.RANGE for k, v in S.items() if "held" in k[2] for y in v.values()))
    ot = [[fn(lq, n)[0]/S[k][lq][0] - 1 for k, caps, fn in J if "on transfers" in k[2] for lq in caps] for n in (None, 40, 6, 0)]; more = [(sum(x > .001 for x in v), 100*max(v)) for v in ot[1:]]
    check("Glaze on transfers in eight rounds: the whole front of widths gives all %d stored cells again; a list of 40 widths sends more in %d, by up to %.1f%%, a list of six in %d, by up to %.1f%%, and the widths that are best at blocks of one pass in %d, by up to %.0f%% (seen to fail)" % (len(ot[0]), *(x for v in more for x in v)),
          len(ot[0]) == 40 and all(abs(x) < .001 for x in ot[0]) and all(n > 0 for n, x in more) and all(y[2] <= GL.RANGE and y[1] <= 8.05 for k, v in S.items() if "on transfers" in k[2] for y in v.values()))
    x, y = (glaze_ot(17, 0, 19, 11, 0, wide=w) for w in (True, False))
    check("Glaze on transfers on full rows at 2^19, with blocks of one expected pass: %.0f kB in %.1f rounds on the whole front (printed 4.9 MB in nine); a list of two widths gives %.0f (seen to fail)" % (*x[:2], y[0]), round(x[0]/1e3, 1) == 4.9 != round(y[0]/1e3, 1) and round(x[1]) == 9)
    k = ("17 of 25, ring", 3, "Glaze"); x = S[(*k, 1)][17][0], glaze_row(k, 17, 0)[0], glaze_row(k, 17, 0, short=0)[0]
    check("Glaze at 17 of 25 and 2^17: stored %.0f kB, the whole front of widths gives %.0f; the widths that are best at blocks of one pass give %.0f (seen to fail)" % x, abs(x[1]/x[0] - 1) < .001 and x[2] > 1.03*x[0])
    print("   Glaze on transfers at 2^20 on pools of 30,000 to 60,000 attempts, kB and GB:", ", ".join("%.0f (%.1f)" % (x[3], x[5]) for x in (glaze_ot(17, 0, 20, 11, p) for p in (30000, 40000, 50000, 60000))))
    print("bits lost at 1, 2, 4 and 16 times the count:")
    for L in (1.7, 0.6):
        T, m, n, law, div, hp = R2["3 of 5"]; x = rime(T, m, n, law, 22, L, STOCK, div, hp); i = int(round((x[5] - KS[0])/0.05 + 0.5))
        print("   Rime, 3 of 5:", [round(float(losses(x[4], 22 + log2(x[2]) + j, law, n, T, x[7])[i]), 1) for j in (0, 1, 2, 4)])
    for s in ("3.25", "3.50"):
        x = CJ.S["5 0.043"]["matched"][s]; lr = max(log2((1.9 - 204/a)*a*log(2)) - x[i] for i, a in enumerate(CJ.ORD) if 1.9 > 204/a)
        print("   matched tables, five honest signers:", [round(min(204/a + 2**(lr + k + x[i])/a/log(2) for i, a in enumerate(CJ.ORD)), 1) for k in (0, 1, 2, 4)])
    print("   Moulin's clip, Glaze's tilt:", [round(.35*k/log(2), 1) for k in (1, 2, 4, 16)], [round(.28*k/log(2), 1) for k in (1, 2, 4, 16)])
    post = lambda a, k, prior: (1/prior**2 + k*(1/a**2 - 1/prior**2))**-.5; base = bits(*STOCK); over = {}
    for name, (a1, p1), (a2, p2) in (("Whiteout", (7.5, 64), (1.40, 8)), ("helped Whiteout, rung 2", (8.9, 64), (6.0, 64)), ("window, stock form", (6.0, 64), (STOCK[0], 0)), ("window, tilted form", (2.77, 64), (2.6, 0))):
        over[name] = [round(bits(post(a1, k, p1), post(a2, k, p2) if p2 else a2) - base, 1) for k in (1, 2, 4, 8)]; print("   core-SVP over the stock key at 1, 2, 4, 8 times the releases,", name, over[name])
    check("a doubling costs ten bits where both parts leak, and four to five where one does", 9.5 < over["Whiteout"][0] - over["Whiteout"][1] < 11 and all(4 <= over[k][0] - over[k][1] <= 5 for k in over if "window" in k) and over["window, stock form"][2] > 1.5)
    for k, v in S.items(): print(*k, "|", " | ".join("%d: %.3g (%.1f%s)" % (c, y[0], y[1], ", B %.3f" % y[2] if len(y) > 2 else "") for c, y in v.items()))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
