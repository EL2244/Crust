"""The rivals of local tests beside a joint term, each at one cap, one schedule and near one level of security.

Run: python3 term_rivals.py              prints the table and computes a sample again
     python3 term_rivals.py --controls   lengthens each shift by a tenth, raises Moulin's count by 2^12 and leaves dropped attempts out of Pingo's; each entry of each check must then miss
     python3 term_rivals.py --all [i n]  computes and prints part i of n of the rows (about half an hour in all); only n = 1 stores them in _term_rivals_rows.json
A cap is a number of signatures, and A stands for a proof that covers 2^44 attempts. Each model is the one of its own note, with the count as a
parameter: Pingo (_wider_check.py, helpers_ahead_costs.py), Glaze (_capped_joint_glaze.py),
tests on masked sums (capped_level.py), Moulin by its clip. Tests with a check on angles take slopes of tables from the sweep of
term_rivals_slopes.py (_term_rivals_slopes.json). They test the whole shift, as Lemma 5 of proofs/dealt-noise.md does.
Under a check on angles a tester receives in each session the sums, 112 bytes for each tester (specs/rime-wider.md, Table 4), or 160 where the request names a batch of terms, and 130 bytes for requests
as in _wider_check.py. Tests on masked sums (Rime on a ramp, the all-live signer) have no count of bytes received, and the column takes 0.97 of the bytes sent.
Rows on rung 3 are level with a stock key in gates. Bytes are those of the busiest party (in the mean where signers take turns), in eight rounds
or fewer after the message unless a row names more, plain and with a centred row, which takes the measured pass (_centred.py) but for Moulin, whose blocks take the plays of block_attempts.py and whose unaided form takes those of centred_others.py. Glaze's proof takes the bytes of the crate's reply, 58.1 kB
(55.5 and 2.6 of looser packing and paths), and its response those of the specification, 3.68. rime_capped_costs.py takes the proof alone, 56, and a response of 3.2 where all sign.
Its rows on modules are those of glaze_modules.py. Its coin on the ring takes the price of _rime_capped_rivals.py, with the links. Masks of Pingo keep the widths for 2^64 signatures, and its chain keeps the tail for 2^72 attempts.
Rounds of local tests, Glaze and Pingo take it that spare commitments wait for the repeats of failed sessions and blocks.
Local tests for 2^44 attempts count the releases of honest runs, so they need a stored count. The last lines price masked sums with none, at 2 Q_s (all-live) and 4 Q_s (ramp) releases, or Q_a where K is smaller.
Under a cap each price of a Pingo row is level for the attempts of its own schedule, with those that a series drops. In the column for 2^64
signatures the rows of Pingo and Glaze are level for the proofs' fixed 2^72 attempts, so one with over 256 attempts a signature covers fewer signatures. Local tests keep counts of their own there: masked sums 2^65 releases, and tests on angles the releases of 2^64 signatures.
"""
import json
import re
import sys
from functools import lru_cache
from math import ceil, comb, exp, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.interpolate import RegularGridInterpolator
from scipy.optimize import brentq
from scipy.special import ndtr
from scipy.stats import norm

import _capped_joint_glaze as GL
import _centred as CE
import _wider_check as W
import capped_joint as CJ
import capped_level as CL

HERE, CONTROLS = Path(__file__).resolve().parent, "--controls" in sys.argv
STORE, CAPS, S, q, LN2, checks = HERE / "_term_rivals_rows.json", (20, 24, 30, "A", 64), (1.1 if CONTROLS else 1.0), 8380417, log(2), []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def head(name, stop, swap=()):
    text = (HERE / name).read_text().split(stop)[0]
    for a, b in swap: text = text.replace(a, b)
    ns = {"__file__": str(HERE / name), "__name__": "part", "print": lambda *a, **k: None}; exec(text, ns); return ns
count = lambda lq, used, div: 72 if lq == 64 else 44 if lq == "A" else lq + log2(used*div)      # log2 of the attempts that a proof covers
settled = lambda gap, i: abs(gap) < .02 or (i > 3 and gap < 0)      # a count is taken again until the level covers the attempts of its own row
# ---- Pingo: the level is set for the count, and the chain keeps its tail for 2^72 attempts ----
LQ, level72, GAPS = [72], W.level, []      # GAPS: log2 of the attempts behind each price over those that its level covers
W.level = lambda a, c, b, m, over=None: level72(a, c, b, m, over=over, budget=0.265*2.0**(72 - LQ[0]))
HA = head("helpers_ahead_costs.py", 'print("1. The model')
def pingo(d, rests, v, lq, div=1, key=W.GAUSS, ahead=None, cells=(9, 10, 11, 12)):
    """kB sent in eight rounds (plain, centred), kB received, rounds, attempts, kB sent in five rounds, or ten with helpers ahead (plain, centred), and kB received there."""
    if ahead and len(cells) > 1:      # each size of cell is fitted and priced apart, and each figure takes the cheaper size
        x = sorted(pingo(d, rests, v, lq, div, key, ahead, (b,)) for b in cells); return [x[0][i] if i in (0, 2, 3, 4) else min(y[i] for y in x) for i in range(7)] + [min(x, key=lambda y: y[5])[7]]
    @lru_cache(None)
    def fit(x, centred):
        LQ[0] = x; r = W.fit_row(d, rests, v, key, cells=cells, stretch=S, centred=centred)
        if not ahead: return r, None
        f, N = ahead; HA["CELLS"] = W.cell(r["bits"])[0]/1e3      # plans reads the kB of a commitment from this name
        return r, [HA["plans"](f, r, 1000 if f < 6 else 4000, form, 34 if f > 8 else 32, f/(N - f - 1)) for form in ("plain", "coin")]      # a prime of 272 bits above 17 holders (ideas/test-hidden/pingo-on-cores.md)
    def mix(r, p, n):      # kB sent, kB received and attempts in n rounds; with helpers ahead the attempts that a series drops count too
        if not p: return W.at_rounds(r["points"], n), W.other(r["points"], n, 3), W.other(r["points"], n, 6)
        y = min((HA["best"](z, n) for z in p), key=lambda y: max(y[1:3])); return max(y[1:3]), y[3], y[6]
    out, used = [], 8
    for n, centred in ((8, False), (8, True), (10 if ahead else 5, False), (10 if ahead else 5, True)):      # each price has a level of its own
        for i in range(12):
            x = count(lq, used, div); r, p = fit(x, centred); y = mix(r, p, n); used = W.other(r["points"], 8, 6) if CONTROLS else y[2]
            if settled(count(lq, used, div) - x, i): break
        GAPS.append(count(lq, y[2], div) - x); out.append(y + (r["attempts"],))
    return [out[0][0], out[1][0], out[0][1], 8, out[0][3], out[2][0], out[3][0], out[2][1]]
# ---- Glaze on each engine; Tp sign, f of them may be corrupt ----
PROOF = {"hash": lambda f: (58.1, 58.1*f), "old": lambda f: (56.0, 56.0*f), "shared": lambda f: (5.1 + 2.2*f, 7.3*f), "pairs": lambda f: (7.1*f, 7.1*f)}
pz = lambda s: 1 - 2*ndtr(-524092/s)
def glaze(T, N, lq, centred, eng="ring", proof="hash", Tp=None, f=None, n2=None, div=None, lim=8.05, bits=(10, 11)):
    """kB sent, rounds, attempts sent, kB received and the bound B on a shift."""
    Tp, f = Tp or T, T - 1 if f is None else f; n2 = (n2 or (1.0 if T == N else CJ.rest(T, N, Tp)))*S*S; div = div or N - T + 1
    nr = N*comb(N - 1, T - 1) if Tp == T else sum(k*comb(N, k) for k in range(T, N + 1)); kw = 1 + .0315*(.28/LN2 + .3 - .6)
    cp = GL.cap(nr)
    a1, a2 = 7.2*kw, 1.475*kw; tol, resp = GL.TOL, 3.68 if proof == "hash" else 3.2 if T == N else 3.7
    def price(B, pf, cm, L, lqa, ks, n=None):
        p = exp(-L)*(1 - exp(-GL.W)); K = max(1, round(ks/p)); Pb = 1 - (1 - p)**K; n = n or GL.levels(B*sqrt(Tp), L, lqa, .03) + 1; att = K/Pb/pf
        up = pool(f, Tp, n)[0] if eng == "hm" else (815 + 49.7*n)/1e3 + .214
        down = pool(f, Tp, n)[1] if eng == "hm" else .95*up
        return att*(cm + .01 + up) + (PROOF[proof](f)[0] + resp)/pf + .2/Pb/pf, (2/Pb + 2)/pf, att, att*(cm + down + .006*Tp) + PROOF[proof](f)[1]/pf
    c = []
    for b in bits:
        rd = (q/2**b)**2/12
        for s1 in range(95000, 150001, 2500):
            for h in (range(23000, 33001, 500) if centred else range(20000, 27001, 250)):
                for hw in ((30000, 40000, 50000, 60000) if centred else (h,)):
                    V, Vw = h*h/Tp - rd, hw*hw/Tp - rd
                    if V <= 2*GL.OM**2: continue
                    om = max(GL.OM**2/V, 32*1183**2*Tp/s1**2)
                    u1, u2, pf = 1280*Tp*(a1/s1)**2, 256*a2*a2*(5/V + 1/Vw), float(CE.hints(h, hw)*CE.box(s1)) if centred else GL.p_hint(h)*pz(s1)**1280
                    if pf > .3 and om < .8: b2 = 49*n2*CE.raised(cp, u1/(u1 + u2), V/Vw)*(u1 + u2); c.append((sqrt(max(b2*GL.ETA/(1 - om), b2 + .016**2)), pf, .192*b))
    k0 = sqrt(2*LN2*count(lq, 64, 1)) - .8; best = None
    ok = lambda xs: min((y for y in xs if y[1] <= lim), default=(1e9, 0, 1, 0))
    c.sort(key=lambda x: ok(price(x[0], x[1], x[2], k0*x[0]*sqrt(Tp) + Tp*x[0]**2/2 + .1, 0, k, 14) for k in (.3, .5, .8, 1.2, 2, 3))[0])
    for B, pf, cm in (c[0], c[4], c[12]):
        lqa = count(lq, 64, div)
        for i in range(12):
            L = brentq(lambda L: GL.clip_mass(Tp, B, L, (32, 2), tol, f) + lqa*LN2 - log(.25), .3*sqrt(Tp)*B, 30*sqrt(Tp)*B, xtol=2e-3)
            n = GL.levels(B*sqrt(Tp), L, lqa, .03) + 1; p = ok(price(B, pf, cm, L, lqa, k/10, n) for k in range(1, 41)); gap = count(lq, p[2], div) - lqa
            if settled(gap, i): break
            lqa += gap
        if best is None or p[0] < best[0]: best = p + (B,)
    return best
pool = lru_cache(None)(lambda f, m, n: tuple(x/1e7 for x in GL.pool(f, m, n, 10000)[:2]))
def glazes(*a, **k): x, y = glaze(*a, 0, **k), glaze(*a, 1, **k); return [x[0], y[0], x[3], x[1], x[2], x[4], y[4]]
GM = head("glaze_modules.py", "near = lambda")
def modules(T, N, lq, form): x, y = (GM["glaze"](T, N, lq, ce, form) for ce in (0, 1)); return [x[0], y[0], x[3], x[1], x[2], x[5], y[5]]
# ---- Moulin and Graupel: the clip alone moves, at half a bit lost, and rounds are those with no cap ----
clip = lambda lq, div=1, more=0: 1.0 if lq == 64 else CL.clip(44 - log2(1.45) + more, 1) if lq == "A" else CL.clip(lq + more, div)
def moulin(a, b, lq, div=1, down=None, rounds=7, attempts=1.75): c = clip(lq, div, 12*CONTROLS); return [(a - 4)*c + 4, b and (b - 4)*c + 4, down and down*c, rounds, attempts*c]
# ---- local tests ----
CL.SUMS.update({("7 of 10, f 3", "r"): (10, 7, 3, .289, 0, 1.0, CJ.ON_RAMP[7]), ("13 of 19, f 6", "r"): (19, 13, 6, .175, 0, 1.0, CJ.ON_RAMP[13]), ("9 of 17, all answer", "a"): (17, 17, 8, 1/9, 0, 1.06, 95)})
del CJ.S["13 0.043"]["matched"]["3.50"]      # this table was solved short of its neighbours' line (2^-35 for about 2^-41), so the slope is read across it
def sums(key, lq, load=1):
    N, T, f, e, *more = row = CL.SUMS[key]; out = []
    CL.at64(key, 0), CL.at64(key, 1)      # the scale to the printed row is cached before a control lengthens the shift
    e *= S*S; CL.SUMS[key] = (N, T, f, e, *more)
    for ce in (0, 1):
        x = lq
        if lq == "A":
            CJ.LEVEL[0] = 204; x = 44 - log2(1.3*CJ.local(N, T, f, e*1.075**2, 39, "matched", 1.9, ce, 0, 0, CL.SUMS[key][5], "eight")[4]*(N - f)/(T - f)); CJ.LEVEL[0] = 116
        out.append(CL.sums_row(key, x, ce))
    CL.SUMS[key] = row
    return [load*out[0][0], load*out[1][0], .97*load*out[0][0], out[0][1], None]
def uncounted(key, answers, load=1):
    """Masked sums for 2^44 attempts with no count of releases, where the theorem pays the answers of each state in 2^44 / K sessions: kB sent plain and centred, log2 of the releases of honest runs
    and of those that the theorem pays, and the bits that the row of sums() loses at that count."""
    N, T, f, e, *more = row = CL.SUMS[key]; out, div = [], (N - f)/(T - f); CL.at64(key, 0), CL.at64(key, 1); e *= S*S; CL.SUMS[key] = (N, T, f, e, *more)
    def at(x, ce): CJ.LEVEL[0] = 204; r = CJ.local(N, T, f, e*1.075**2, x, "matched", 1.9, ce, 0, 0, more[1], "eight"); CJ.LEVEL[0] = 116; return r
    for ce in (0, 1):
        x = 44 - log2(1.3*at(39, ce)[4]*div); r = at(x, ce)
        if not ce:
            had, paid = x + log2(div/r[7]), 44 + log2(min(1, answers/r[3])); CJ.LEVEL[0] = 204
            lost = brentq(lambda b: CJ.slope(T - f, r[5], paid, "matched", round(b, 2)) - r[6] - 1e-9, 1.5, 12, xtol=.01); CJ.LEVEL[0] = 116
        for i in range(4):
            y = 44 + log2(min(1, answers/r[3])) - log2(div/r[7])
            if abs(y - x) < .05 or (i > 1 and y < x): break
            x = y; r = at(x, ce)
        out.append(load*CL.sums_row(key, x, ce)[0])
    CL.SUMS[key] = row
    return out + [had, paid, lost]
# ---- local tests with a check on angles (proofs/dealt-noise.md, Lemmas 5 and 6), with or without a dealt term ----
SW = json.loads((HERE / "_term_rivals_slopes.json").read_text()); BB, VV, LL, V0 = SW["B"], SW["v"], np.arange(-84, -7, 2.0), 2.8e6
TAB = RegularGridInterpolator((np.log(BB), np.log(VV), LL), np.array(SW["slope"])/1e3, bounds_error=False, fill_value=None)
def slope(B, v, lt): return TAB(np.stack(np.broadcast_arrays(np.log(np.maximum(B, BB[0])), np.log(v), np.minimum(lt + 2*np.log2(np.maximum(BB[0]/B, 1)), LL[-1])), -1)) + .02
def sess(p, pf, bits, lim, down):      # kB sent, rounds, releases, attempts and kB received, with down bytes for each session beside the sums
    r = ((s*(176 + 192*bits*k*n + ceil(k*n/8) + 3680*n*u)/1e3, s*(3 - (1 - u)**n), s*n*u, s*k*n, s*(down + 192*bits*k*n)/1e3) for n in (1, 2, 4) for x in (.05, .1, .2, .3, .4, .55, .7, .85, 1, 1.2, 1.4, 1.7, 2, 2.5, 3)
         for k in [max(1, round(x/p/n))] for u in [1 - (1 - p)**k] for s in [1/(1 - (1 - u*pf)**n)])
    return min((y for y in r if y[1] <= lim), default=None)
def angles1(T, nD, f, m, nr, cx, lq, centred, rhos, relx, lim=8.05):
    h0, zz, cand, best = T - f, max(2.6, norm.isf(.01/nr)), [], None; sl = 1 + .027*zz + .31*sqrt(1 + .115*zz + .005*zz*zz)
    h, z, L = (x.ravel() for x in np.meshgrid(np.arange(23000 if centred else 20000, 33001 if centred else 27001, 500.), np.arange(105000, 142001, 4000.), (1.2, 1.6, 2.0, 2.6, 3.4)))
    pf, kw = CE.hints(h, 50000)*CE.box(z) if centred else np.array([CJ.none(x) for x in h])*(1 - 2*norm.sf(524092/z))**1280, 1 + .0315*(L - .6)
    for rho in rhos:
        for bits in (10, 11):
            R, Rd = (q/2**bits)**2/12, (q/2**13)**2/12*nD if rho else 0
            V, V1, lr = (h*h - (T + (rho > 0))*R - Rd)/(T + rho), z*z/(T + rho), lq + np.log2(relx/pf); ok = (V >= 3*V0) & (pf >= .35) & (V1 >= 48*V0)
            wide = (V - V0)/((50000**2 - (T + (rho > 0))*R - Rd)/(T + rho) - V0) if centred else 1
            b2 = np.min([CE.raised(sl, u/(u + w), wide)*(u + w) for a1, a2 in CJ.curve(7.2, 1.475)[2:] for u, w in [(1280*(a1*kw)**2/(V1 - 32*V0), 256*(5 + wide)*(a2*kw)**2/(V - V0))]], axis=0)
            cand.append(np.stack([rho + 0*h, bits + 0*h, pf, L, np.sqrt(np.abs(49*m*b2))*S, V, lr], 1)[ok])
    C = np.concatenate(cand); k = np.full(len(C), 99.)
    for a in (128, 181, 256, 362):
        bud, kk = a*LN2*(C[:, 3] - 204/a - .05), np.zeros(len(C))
        for h in range(h0, T + 1):
            v = (1 - V0/C[:, 5])*(1 + cx*(h - 1))/(h + (C[:, 0]*(nD - min(h - h0, nD))/nD if nD else 0))
            kk = np.maximum(kk, slope(np.maximum(C[:, 4], 1e-4), np.minimum(v, .8), np.log2(2*np.maximum(bud, 1e-9)/a**2/h) - C[:, 6]))
        kk[bud <= 0] = 99; k = np.minimum(k, kk)
    lnA = np.minimum(T*(k*C[:, 4] + C[:, 4]**2/2), 40)
    for i in np.argsort(np.exp(lnA)*192*C[:, 1]/C[:, 2]*1.2 + 3700/C[:, 2])[:12]:
        r = sess(exp(-lnA[i]), C[i, 2], C[i, 1], lim, 130 + (160 if C[i, 0] else 112)*T); kb = max(r[0], r[2]*(192*13 + 3776)/1e3*(C[i, 0] > 0))
        if best is None or kb < best[0]: best = (kb, r[1], exp(lnA[i])/C[i, 2], r[2]*C[i, 2], r[3], r[4])
    return best
def angles(T, nD, f, m, nr, cx, lq, rhos=(0,), load=1, div=1):
    out = []
    for ce in (0, 1):
        x = 38 if lq == "A" else lq + log2(div)*(lq < 64); r = angles1(T, nD, f, m, nr, cx, x, ce, rhos, 1.1)
        for _ in range(4 if lq == "A" else 1): r = angles1(T, nD, f, m, nr, cx, 44 - log2(r[4]) if lq == "A" else x, ce, rhos, max(1, r[3]))
        out.append(r)
    return [load*out[0][0], load*out[1][0], load*out[0][5], out[0][1], out[0][2]]
D, G = W.Design, lambda T, N: T*comb(N, T)
def jobs():
    """cell, setting, design, rungs of core and machinery, mark, function of the cap."""
    for T, N, f, a, e, k, pm in ((17, 25, 8, 17, .1394, ("17 of 25, f 8", "Rime on a ramp"), 363), (13, 19, 6, 13, .1746, ("13 of 19, f 6", "r"), 436), (7, 10, 3, 4, .2895, ("7 of 10, f 3", "r"), 698)):
        c, div = ("majority", "%d of %d, %d corrupt" % (T, N, f)), (N - f)/(T - f)
        yield *c, "Pingo", "3, 1", "proof", lambda lq, T=T, N=N, f=f, a=a, d=div: pingo(D(T, f, a), N*comb(N - 1, a - 1), W.ramp(a, N, f), lq, d, cells=(10,))
        yield *c, "Rime on a ramp", "3, 1", "proof", lambda lq, k=k: sums(k, lq)
        yield *c, "ramp with a check on angles, dealt key", "3, 1", "estimated", lambda lq, T=T, N=N, f=f, e=e, d=div: angles(T, N - T, f, e, G(T, N), .03 if T == 7 else .02, lq, div=d)
        yield *c, "packed Moulin", "1, 1", "Lean" if T != 13 else "computed", lambda lq, x=pm: moulin(x, None, lq, rounds=9.6)
    for T, k, a, hm in ((13, ("13 of 25, all answer", "all-live"), 25, 1370), (9, ("9 of 17, all answer", "a"), 17, 1318), (7, ("7 of 13, all answer", "all-live"), 11, 1270), (5, ("5 of 9, all answer", "all-live"), 7, 1184)):
        N, f = 2*T - 1, T - 1; c = ("helped, all answer", "%d of %d" % (T, N))
        if T == 13:
            for g in (4, 6): yield *c, "dealt Pingo, keys of %d" % (g + 1), "3, 1", "sketch", lambda lq, g=g: pingo(D(25, 12, 25, 1, 1, a=g, kappas=1, gates=False), 25, 1.01/13, lq)
        else: yield *c, "Pingo with helpers, %d draw" % a, "3, 1", "sketch", lambda lq, N=N, f=f, a=a: pingo(D(N, f, a), N*comb(N - 1, a - 1), W.ramp(a, N, f), lq)
        yield *c, "all-live signer", "3, 1", "Lean", lambda lq, k=k: sums(k, lq)
        yield *c, "all-live signer, check on angles", "3, 1", "estimated", lambda lq, N=N, f=f, T=T: angles(N, 0, f, 1.06/T, N, .018, lq)
        c = ("helped, T answer", "%d of %d" % (T, N))
        yield *c, "Pingo with helpers ahead" + ", past its rows"*(T > 9), "3, 1", "sketch", lambda lq, N=N, f=f, T=T: pingo(D(N, f, T, load=1, gates=False, kappas=1), N*comb(N - 1, f), W.ramp(T, N, f), lq, ahead=(f, N), cells=(10, 11))
        yield *c, "helped Moulin", "1, 1", "Lean", lambda lq, x=hm: moulin(x, None, lq)
        m, cx = {5: (1.853, .034), 7: (2.075, .021), 9: (2.235, .02), 13: (2.456, .02)}[T]; rh = [r for r in (1.5, 2, 2.5, 3, 4, 5, 6, 7, 8, 10, 12) if f/3 < r <= f]
        yield *c, "in the cell: tests beside dealt noise", "3, 1", "estimated", lambda lq, T=T, N=N, m=m, cx=cx, rh=rh: angles(T, T - 1, T - 1, m, G(T, N), cx, lq, rh)
    for T, N in ((17, 25), (14, 20), (17, 17), (13, 13), (9, 9)):
        c, div, g = ("unaided", "%d of %d" % (T, N)), N - T + 1, (T - 3)/14
        yield *c, "Glaze", "3, 4a", "proof" if T < 17 else "sketch", lambda lq, T=T, N=N: glazes(T, N, lq)
        for form in ("long", "short"): yield *c, "Glaze on modules, %s pools" % form, "3, 3", "past the rows of its proof", lambda lq, T=T, N=N, form=form: modules(T, N, lq, form)
        grow = 1 + (T - 17)*.0026
        for name, rungs, mark, a, b in (("one block per session, degree 256", "1, 3", "sketch", 2280, 2020), ("one block, degree 256, lopsided key", "3, 3", "estimated", 2074, 1899), ("one block, degree 1,024", "1, 3", "estimated", 1960, 1730), ("one block, large ring", "1, 4a", "sketch", 1870, 1660), ("unaided Moulin", "1, 4a", "proof", 3440, 1000*float(re.search(r"^ *1 \| .* \| \S+ \S+ ([\d.]+) ", (HERE / "ranked_pick_costs.out").read_text(), re.M).group(1)))):
            yield *c, name, rungs, mark, lambda lq, a=a*grow, b=b*grow, d=div: moulin(a, b, lq, d, .89*a)
        yield *c, "Graupel", "1, 4b", "Lean", lambda lq, g=g, d=div: moulin(16.1 + 4.4*g, None, lq, d, 6.1 + 3.6*g, 6, 1.99)
    yield "unaided", "17 of 25", "Glaze, all 25 sign", "3, 4a", "sketch", lambda lq: glazes(17, 25, lq, Tp=25, div=1)
FREE = [("Rime on a ramp, %s, four answers" % k[0], k, 4, 1) for k in (("17 of 25, f 8", "Rime on a ramp"), ("13 of 19, f 6", "r"), ("7 of 10, f 3", "r"))]
FREE += [("all-live signer, %s, two answers" % k[0], k, 2, 1) for k in (("13 of 25, all answer", "all-live"), ("9 of 17, all answer", "a"), ("7 of 13, all answer", "all-live"), ("5 of 9, all answer", "all-live"))]
if __name__ == "__main__":
    J, every = list(jobs()), any if CONTROLS else all      # under the controls a check fails only if each of its entries misses
    if "--all" in sys.argv:
        i, n = [int(x) for x in sys.argv[sys.argv.index("--all") + 1:]] or (0, 1); old = {}
        for j, (*key, fn) in enumerate(J):
            if j % n == i: old["|".join(key)] = [[x and float("%.4g" % x) for x in fn(lq)] for lq in CAPS]; print(json.dumps({"|".join(key): old["|".join(key)]}), flush=True)
        if n == 1: STORE.write_text("{\n" + ",\n".join(json.dumps(k) + ":" + json.dumps(v, separators=(",", ":")) for k, v in old.items()) + "\n}\n")
        sys.exit(0)
    R, near = json.loads(STORE.read_text()), lambda a, b, t: every(abs(x/y - 1) < t for x, y in zip(a, b))
    x = [pingo(D(17, 8, 17), 25*comb(24, 16), W.ramp(17, 25, 8), 64, cells=(10,))[5], pingo(D(25, 12, 25, 1, 1, a=4, kappas=1, gates=False), 25, 1.01/13, 64)[5], pingo(D(9, 4, 5, load=1, gates=False, kappas=1), 9*comb(8, 4), W.ramp(5, 9, 4), 64, ahead=(4, 9), cells=(10,))[5]]
    check("Pingo with no cap sends %.1f, %.1f and %.1f kB (printed 36.4, 57 and 29)" % tuple(x), near(x, (36.4, 56.7, 29), .03))
    x = [glaze(8, 8, 64, 0, lim=5.35, bits=(10,))[0], glaze(16, 16, 64, 0, lim=6.25, bits=(10,))[0], glaze(17, 25, 64, 0, eng="hm", f=8, n2=.1394*1.007, lim=5.25)[0]]
    check("Glaze with no cap sends %.0f, %.0f and %.0f kB, within 5%% of 128 and 687 (glaze_costs.out, on the crate's rows and proofs of 55.5 kB) and 96 (capped_joint.out)" % tuple(x), near(x, (128, 687, 96), .05))
    x = [sums(("17 of 25, f 8", "Rime on a ramp"), 24)[0], angles(5, 4, 4, 1.853, G(5, 9), .034, 30, (2, 2.5, 3))[0], angles(17, 8, 8, .139, G(17, 25), .02, 40)[0], moulin(2280, None, 24, 9)[0]]
    check("a ramp at 2^24, dealt noise at 2^30, angles at 2^40 and one block send %.0f, %.0f, %.0f and %.0f kB (printed 53, 24, 54 and 1,860)" % tuple(x), near(x, (53, 24, 54, 1860), .04))
    x = pingo(D(17, 8, 9, load=1, gates=False, kappas=1), 17*comb(16, 8), W.ramp(9, 17, 8), 64, ahead=(8, 17), cells=(10, 11))[0]
    check("Pingo with helpers ahead at 9 of 17, on cells of 10 or 11 bits, sends %.0f kB in eight rounds (151.6 in helpers_ahead_costs.out, on cells of 10 bits)" % x, near([x], [151.6], .03))
    GAPS.clear(); pingo(D(9, 4, 5, load=1, gates=False, kappas=1), 9*comb(8, 4), W.ramp(5, 9, 4), 24, ahead=(4, 9), cells=(10, 11))
    check("with helpers ahead at 5 of 9 and 2^24, the level of each of %d prices covers its own attempts to 0.02 bit" % len(GAPS), every(g < .02 for g in GAPS))
    x = [glaze(17, 25, 64, ce, Tp=25, div=1, lim=lim, bits=(11,))[0] for ce, lim in ((0, 5.65), (1, 5.55))]
    check("Glaze with all 25 of 17 of 25 signing sends %.0f kB, and %.0f with a centred row, within 5%% of 678 (glaze_costs.out, 633 at its best widths) and 395 (glaze_centred_costs.out)" % tuple(x), near(x, (678, 395), .05))
    x = [angles(5, 4, 4, 1.853, G(5, 9), .034, 24, (2, 2.5, 3))[0], angles(7, 6, 6, 2.075, G(7, 13), .021, 24, (3, 4))[0]]
    check("dealt noise at 2^24 sends %.1f and %.0f kB at 5 of 9 and 7 of 13 (20 and 57 in capped_noise.out, with the filter on challenges)" % tuple(x), near(x, (20, 57), .06))
    x = [glaze(9, 9, 24, 0, proof="old")[0], glaze(17, 17, 24, 0, proof="old")[0]]
    check("with the bytes of rime_capped_costs.py, rows read %.1f and %.0f kB where rime_capped_costs.out has 80.3 and 151" % tuple(x), near(x, (80.3, 151), .01))
    some = [(k, fn) for *k, fn in J if (k[1], k[2]) in (("13 of 19, 6 corrupt", "Pingo"), ("13 of 13", "Glaze on modules, long pools"), ("7 of 13", "all-live signer"), ("9 of 17", "Pingo with helpers ahead"), ("17 of 25", "Glaze, all 25 sign"),
            ("7 of 10, 3 corrupt", "ramp with a check on angles, dealt key"), ("5 of 9", "in the cell: tests beside dealt noise"), ("7 of 10, 3 corrupt", "packed Moulin"))]
    check("a sample of %d stored rows is computed again at 2^24 and at 2^44 attempts" % len(some), len(some) == 8 and every(near(fn(CAPS[i])[:1], R["|".join(k)][i][:1], .01) for k, fn in some for i in (1, 3)))
    show = lambda v: "-" if v is None else "%.3g" % v if v < 1000 else "%d" % float("%.3g" % v)
    print("\nkB sent at 2^20 | 2^24 | 2^30 | 2^44 attempts | 2^64, plain; centred (or the form after the semicolon) || at 2^44 attempts: received, rounds (with no cap for Moulin, one block and Graupel), attempts")
    for cell in dict.fromkeys(tuple(k[:2]) for k in J):
        print("\n%s, %s" % cell)
        for k, v in sorted(((k.split("|"), v) for k, v in R.items() if tuple(k.split("|")[:2]) == cell), key=lambda y: y[1][3][0]):
            print("  %s (%s; %s): " % tuple(k[2:]) + " | ".join(show(y[0]) + ("; " + show(y[1]) if y[1] else "") for y in v) + " || " + ", ".join(show(y) for y in v[3][2:5]) + ((" || ten rounds: " if "ahead" in k[2] else " || five rounds: ") + " | ".join("%s; %s" % (show(y[5]), show(y[6])) for y in v) if "Pingo" in k[2] and len(v[0]) > 5 else " || B %.3f; %.3f" % tuple(v[3][5:]) if len(v[0]) > 5 else ""))
    print("\nThe rows of local tests for 2^44 attempts take a count that stops at the releases of honest runs. Masked sums with no such count: kB sent plain; centred | log2 releases, honest and paid | bits lost by the row above (1.9 allowed)")
    for name, key, answers, load in FREE: print("  %s: %s; %s | %.1f, %.1f | %.1f" % (name, *(show(y) if i < 2 else y for i, y in enumerate(uncounted(key, answers, load)))), flush=True)
    x = [sums(("13 of 25, all answer", "all-live"), 64)[0], uncounted(("13 of 25, all answer", "all-live"), 2)[0], R["helped, all answer|13 of 25|all-live signer|3, 1|Lean"][3][0]]
    check("with no count the all-live signer at 13 of 25 lies between its stored row for 2^44 attempts and a sixth over it (%.0f against %.0f kB), under its price at 2^64" % (x[1], x[2]), x[2] < x[1] < min(x[0], 7/6*x[2]))
    print("\n%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if sum(checks) == (0 if CONTROLS else len(checks)) else 1)
