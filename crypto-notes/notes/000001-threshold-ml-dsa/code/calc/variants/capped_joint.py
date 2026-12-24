"""Local tests on masked sums, Glaze and Moulin, priced again under a cap on signatures.

Run: python3 capped_joint.py [--all] [--rows FILE]
A cap Q is the life of the key when one fixed signer set signs. The rows of local tests and of Glaze take over five minutes, so they are
stored in _capped_joint_rows.json, and a sample is computed again. --all computes and stores all of them, and --rows writes the final rows
to a file. The bounds on matched and clipped tables are in _capped_joint_slopes.json (_capped_joint_slopes.py).
Each line gives setting, f, design, rungs of the core and of the machinery, and at each cap the kB: local tests in up to 4.7 rounds, Glaze in up to 7.7 under a cap and 10.4 with none, Moulin and Graupel at their own schedules. Rounds count from the message on, and those of local tests and Glaze take it that spare commitments wait for the repeats of failed sessions and blocks. Brackets give the kB with smaller sessions, which can take more rounds: one attempt a session for local tests, and blocks a fifth of the size for Glaze. For Moulin and Graupel they repeat the figure.
"""
import importlib
import json
import sys
from functools import lru_cache
from math import ceil, comb, exp, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri
from scipy.stats import norm

import _capped_joint_glaze as GL
import _centred as CE
import _pingo as SC
import _ramp_rows as RR
from _all_live import SENT

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "margins"))
lwe = importlib.import_module("_coresvp").lwe
q, ZB, CAPS = 8380417, 524092, (20, 22, 24, 26, 64)
checks, ON_RAMP = [], {T: (RR.SENT[T], RR.CENTRED_SENT[T]) for T in RR.SENT}      # kB at 2^64, plain and with a centred row
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
# ---- keys as hard as (a10, a20) in core-SVP ----
@lru_cache(None)
def curve(a10, a20):
    bits = lambda a1, a2: min(v["bits"] for v in lwe(1280, log2(q), [(a1, 1280), (a2, 1536)], "classical").values())
    t = bits(a10, a20); out = []
    for a1 in (2.6, 3.2, 4, 5, 6, a10, 8.5, 10):
        lo, hi = 0.9, 4.0
        for _ in range(12):
            m = (lo + hi)/2; lo, hi = (lo, m) if bits(a1, m) >= t else (m, hi)
        out.append((a1, a20 if a1 == a10 else hi))
    return out
# ---- slopes: for h honest signers, a shift B and each slope, the least log2 Xi at each order ----
LEVEL = [116]   # bits charged to the order of the Renyi step; capped_level.py also takes 204
ORD = [2.0**(k/4) for k in (24, 25, 26, 27, 28, 29, 30, 32)]; S = json.loads((HERE / "_capped_joint_slopes.json").read_text())
_m = {}
def slope0(h, B, lr, kind, target):
    k = (h, B, round(lr*4)/4, kind, target, LEVEL[0])
    if k in _m: return _m[k]
    lr = k[2]; t = S["%d %s" % (h, B)]; pts = []
    if kind == "main":   # the main term alone, a^2/2 L^2: what a sharper tail bound could at best certify
        src = {s: [log2(a*a/2) + l for a in ORD] for s, l in t["L2"].items()}
    else: src = t[kind]
    for s, x in src.items():
        pts.append((float(s), min(x[i] + lr - log2((target - k[5]/a)*a*log(2)) for i, a in enumerate(ORD) if target > k[5]/a)))
    pts.sort(); r = None
    for (s0, f0), (s1, f1) in zip(pts, pts[1:]):
        if f0 > 0 >= f1: r = s0 + (s1 - s0)*f0/(f0 - f1); break
    if r is None: r = pts[0][0] if pts[0][1] <= 0 else 99.0
    _m[k] = r; return r
def slope(h, B, lr, kind, target):
    if kind == "matched": f = lambda b, l: min(slope0(h, b, l, "matched", target), slope0(h, b, l, "clipped", target))
    else: f = lambda b, l: slope0(h, b, l, kind, target)
    if B <= 0.043: return f("0.043", lr + 2*log2(max(B, 1e-4)/0.043))
    a, b = f("0.043", lr), f("0.09", lr); x = a + (b - a)*(B - 0.043)/0.047
    return min(x, slope(h, B, lr, "clipped", target)) if kind == "matched" else x
# ---- simulated rates at which hints fit with no centred row (steered_hints.py), fitted on the logit scale; a centred row takes _centred.py ----
# They are rates at Rime's filter 2,048. At the 1,250 of these signers they are up to 6% lower (_ramp.py), which the scale to printed rows takes up.
def logit_fit(rows):
    feat = lambda s: [(s/1e4)**i for i in range(4)]
    c = np.linalg.lstsq(np.array([feat(s) for s, p in rows]), np.array([np.log(p/(1-p)) for s, p in rows]), rcond=None)[0]
    return lambda s: 1/(1+np.exp(-np.dot(c, feat(s))))
none = logit_fit([(19000, .9946), (20500, .9791), (22000, .9366), (23500, .8494), (25000, .7110), (26500, .5381), (28000, .3617)])
def session(f, fit, bits, mode):
    best = None
    Ks = [1] if mode == "least" else sorted({max(1, int(round(x/f))) for x in (.1, .15, .2, .25, .3, .35, .4, .45, .6)*(mode == "eight") + (0.5, 0.7, 0.85, 1, 1.2, 1.5, 2)} | {1, 2, 3})
    for K in Ks:
        no, one = (1-f)**K, K*f*(1-f)**(K-1); two = max(0, 1-no-one)
        for both in (0, 1):
            signs = one*fit + two*((1-(1-fit)**2) if both else fit); rel = one + two*(2 if both else 1)
            r = ((112 + 192*bits*K + (K+7)//8 + 3680*rel)/signs/1e3, (3-no)/signs, rel/signs, K)
            if r[1] > {"four": 4.7, "eight": 8.05}.get(mode, 1e9): continue
            if best is None or r[0] < best[0]: best = r
    return best
def local(N, T, f, e, lq, kind, target, centred=0, stock=0, partial=0, cal=1.0, mode="four"):
    g = N-T+1; h = T-f; div = (N-f)/h
    zz = max(2.6, norm.isf(0.01/(N*comb(N-1, T-1)))) if g > 1 else 2.6; sl = (1+.027*zz+.31*(1+.115*zz+.005*zz*zz)**.5)/1.428
    shapes = curve(7.04, 1.403) if partial else [(7.04, 1.403)]; etas = [0, .05, .1, .2, .3, .4, .5, .6, .7, .8, .9, .97] if partial else [0]
    best = None
    for bits in (10, 11):
        R = (q/2**bits)**2/12
        for hh in np.arange(20000 if not centred else 23000, 27001 if not centred else 33001, 250):
            V = hh*hh/T - R
            if V < 4e6: continue
            ph = float(CE.hints(hh, 50000)) if centred else none(hh)
            for z in np.arange(95000, 145001, 2500):
                V1 = z*z/T
                if V1 < 32*3e6: continue
                fit = ph*(CE.box(z) if centred else (1-2*norm.sf(ZB/z))**1280)
                if fit < 0.3: continue
                i1 = 32/(V1-32*2.8e6); i2 = 1/(V-2.8e6)
                wide = (V-2.8e6)/(50000**2/T-R-2.8e6) if centred else 1; i2 *= (5 + wide)/6
                lr = lq + log2(div*(1.0 if lq == 64 else 1/fit)) + (1 if lq == 64 else 0)
                if lq == 64: lr = 65
                if stock: B2 = CE.raised(1.55, 40*i1/(40*i1 + 1536*i2), wide)*49*(20/3)*stock*(40*i1 + 1536*i2); opt = (2.58, 2.58, 0, 0)
                else:
                    B2, opt = None, None
                    for a1, a2 in shapes:
                        t = []
                        for w, a, a0, v in ((0.385*i1, a1, 7.04, V1-32*2.8e6), (0.615*i2, a2, 1.403, V-2.8e6)):
                            c = min(((1-min(1, sqrt(x*h*v/(49*1.02*2**lr*a*a))))**2/(1-x), x) for x in etas)
                            t.append((w*(a/a0)**2*c[0], c[1]))
                        b = 346000*sl*e*cal*(t[0][0]+t[1][0])*CE.raised(1.428*sl, 0.385*i1/(0.385*i1 + 0.615*i2), wide)/(1.428*sl)
                        if B2 is None or b < B2: B2, opt = b, (a1, a2, t[0][1], t[1][1])
                B = sqrt(B2); s = max(slope(h, B, lr, kind, target), 0) if B > 1e-4 else 0
                fa = exp(-min(T*(s*B + B2/2), 40)); c = session(fa, fit, bits, mode)
                if c and (best is None or c[0] < best[0]): best = c + (1/(fa*fit), B, s, fit, bits, hh, z, opt)
    return best
def local_jobs():
    RAMP = [(3, 5, 1, .528), (5, 7, 2, .365), (7, 10, 3, .289), (9, 13, 4, .238), (13, 19, 6, .175), (17, 25, 8, .139), (17, 17, 8, 1/9)]
    LIVE = [(2, 3), (3, 5), (4, 7), (5, 9), (7, 13), (13, 25), (17, 25)]
    jobs = [("Rime on a ramp" if T < N else "all-live, narrow pieces", "%d of %d" % (T, N), N, T, f, e, 0, 1.0) for T, N, f, e in RAMP]
    jobs += [("all-live, narrow pieces", "%d of %d, all answer" % (T, N), N, N, T-1, 1/(N-T+1), 0, 1.06) for T, N in LIVE]
    jobs += [("all-live, stock pieces", "%d of %d, all answer" % (T, N), N, N, T-1, 0, T/N, 1) for T, N in LIVE[:5] + [(7, 10)]]
    jobs += [("all-live, stock pieces", "%d of %d" % (N, N), N, N, f, 0, (f+1)/N, 1) for N, f in ((5, 2), (9, 4), (13, 6), (17, 8))][2:]
    return jobs
def local_rows(job, lq, stretch=1.0):
    name, st, N, T, f, e, stock, cal = job; e, stock = e*stretch, stock*stretch
    forms = [("", "matched", 1.2, 0, 0), (", centred row", "matched", 1.2, 1, 0)]
    if lq < 64:
        forms += [(", main term only", "main", 1.2, 0, 0), (", loss 1.9 bits", "matched", 1.9, 0, 0), (", clipped rule", "clipped", 1.2, 0, 0)]
        if not stock: forms += [(", partial", "matched", 1.2, 0, 1), (", partial, centred row", "matched", 1.2, 1, 1)]
    for tag, kind, target, cen_, par in forms:
        a = local(N, T, f, e, lq, kind, target, cen_, stock, par, cal); b = local(N, T, f, e, lq, kind, target, cen_, stock, par, cal, "least")
        if a is not None: yield dict(setting=st, f=f, design=name + tag, core=2 if stock else 3, machinery="1", cap=lq, attempts=a[4], kB=a[0], rounds=a[1], kB_least=b[0], rounds_least=b[1])
# ---- Glaze: its own model, with the count of attempts as a parameter ----
def even_cap(nr, single, load):
    """The cap of the key check over nr rests, for keys of one width in both parts. A rest that is one uniform piece, as where all N sign, takes a fit to Gaussian rests
    that lies 0.01 to 0.04 above its own cap (key_check_cap.py). A rest that sums many pieces is taken as Gaussian (pingo_cap.py), at the share of the first part."""
    return float(np.polyval((0.00116394, 0.0504631, 1.3415686), -ndtri(0.02/nr))) if single else SC.cap(load, 0.02/nr)
def glaze(a, passes=12, top=1):
    st, T, N, Tp, f, n2, eng, steer, bits, resp, proof, stock, div, lq, partial, name, rungs = a
    cap, levels, clip_mass, p_hint, TAU, LN2, W, TOL, ETA, OM = (getattr(GL, x) for x in "cap levels clip_mass p_hint TAU LN2 W TOL ETA OM".split())
    n2 = n2 if isinstance(n2, float) else rest(*n2)
    D0 = 0.016; nr = N*comb(N-1, T-1) if Tp == T else sum(k*comb(N, k) for k in range(T, N+1))
    kw = 1+0.0315*(0.28/LN2+0.3-0.6); rd = (q/2**bits)**2/12; h = Tp - f
    shapes = [(6.0, 6.0)] if stock == 2 else [(2.582, 2.582)] if stock else ([(x*kw, y*kw) for x, y in curve(7.2, 1.475)] if partial else [(7.2*kw, 1.475*kw)])
    etas = [0, .05, .1, .2, .3, .4, .5, .6, .7, .8, .9] if partial else [0]; pz = lambda s: 1-2*ndtr(-ZB/s); c = []
    for s1 in np.arange(80000 if stock else 95000, 150001, 2500):
        for hh in (np.arange(23000, 33001, 500) if steer else np.arange(20000, 27001, 250)):
            for hw in ((30000, 40000, 45000, 50000, 60000) if steer else (hh,)):
                V = hh*hh/Tp - rd; Vw = hw*hw/Tp - rd
                if V <= 2*OM*OM: continue
                om2 = max(OM*OM/V, 32*1183**2*Tp/s1**2)
                if om2 > 0.8: continue
                pf = float(CE.hints(hh, hw)*CE.box(s1)) if steer else p_hint(hh)*pz(s1)**1280
                if pf < 0.3: continue
                u1 = 1280*Tp/s1**2; u2 = 256*(5/V+1/Vw) if steer else 1536/V
                rel = 2.0**lq*div/pf
                sh = lambda r, v: min((1-min(1, sqrt(x*h*v*(1-om2)/(49*1.02*rel*r*r))))**2/(1-x) for x in etas)
                b2 = min(u1*r1*r1*sh(r1, s1*s1/Tp) + u2*r2*r2*sh(r2, V) for r1, r2 in shapes)
                (r1, r2), base = shapes[0] if len(shapes) == 1 else (7.2, 1.475), even_cap(nr, T == N, u1/(u1 + u2)) if stock else cap(nr)
                cp = CE.raised(base, u1*r1*r1/(u1*r1*r1 + u2*r2*r2), V/Vw)
                B2 = max(TAU*n2*b2*cp*ETA/(1-om2), TAU*n2*b2*cp + D0*D0); c.append((B2**.5, pf, s1, hh, hw))
    def price(B, pf, L, LQ, ks=1.0, n=None):
        p = exp(-L)*(1-exp(-W)); n = n or levels(B*Tp**.5, L, LQ, 0.03) + 1; K = max(1, round(ks/p)); Pb = 1-(1-p)**K
        gu = GL.pool(f, Tp, n, 10000)[0]/1e7 if eng == "hm" else GL.gate(n, eng)[0]
        att = K/Pb/pf
        return att*(1536*bits/8e3+0.01+gu) + (proof+resp)/pf + 0.2/Pb/pf, 1/p/pf, att, (2/Pb+2)/pf
    k0 = 9.2 if lq == 64 else sqrt(2*LN2*(lq+6)) - 0.8; c = [x for x in c if x[0] <= top]      # top holds the search to a bound on B
    c.sort(key=lambda x: price(x[0], x[1], k0*x[0]*Tp**.5+Tp*x[0]**2/2+0.1, 0, n=14)[0]); best = None
    def solve(B, pick):
        """The row that pick takes at a level that covers the attempts of this row; then the level, its count, the chain and the gap of the count."""
        LQ, gap = 72 if lq == 64 else lq + log2(64*div), 0
        for i in range(passes):
            LQ += gap; L = brentq(lambda L: clip_mass(Tp, B, L, (32, 2), TOL, f) + LQ*LN2 - log(0.25), 0.3*sqrt(Tp)*B, 30*sqrt(Tp)*B, xtol=2e-3); n = levels(B*Tp**.5, L, LQ, 0.03) + 1
            p = pick(L, LQ, n); gap = 0 if lq == 64 else lq + log2(p[2]*div) - LQ
            if GL.settled(gap, i): break
        return p, L, LQ, n, gap
    for B, pf, *_ in (c[0], c[3]):
        p, L, LQ, n, gap = solve(B, lambda L, LQ, n: price(B, pf, L, LQ, 1.0, n))
        if best is None or p[0] < best[0][0]: best = p, price(B, pf, L, LQ, 0.2, n), B, pf, gap      # smaller blocks keep the level, which covers their fewer attempts
    p, p4, B, pf, gap = best
    def eight(short=None):
        """The least row in eight rounds over the whole front of widths, as solve gives it, and its B. For controls, short = n keeps the n widths that rank best at a guessed level beside those of the row above."""
        least = lambda b, u, L, LQ, n: min(y for t in [exp(-L)*(1-exp(-W))] for y in (price(b, u, L, LQ, K*t, n) for K in range(1, ceil(4/t) + 1)) if y[3] <= 8.05)
        front, low = [], (2/(1-exp(-3.9)) + 2)/8.05      # widths that no other beats in both B and the pass, and that can reach eight rounds
        for x in sorted(c):
            if x[1] > low: front.append(x[:2]); low = x[1]
        front = [(B, pf)] + sorted(front, key=lambda x: least(*x, k0*x[0]*Tp**.5+Tp*x[0]**2/2+0.1, 0, 14)[0])[:short]
        return min(solve(b, lambda L, LQ, n: least(b, u, L, LQ, n)) + (b,) for b, u in front)
    return dict(setting=st, f=f, design=name + (", centred row" if steer else "") + (", partial" if partial else ""), core=rungs[0], machinery=rungs[1], cap=lq, attempts=p[1], kB=p[0], rounds=p[3],
                kB_least=p4[0], rounds_least=p4[3], B=B, gap=gap, eight=eight)
@lru_cache(None)
def rest(T, N, Tp):
    ty = [(g, 0) for g in range(1, N-T+1)]; v, p = GL.opt(T, N, ty, lambda p: GL.rest(T, N, T, ty, p), seeds=3)
    return GL.rest(T, N, Tp, ty, p)*(1.01 if comb(N, T-1)/p[0] > 1e4 else 1)
def glaze_jobs():
    base, J = [], []
    for T, N, f, e in ((5, 7, 2, .3654), (7, 10, 3, .2895), (9, 13, 4, .2376), (13, 19, 6, .1746), (17, 25, 8, .1394)): base.append(("%d of %d" % (T, N), T, N, T, f, e*1.007, "hm", 10, 3.7, 72.1, 0, (N-f)/(T-f), "Glaze on a ramp", (3, "1")))
    base.append(("3 of 5", 3, 5, 3, 2, (3, 5, 3), "ring", 10, 3.7, 70.0, 0, 3, "Glaze", (3, "4a")))
    base.append(("17 of 17", 17, 17, 17, 16, 1.0, "ring", 11, 3.2, 72.1, 0, 1, "Glaze", (3, "4a")))
    base.append(("17 of 25", 17, 25, 17, 16, (17, 25, 17), "ring", 11, 3.2, 72.1, 0, 9, "Glaze", (3, "4a")))
    base.append(("17 of 25, all answer", 17, 25, 25, 16, (17, 25, 25), "ring", 11, 3.2, 72.1, 0, 1, "Glaze with more signers", (3, "4a")))
    for st, T, N, Tp, f, e, eng, bits, resp, proof, stock, div, name, rg in base:
        for lq in CAPS:
            if Tp <= 5 and lq in (22, 26): continue
            for steer in (0, 1):
                for par in ((0, 1) if lq <= 22 and not stock and Tp >= 7 and eng != "hm" else (0,)): J.append((st, T, N, Tp, f, e, eng, steer, bits, resp, proof, stock, div, lq, par, name, rg))
    return sorted(J, key=lambda j: -j[3])
# ---- Moulin: the clip alone moves (B = 0.0523, atlas/capped-joint-nonce.py), at half a bit lost in place of 0.003 ----
def moulin():
    B = 0.0523; tail = lambda x: norm.sf(x); lost = lambda k: tail(k-B/2)/exp(k*B) - tail(k+B/2)
    a, b = exp(9*B), exp(B*brentq(lambda x: log(2**30*1.76*lost(x)/(2**60*lost(9))), 2, 9))
    check("control: M is %.3f at 9 deviations (1.601), and %.3f at a cap of 2^30 and the printed total (1.403)" % (a, b), round(a, 3) == 1.601 and round(b, 3) == 1.403)
    P = [("2 of 3", 1, "helped Moulin", 736, 20, 1, "1 or 2", "1"), ("3 of 5", 2, "helped Moulin", 985, 20, 1, "1 or 2", "1"), ("4 of 7", 3, "helped Moulin", 1110, 20, 1, "1 or 2", "1"), ("5 of 9", 4, "helped Moulin", 1184, 20, 1, "1 or 2", "1"),
         ("7 of 13", 6, "helped Moulin", 1270, 20, 1, "1 or 2", "1"), ("13 of 25", 12, "helped Moulin", 1370, 20, 1, "1 or 2", "1"), ("13 of 25", 12, "helped Moulin on lines (estimated)", 509, 20, 1, "1 or 2", "1"),
         ("7 of 10", 3, "packed Moulin", 698, 15, 1, "1 or 2", "1"), ("7 of 10", 3, "majority Moulin on lines", 397, 15, 7/4, "1 or 2", "1"), ("17 of 25", 8, "majority Moulin", 1298, 17, 17/9, "1 or 2", "1"), ("17 of 25", 8, "majority Moulin on lines", 470, 17, 17/9, "1 or 2", "1"),
         ("17 of 25", 8, "packed Moulin", 363, 17, 1, "1 or 2", "1"), ("17 of 25", 8, "packed Moulin on lines", 177, 17, 1, "1 or 2", "1"),
         ("3 of 5", 2, "unaided Moulin", 3300, 19, 3, "1 or 2", "4a"), ("17 of 25", 16, "unaided Moulin", 3440, 20, 9, "1 or 2", "4a"), ("17 of 25", 16, "block sessions", 2280, 20, 9, "1 or 2", "3"),
         ("3 of 5", 2, "Graupel", 16.1, 4, 3, "1", "4b"), ("17 of 25", 16, "Graupel", 20.5, 4, 9, "1", "4b")]
    for st, f, name, kb, on, div, rc, rm in P:
        for lq in CAPS:
            k = 9 if lq == 64 else brentq(lambda x: log(2**lq*div*1.45*lost(x)/0.35), 1, 9); r = exp(B*(k-9))
            yield dict(setting=st, f=f, design=name, core=rc, machinery=rm, cap=lq, attempts=1.74*r, kB=(kb-4)*r+4, rounds=None)
# ---- Glaze with no cap beside the rows that ideas/test-hidden/glaze.md and glaze_ramp_rows.py print, which take a proof of 55.5 kB ----
def printed_glaze(R):
    PR = {("Glaze on a ramp", "5 of 7", 0): 70, ("Glaze on a ramp", "7 of 10", 0): 73, ("Glaze on a ramp", "9 of 13", 0): 76, ("Glaze on a ramp", "13 of 19", 0): 84, ("Glaze on a ramp", "17 of 25", 0): 96,
          ("Glaze", "3 of 5", 0): 80, ("Glaze", "17 of 17", 0): 796, ("Glaze", "17 of 17", 1): 469, ("Glaze", "17 of 25", 0): 8733, ("Glaze", "17 of 25", 1): 3725,
          ("Glaze with more signers", "17 of 25, all answer", 0): 625, ("Glaze with more signers", "17 of 25, all answer", 1): 395}
    off, full = {True: [], False: []}, []
    for j in glaze_jobs():
        k = (j[15], j[0], j[7])
        if j[13] == 64 and k in PR:
            name = k[0] + ", centred row"*k[2]; a = next(r["kB"] for r in R if (r["design"], r["setting"], r["cap"]) == (name, k[1], 64))
            b = glaze(j[:10] + (55.5,) + j[11:])["kB"]; off[j[6] == "ring"].append(b/PR[k] - 1); full += [a/PR[k] - 1]*(j[6] != "ring")
            print("control %s %s: model %.0f, with the shorter proof %.0f, printed %d, ratio %.2f" % (name, k[1], a, b, PR[k], PR[k]/b))
    check("with the shorter proof, Glaze's model returns five printed rows on Shamir shares within 5%%; with its own proof it misses %d of them (seen to fail)" % sum(abs(x) > .05 for x in full), len(off[False]) == 5 and all(abs(x) < .05 for x in off[False]) and all(abs(x) > .05 for x in full))
    check("on the ring engine it lies %.0f to %.0f%% under seven printed rows" % (-100*max(off[True]), -100*min(off[True])), len(off[True]) == 7 and all(.04 < -x < .17 for x in off[True]))
# ---- merge: rows of local tests are scaled so that the row at 2^64 is the printed one (log interpolation down to 5 kB) ----
def merge(R):
    PR = {**{("Rime on a ramp", "%d of %d" % (T, N)): ON_RAMP[T][0] for T, N in ((3, 5), (5, 7), (7, 10), (9, 13), (13, 19), (17, 25))},
          ("all-live, narrow pieces", "5 of 9, all answer"): SENT["narrow", 5], ("all-live, narrow pieces", "17 of 25, all answer"): SENT["narrow", 17], ("all-live, narrow pieces", "13 of 25, all answer"): 353,
          ("all-live, stock pieces", "3 of 5, all answer"): SENT["stock", 3], ("all-live, stock pieces", "4 of 7, all answer"): SENT["stock", 4], ("all-live, stock pieces", "5 of 9, all answer"): SENT["stock", 5], ("all-live, stock pieces", "7 of 10, all answer"): SENT["stock", 7]}
    at64 = {(r["design"], r["setting"], r["f"]): r["kB"] for r in R if r["cap"] == 64}
    ratios = []
    for (d, st), v in PR.items():
        m = [x for (a, b, f), x in at64.items() if (a, b) == (d, st)][-1]; print("control %s %s: model %.0f, printed %.0f, ratio %.2f" % (d, st, m, v, v/m)); ratios.append(v/m)
    check("the model of local tests lies 7 to 35% under its printed rows, so each family is scaled", all(1.07 < x < 1.55 for x in ratios))
    for r in R:
        fam = next((x for x in ("Rime on a ramp", "all-live, narrow pieces", "all-live, stock pieces") if r["design"].startswith(x)), None)
        if fam:
            m = at64[(fam, r["setting"], r["f"])]; ratio = PR[(fam, r["setting"])]/m if (fam, r["setting"]) in PR else (1.18 if "narrow" in fam or m < 30 else 1.45)
            c = at64.get((fam + ", centred row", r["setting"], r["f"])) if "centred" in r["design"] else m
            if fam == "Rime on a ramp" and "centred" in r["design"]: ratio = ON_RAMP[int(r["setting"].split()[0])][1]/c
            for k in ("kB", "kB_least"): r[k + "_model"] = r[k]; r[k] = r[k]*ratio**min(1, max(0, log(r["kB_model"]/5)/log(c/5)))
    G = {}
    for r in R: G.setdefault((r["setting"], r["f"], r["design"], r["core"], r["machinery"]), {})[r["cap"]] = r
    for k, v in G.items(): print(*k, "|", " | ".join("%d: %.3g (%.3g)" % (c, x["kB"], x.get("kB_least", x["kB"])) for c, x in sorted(v.items())))
KEY, VALUES, STORE = ("setting", "f", "design", "core", "machinery"), ("cap", "attempts", "kB", "rounds", "kB_least", "rounds_least"), HERE / "_capped_joint_rows.json"
def store(R):
    G = {}
    for r in R: G.setdefault(tuple(r[k] for k in KEY), []).append([float("%.7g" % r[k]) if k != "cap" else r[k] for k in VALUES])
    STORE.write_text("[\n" + ",\n".join(json.dumps([*k, v], separators=(",", ":")) for k, v in G.items()) + "\n]\n")
if __name__ == "__main__":
    if "--all" in sys.argv:
        G = [glaze(j) for j in glaze_jobs()]; assert all(r["gap"] < .02 for r in G); store([r for j in local_jobs() for lq in CAPS for r in local_rows(j, lq)] + G)
    R = [dict(zip(KEY + VALUES, x[:5] + v)) for x in json.loads(STORE.read_text()) for v in x[5]]
    at = {tuple(r[k] for k in KEY + ("cap",)): r for r in R}
    off = lambda rows: max(abs(r[k]/at[tuple(r[x] for x in KEY + ("cap",))][k] - 1) for r in rows for k in VALUES)
    some = [(j, lq) for j in local_jobs() for lq in CAPS if (j[1], bool(j[6]), lq) in (("9 of 13", False, 22), ("17 of 25", False, 64), ("13 of 25, all answer", False, 26), ("4 of 7, all answer", True, 24), ("7 of 10, all answer", True, 26))]
    check("local tests: a sample of the stored rows is computed again", len(some) == 5 and off([r for j, lq in some for r in local_rows(j, lq)]) < 1e-4)
    check("control: with shifts of 5% more energy it is missed", off(local_rows(*some[1], 1.05)) > .05)
    some = [j for j in glaze_jobs() if (j[0], j[13], j[15]) in (("9 of 13", 22, "Glaze on a ramp"), ("17 of 25", 64, "Glaze on a ramp"), ("17 of 25, all answer", 22, "Glaze with more signers"), ("17 of 17", 20, "Glaze"), ("3 of 5", 24, "Glaze"))]
    check("Glaze: a sample of %d stored rows is computed again" % len(some), off([glaze(j) for j in some]) < 2e-3)      # the level is solved to 0.002
    check("control: with a count four times higher it is missed", all(off([glaze(j[:12] + (4*j[12],) + j[13:])]) > .02 for j in some if j[0] == "17 of 17"))
    x = [glaze(j, n)["gap"] for j in glaze_jobs() if (j[0], j[13], j[7], j[15]) == ("17 of 25", 24, 0, "Glaze") for n in (12, 2)]
    check("Glaze at 17 of 25 and 2^24: the level covers the attempts of its row within %.3f bit, and after two passes on the count it is %.2f bit short (seen to fail)" % (max(x[0], 0), x[1]), len(x) == 2 and x[0] < .02 < x[1])
    x = [glaze(j)["B"] for j in glaze_jobs() if (j[0], j[7], j[15]) == ("17 of 25", 1, "Glaze") and j[13] < 64 and not j[14]]
    check("B at 2^20 to 2^26 against the 0.157 of Glaze's proof: %.4f, %.4f, %.4f and %.4f at 17 of 25 with a centred row; a line at 0.16 misses the first (seen to fail)" % tuple(x), [b > GL.RANGE for b in x] == [True, False, False, False] and x[0] < .16 and min(x) > .99*GL.RANGE)
    top = even_cap(25*comb(24, 16), 0, .03); check("the cap of the key check on sums of pieces rises from %.2f at 25 rests to %.2f at 17 of 25" % (even_cap(25, 0, .03), top), abs(top - 1.72) < .01)
    job = ("9 of 13", 9, 13, 9, 4, .2376*1.007, "hm", 0, 10, 3.7, 72.1, 2, 1, 22, 0, "Glaze on a ramp at width 6", (2, "1")); a = glaze(job)["attempts"]
    held, even_cap = even_cap, lambda *x: 1.4; b = glaze(job)["attempts"]; even_cap = held
    check("control: with a cap of 1.4 at any count of rests, Glaze on a ramp at width 6 takes %.1f attempts at 9 of 13 in place of %.1f" % (b, a), b < .95*a)
    check("no stored row of matched tables lies above the clipped rule", all(r["kB"] <= 1.001*at[k]["kB"] for r in R for k in [(r["setting"], r["f"], r["design"] + ", clipped rule", r["core"], r["machinery"], r["cap"])] if k in at))
    a, b = (min(slope0(4, x, 26.5, k, 1.2) for k in ("matched", "clipped")) for x in ("0.043", "0.09"))
    check("control: the line through the least slopes alone passes the clipped rule at B = 0.13", a + (b - a)*(.13 - .043)/.047 > slope(4, .13, 26.5, "clipped", 1.2) + .01)
    print("slopes at B = 0.043 for h = 3, 4, 5, 7, 9, 13, at a cap of 2^24 (2^25.25 releases) and with no cap (2^65):", *["%.1f, %.1f;" % (slope(h, .043, 25.25, "matched", 1.2), slope(h, .043, 65, "matched", 1.2)) for h in (3, 4, 5, 7, 9, 13)])
    printed_glaze(R); R += moulin(); merge(R)
    if "--rows" in sys.argv: Path(sys.argv[sys.argv.index("--rows") + 1]).write_text(json.dumps(R))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
