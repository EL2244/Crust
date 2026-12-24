"""The rivals of rime_capped_costs.py at one cap: Glaze by its own model (with the pool and the proof as measured), on each engine, and Moulin by its clip.

Rounds count from the message on, on a ready pool and with spare blocks committed ahead for the repeats.
"""
from math import comb, exp, hypot, log, log2, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri

import _capped_joint_glaze as GL
import _centred as CE
import _rime_capped as RC
from capped_joint import rest
from capped_level import clip, partners

q, LN2, pz = RC.q, RC.LN2, RC.pz
PROOF = {"hash": lambda T: 56.0, "shared": lambda T: 5.1 + 2.2*(T - 1), "pairs": lambda T: 7.1*(T - 1)}      # kB sent for a call; by vector OLE as in vole_stores.py
coin = lambda n: 815 + 49.7*n      # bytes sent for a coin with a chain of n on the ring, with the 24 bytes of Glaze's links, which the benchmark rows of the engine leave out
def widths(T, centred, staged, bits):
    """(energy weights of the two parts, reserve for smoothing, rate of the format, bytes of a commitment, the variance of five rows over that of a centred row)"""
    rd = (q/2**bits)**2/12
    for s1 in range(95000, 150001, 2500):
        if staged:
            for sa in range(32000, 46001, 2000):
                for sb in range(14000, 22001, 2000):
                    for nb in (204, 276):
                        b1, b2, dr, ok, *g = RC.grids(T, sa, sb, nb, 0, 8)
                        yield 1280*T/s1**2, T*((1536 - nb)/sa**2 + nb/sb**2), 2**-8, RC.hints(sa, sb, nb/1536, log(65536))*pz(s1)**1280*ok*.98, (b1 + b2)/1e3, 1
            continue
        for h in (range(23000, 33001, 500) if centred else range(20000, 27001, 250)):
            for hw in ((30000, 40000, 50000, 60000) if centred else (h,)):
                V, Vw = h*h/T - rd, hw*hw/T - rd; om = max(GL.OM**2/V, 32*1183**2*T/((.97 if centred == 1 else 1)*s1)**2)
                if centred == 2: yield 1280*T/s1**2, 256*(5/V + 1/Vw), om, float(CE.hints(h, hw)*CE.box(s1)), .192*bits, V/Vw
                elif centred: yield 256*T*(4 + 1/.97**2)/s1**2, 256*(5/V + 1/Vw), om, float(ndtr(GL.cen((h, hw))))*pz(s1)**1024*pz(hypot(.97*s1, 34000))**256, .192*bits, 1
                else: yield 1280*T/s1**2, 1536/V, om, GL.p_hint(h)*pz(s1)**1280, .192*bits, 1
def glaze(T, N, lq, eng="ring", proof="hash", centred=0, stock=0, staged=0, lim=8.05, attempts=False, bits=(10, 11), passes=12):
    """kB sent, rounds, attempts, B and the gap of the count. eng: ring (measured pool), module and long (estimates for pools of 16,400 and 200,000), ot (counted, comparators sized to the cap).
    centred: 1 takes an assumed profile for the pass (steered_hints.py), and 2 the measured pass with the raised cap (_centred.py)."""
    n2, div, ot = (1.0 if T == N else rest(T, N, T)), N - T + 1, eng == "ot"; kw = 1 + .0315*(.28/LN2 + .3 - .6)
    z = -ndtri(.02/T); cp = (float(np.polyval((.0010627, .0531692, 1.3516745) if centred == 1 else (.00116394, .0504631, 1.3415686), z)) if stock else GL.cap(N*comb(N - 1, T - 1), int(centred == 1)))*(1.06 if staged else 1)
    pairs = [(sqrt(20/3),)*2] if stock else [(RC.a1_of(x)*kw, x*kw) for x in ((1.475, 1.55, 1.62, 1.7) if staged else (1.475,))]
    tol, unit, resp = GL.TOL + (LN2/256 if ot else 0), 289*1.41/.9/8e3, 3.2 if T == N else 3.7
    def price(B, pf, cm, L, LQ, ks, n=None):
        p = exp(-L)*(1 - exp(-GL.W))*(.712 if ot else 1); K = max(1, round(ks/p)); Pb = 1 - (1 - p)**K; n = n or GL.levels(B*sqrt(T), L, LQ, .03) + 1; att = K/Pb/pf
        if ot: return att*(cm + .09 + unit*(15*partners(T) + (3 + n)*(T - 1)) + .19*(T - 1)) + (58.7 + 1.4*unit*(11*partners(T) + (17 + 1.15*7*(43 - (64 - min(lq, 64))/2))*(T - 1)))/pf, (2/Pb + 3.4)/pf, att
        pool = coin(n)/1e3*(1.22 if eng == "module" else 1) + {"module": 60e3/16400, "long": 60e3/200000}.get(eng, .214)
        return att*(cm + .01 + pool) + (PROOF[proof](T) + resp)/pf + .2/Pb/pf, (2/Pb + 2)/pf, att
    c = []
    for b in bits[:1] if staged else bits:
        for u1, u2, om, pf, cm, wide in widths(T, centred, staged, b):
            if pf > .3 and om < .8:
                b2, e1 = min((u1*a1*a1 + u2*a2*a2, u1*a1*a1) for a1, a2 in pairs); up = CE.raised(cp, e1/b2, wide) if centred == 2 else cp
                c.append((sqrt(max(49*n2*b2*up*GL.ETA/(1 - om), 49*n2*b2*up + .016**2)), pf, cm))
    k0 = 9.2 if lq == 64 else sqrt(2*LN2*(lq + (0 if attempts else 6))) - .8; best = None
    ok = lambda xs: min((y for y in xs if y[1] <= lim), default=(1e9, 0, 1))
    c.sort(key=lambda x: ok(price(x[0], x[1], x[2], k0*x[0]*sqrt(T) + T*x[0]**2/2 + .1, 0, k, 14) for k in (.3, .5, .8, 1.2, 2, 3))[0])
    for B, pf, cm in (c[0], c[4], c[12]):
        LQ = 72 if lq == 64 else lq + (0 if attempts else log2(64*div))
        for i in range(passes):
            L = brentq(lambda L: GL.clip_mass(T, B, L, (32, 2), tol, T - 1) + LQ*LN2 - log(.25), .3*sqrt(T)*B, 30*sqrt(T)*B, xtol=2e-3)
            n = GL.levels(B*sqrt(T), L, LQ, .03) + 1; p = ok(price(B, pf, cm, L, LQ, k/10, n) for k in range(1, 41))
            gap = 0 if lq == 64 or attempts else lq + log2(p[2]*div) - LQ
            if GL.settled(gap, i): break
            LQ += gap
        if best is None or p[0] < best[0]: best = p + (B, gap)
    return best
def covered(r):
    assert r[4] < .02, "the level does not cover the attempts of the row"
    return float("%.4g" % r[0])
MOULIN = {"unaided Moulin": (3300, 3440), "block sessions": (2190, 2280), "block sessions, centred": (1960, 2020), "Graupel": (16.1, 20.5)}
TOKENS = {7: 9.7, 9: 10.1, 11: 10.5, 13: 10.9, 17: 11.9}      # Graupel with tokens and no cap, from turns_costs.out (9 and 11 between its rows)
moulin = lambda name, T, lq, div=1: (MOULIN[name][0] + (MOULIN[name][1] - MOULIN[name][0])*(T - 3)/14 - 4)*clip(lq, div) + 4
