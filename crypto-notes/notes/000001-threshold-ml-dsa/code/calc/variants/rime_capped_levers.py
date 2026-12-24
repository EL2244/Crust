"""Levers on the staged opening: factors on bytes, the pick by predicted hints, shaped nonces and the threshold on offsets.

Run: python3 rime_capped_levers.py   (a few minutes)
A model: each place is refined if that lowers 1/width^2 + lambda P(hint), steering tilts the places by ln J nats in all, and the
shift falls as width^-0.643. Exponents are those near a cap of 2^24 at a width of 30,000.
"""
import sys
from functools import lru_cache
from math import e as euler
from math import exp, log, log2, pi, sqrt

import numpy as np
from scipy.optimize import brentq
from scipy.special import ndtr
from scipy.stats import chi2, norm, poisson

from rime_capped_rates import rate

g2, s0, G, q, ok = 261888.0, (49*2**26/12)**0.5, 512, 8380417, []
def check(name, holds): ok.append(bool(holds)); print(("ok   " if holds else "FAIL ") + name, flush=True)
d = (np.arange(G) + 0.5)/G*2*g2 - g2; k = np.fft.rfftfreq(G, 1/G)
H = lambda s: ndtr(-(g2 - d)/sqrt(s*s + s0*s0)) + ndtr(-(g2 + d)/sqrt(s*s + s0*s0))
blur = lambda f, s: np.fft.irfft(np.fft.rfft(f)*np.exp(-2*pi*pi*k*k*s*s/(2*g2)**2), G)
def solve(lv, lam, lnj, m):
    V, go = 1/lv[-1]**2 + lam*H(lv[-1]), []
    for l in range(len(lv) - 2, -1, -1):
        stop, cont = 1/lv[l]**2 + lam*H(lv[l]), blur(V, sqrt(lv[l]**2 - lv[l+1]**2)); go.insert(0, stop - cont); V = np.minimum(stop, cont)
    w = np.ones(G)
    if lnj:
        U = (V - V.min())/V.std(); t = lambda x: np.exp(-x*U)/np.exp(-x*U).mean()
        w = t(brentq(lambda x: (t(x)*np.log(t(x))).mean()*m - (lnj - log(4*pi*lnj)/2 + 0.3), 0, 50))
    R = h = 0; fr, w0 = [], w
    for l in range(len(lv)):
        st = w*(go[l] <= 0 if l < len(lv) - 1 else 1); R += st.mean()/lv[l]**2; h += (st*H(lv[l])).mean(); fr.append(w.mean())
        if l < len(lv) - 1: w = np.maximum(blur(w*(go[l] > 0), sqrt(lv[l]**2 - lv[l+1]**2)), 0)
    return R*m, h*m, fr, w0, go
@lru_cache(None)
def front(lv, lnj, m): return [solve(lv, exp(x), lnj, m)[:3] for x in (np.arange(-22, -15, 0.25) if len(lv) > 1 else (-18.4,))]
LEVELS = {1: [(s,) for s in range(18000, 28000, 500)], 2: [(a, b) for a in (34000, 38000, 42000, 46000) for b in range(12500, 23001, 1500)],
          3: [(50000, b, c) for b in (26000, 31000) for c in (13500, 16000, 18500)]}
def best(T, E, bits_j, stages=2, fixed=0, rest=0, loose=0, free=False, z=1.0):
    """Least bytes times attempts. fixed places are centred up to a deviation rest, but loose of them; free ones send four bits."""
    m, out = 1536 - fixed, []
    for lv in LEVELS[stages]:
        for R, h, fr in front(lv, bits_j*log(2), m):
            for sc in ((60000, 70000, 80000) if fixed else (1,)):
                hc = (fixed - loose)*2*ndtr(-g2/sqrt(sc*sc + s0*s0 + rest*rest)) + loose*H(sc).mean()
                b = m*log2(q*0.604*sqrt(T)/lv[0]) + fixed*(4 if free else log2(q*0.604*sqrt(T)/sc))
                b += sum(m*fr[l]*log2(9*lv[l-1]*0.8*sqrt(T)/(0.87*lv[l])) for l in range(1, len(lv)))
                out.append(b/8*exp(E*(sqrt(1536/(R + fixed/sc**2))/30000)**-0.643*z**-0.357)/poisson.cdf(55, h + hc))
    return min(out)
widest = lambda ls, j: max((sqrt(1536/R), lv, fr) for lv in ls for R, h, fr in front(lv, j*log(2), 1536) if h <= 50.6)
found = [(j, *widest(ls, j)) for j in (0, 9) for ls in ([(s,) for s in range(12000, 22000, 100)], [(32016, 12360), (36000, 14000), (40000, 16000)])]
print("widths at 75%, one and two stages, no offsets and 512:", [round(x[1]) for x in found])
drawn = lambda f: [rate(round(f*lv[0]), round(f*lv[-1]), 6*round(256*fr[-1])*(len(lv) > 1), 64, 1, 600, steer=j > 0)[1] for j, _, lv, fr in found]      # the draws of rime_capped_rates.py
low, high = drawn(0.98), drawn(1.04)
check("draws fit with %.2f, %.2f, %.2f and %.2f at 0.98 times these widths, and with %.2f, %.2f, %.2f and %.2f at 1.04 times" % (*low, *high), min(low) > 0.75 > max(high))
check("control seen to fail: with no offsets two stages do not reach the width that 512 offsets give", found[1][1] < 0.9*found[3][1])
rows = [("one stage", dict(bits_j=12, stages=1)), ("no offsets", dict(bits_j=0)), ("2^8 offsets", dict(bits_j=8)), ("2^16", dict(bits_j=16)), ("2^20", dict(bits_j=20)), ("three stages", dict(bits_j=12, stages=3)),
        ("centred row, 2^12", dict(bits_j=12, fixed=256, rest=28000, loose=25, z=0.98)), ("centred row, 2^8", dict(bits_j=8, fixed=256, rest=28000, loose=25, z=0.98))]
rows += [("coset, %d places" % n, dict(bits_j=12, fixed=n, rest=12000, free=True, z=0.998)) for n in (107, 172, 196)]
SIZES = ((9, 2.55), (13, 4.4), (17, 6.5)); base = [best(T, E, 12) for T, E in SIZES]
print("factors on bytes at T = 9, 13, 17")
for name, kw in rows: print("  %s:" % name, *["%.2f" % (best(T, E, **kw)/b) for (T, E), b in zip(SIZES, base)], flush=True)
for t, more in ((1, 1.001), (2, 1.004), (3, 1.01)): print("  %d fixed places of c:" % t, *["%.2f" % (best(T, E*sqrt(1 - t/49)*more, 12)/b) for (T, E), b in zip(SIZES, base)])
print("  coset 172, 2^16, one fixed place:", *["%.2f" % (best(T, E*sqrt(48/49), 16, fixed=172, rest=12000, free=True, z=0.998)/b) for (T, E), b in zip(SIZES, base)])

rng = np.random.default_rng(3)
def fits(p):
    f = np.zeros(56); f[0] = 1
    for x in p[p > 1e-6]: f[1:] = f[1:]*(1 - x) + f[:-1]*x; f[0] *= 1 - x
    return f.sum()
print("rate of hints: one challenge, best 3 of 4, best 7 of 10, best of 8")
for A, B, n in ((42000, 18500, 240), (38000, 15500, 228)):
    R, h, fr, w, go = min((solve((A, B), exp(x), log(4096), 1536) for x in np.arange(-22, -15, 0.05)), key=lambda r: abs(r[2][1] - n/1536)); res = []
    for it in range(120):
        i = rng.choice(G, 1536, p=w/w.sum()); x, s = d[i].copy(), np.full(1536, float(A)); I = np.argsort(-go[0][i], kind="stable")[:n]
        x[I] = (x[I] + rng.normal(0, sqrt(A*A - B*B), n) + g2) % (2*g2) - g2; s[I] = B
        u = x + rng.normal(0, s0, (10, 1536)); p = ndtr((u - g2)/s) + ndtr((-g2 - u)/s); ps, mu = np.array([fits(r) for r in p]), p.sum(1)
        res.append((ps.mean(), ps[:4][np.argsort(mu[:4])[:3]].mean(), ps[np.argsort(mu)[:7]].mean(), ps[np.argmin(mu[:8])]))
    print("  widths %d and %d:" % (A, B), *["%.2f" % x for x in np.mean(res, axis=0)])

w = np.linspace(120, 430, 311); pw = chi2.pdf(w, 255); pw /= pw.sum(); z = np.linspace(-9, 9, 1801); pz = norm.pdf(z); pz /= pz.sum(); ks = np.arange(5, 200.0)
lost = lambda v, t, lm: float(pz @ (1 - np.exp(-np.maximum((-z*z/2 + (1 - t)*(z - v)**2/2)[:, None] - t*w/2 - 128*log(1 - t) - lm, 0))) @ pw)
moment = lambda v, t, lm: np.min(np.exp(128*(-ks*log(1 - t) - np.log(1 + ks*t)) + ks*(ks + 1)*(1 - t)*v*v/(2*(1 + ks*t)) - ks*lm)/(euler*ks))
print("shaped nonce, ln M over that of the plain test at a shift of 0.087: exact, by moments")
for bits in (24, 30, 40, 64):
    f = lambda fn, t: brentq(lambda lm: log(fn(0.087, t, lm) + 1e-300) + bits*log(2), 0.05, 1.3); plain = f(moment if bits == 64 else lost, 0)
    print("  lost mass 2^-%d:" % bits, *(["%.3f" % (min(f(fn, t) for t in (0.001, 0.002, 0.003))/plain) for fn in (lost, moment)] if bits < 64 else ["both by moments %.3f" % (min(f(moment, t) for t in (0.001, 0.002, 0.003))/plain)]))

n = 32; dist = np.minimum(np.arange(n), n - 1 - np.arange(n)); sc = np.maximum(9 - dist, 0)**2; cum = np.cumsum(np.fft.irfft(np.fft.rfft(np.bincount(sc)/n, 1 << 17)**1536, 1 << 17).clip(0))
cut = int(np.searchsorted(cum, 2.0**-7)); hits, inc = 0, np.zeros((2, 256))
for it in range(10):
    x = rng.integers(0, n, (20000, 1536), dtype=np.int8); good = x[sc[x].sum(1) <= cut]; hits += len(good)
    for v in good: inc[0][np.argsort(dist[v[:256]] + rng.random(256)/2)[:40]] += 1; inc[1][np.argsort(dist[v[:256]], kind="stable")[:40]] += 1
ratio = inc[:, :128].sum(1)/inc[:, 128:].sum(1); print("threshold on a score of 32 cells: exact chance %.5f, measured %.5f; halves of a row in I: %.3f with random ties, %.3f by index" % (cum[cut], hits/2e5, *ratio))
check("the exact chance returns, and the set is even", abs(hits/2e5/cum[cut] - 1) < 0.1 and abs(ratio[0] - 1) < 0.03); check("control seen to fail: ties by index", ratio[1] > 1.1)
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
