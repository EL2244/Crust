"""The bound of proofs/lower-bounds/reject-earned.md, read on ML-DSA-65's verifier at exactly 17 of 25.

Run: python3 earned_wider_road.py   (about five minutes on two cores)
Widths and their prices are pairs that security/margins.md prices. The control reads the same code on ML-DSA-87, where that file prints 26 and 20 attempts.
A larger covariance only shortens each shift, so b_0 and the share of one term are read with all variances raised to the best of some floors.
"""
import sys
from itertools import product
from math import log, pi, sqrt
from multiprocessing import Pool

import numpy as np

import _earned_road_end as RD
RE, T, checks, FLOORS = RD.RE, 17, [], (0, *range(8000, 22001, 2000), 26000, 30000)
RD.TOPS = np.geomspace(1e-4, 1, 70)
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
extra = lambda sr: round(512*RE.ndtr(-RE.G2/sqrt(57000**2 + sr*sr)) + .05, 2)
def hint(j):
    """The model's chance that the hints fit, without its factor beside a centred row (RE.F[fm]["wider"]): m places of each scored row are narrower than sa, and m2 of these have the width sc."""
    fm, lnj, sa, sb, sc, m, m2, sr = j; f = RE.F[fm]; n = 256*(f["k"] - 1)
    if not m2: return RE.hints(fm, sa, sb, max(m, 1)/256, n, extra(sr), lnj)
    s0 = sqrt(f["tau"]*2**26/12); RE.RL._H = lambda s: RE.ndtr(-RE._d/np.hypot(s, s0)) + RE.ndtr(-(2*RE.G2 - RE._d)/np.hypot(s, s0))
    mu, var = RE.RL.solve3(sa, sb, sc, m/256, m2/256, lnj, n); return float(RE.ndtr((f["om"] + .5 - mu - .9 - extra(sr))/sqrt(var + extra(sr))))
def two(fm, lnj, low, ms): return [(fm, lnj, sa, sb, sb, m, 0, sr) for sa, sb, m, sr in product(range(26000, 66001, 2000), low, ms, (55000, 65000, 80000)) if sb <= sa and (m == 0) == (sa == sb)]
J16, J22, MID = log(2.0**16), log(2.0**22), list(range(12000, 30001, 1000))
GRID = {"87": two(87, J16, MID, (0, 13, 27, 41, 55, 69, 83)), "87, low": two(87, J16, [2000, 4000, 8000] + MID, (0, 1, 4, 13, 27, 41, 55, 69)), "two": two(65, J22, [2000, 4000, 6000, 8000, 10000] + MID, (0, 1, 2, 4, 7, 13, 27, 34, 41, 48, 55, 69, 83)),
        "three": [(65, J22, sa, sb, sc, m, m2, 72000) for sa, sb, sc, m, m2 in product(range(48000, 62001, 2000), range(22000, 34001, 3000), (2000, 4000, 8000, 12000, 14000, 16000, 18000, 20000), (32, 40, 48, 56), (2, 4, 7, 10, 14, 20))]}
H, FIRST = {}, {}      # FIRST may give a grid its own widths of the response
def bound(j):
    """The least attempts over all shapes and orders, kB at the fewest bytes of commitments on normal noise, these bytes, w (a - 1) at the least, the gap of the last turn, and the shape at the least, with the verifier's share last."""
    grid, pair, P, L, m0, how, peak, tau, pick, floors = j; fm = GRID[grid][0][0]; k, l = RE.F[fm]["k"], RE.F[fm]["l"]; whole, point, g = T*sqrt(T*m0), sqrt(T*m0), 9
    if how == "unequal": s = T - 1 + (T*m0 - T + 1)**(1/3); whole, point, g = s**1.5, sqrt(s), 1
    f = np.array([(s1, *x[2:], min(1, RE.RL.picked(h, pick)*RE.box(fm, s1))) for x, h in zip(GRID[grid], H[grid]) if h > .02 for s1 in FIRST.get(grid, range(97000, 172001, 3000))])
    s1, sa, sb, sc, m, m2, sr, cv = f.T; Q = g*2.0**44; err = T*sqrt(L*RD.LN2/Q); at = []      # err is the last term of the theorem
    for u in floors:
        a_, b_, c_ = (np.maximum(x, u) for x in (sa, sb, sc)); b2 = tau*(pair[0]**2*256*l/s1**2 + pair[1]**2*(256/sr**2 + (k - 1)*((256 - m)/a_**2 + (m - m2)/b_**2 + m2/c_**2)))
        at.append((np.sqrt(b2), np.minimum(np.searchsorted(RD.TOPS, peak*np.maximum(pair[1]**2/c_**2, pair[0]**2/s1**2)/b2), len(RD.TOPS) - 1)))
    bits = lambda s: np.log2(8380417*sqrt(T)/(s*sqrt(2*pi*np.e))); by = ((256*bits(sr) + (k - 1)*((256 - m)*bits(sa) + (m - m2)*bits(sb) + m2*bits(sc)))/8).min()
    i = int(np.argmin(6.3*whole*at[0][0] - np.log(cv))); nubar, a = round(point*at[0][0][i], 5), np.geomspace(P/L, 120*P/L, 17)
    def read(cap):
        out = np.full(len(f), np.inf)
        for lo, hi in zip(a, list(a[1:]) + [np.inf]):
            lam, best = (lo - 1)*RD.LN2*(L if hi == np.inf else (L*hi - P)/(hi - 1)), 0
            for x in (.04, .09):
                kap, ln_a = RD.line(nubar, lo, x*Q/(T*lam*cap))
                for b0, row in at:
                    s = np.minimum(kap*whole*b0, 13.99); u = (s/.25).astype(int); w = s/.25 - u
                    best = np.maximum(best, (1 - 1.001*x - err*cap)/(cv*np.exp(T*ln_a + (1 - w)*RD.spread()[row, u] + w*RD.spread()[row, u + 1])))
            out = np.minimum(out, best)
        return out.min(), f[out.argmin()]
    cap = min(np.exp(5.8*whole*at[0][0][i])/cv[i], .1/err)
    for _ in range(3): got, shape = read(cap); last, cap = cap, cap**.25*got**.75      # either more than cap attempts are needed, or at least got
    n = min(got, last); return n, n*by/1e3, by, .04*Q/(T*last*RD.LN2*L), abs(got/last - 1), shape
if __name__ == "__main__":
    with Pool(2) as p: H.update({k: p.map(hint, v, 50) for k, v in GRID.items()})
    K, BEST = ((5.19, 1.721), 205.0, 1.4), 2.393      # a little over 2.344, the mean of the largest of 64 normal values, so its two bounds come out under 1% low
    B = [("87", (.7, .45), 222.1, L, 2.21, "alike", 590, 59, .457, (0,)) for L in (2.0, 18.3)]
    B += [("two", pr, P, round(P - 203.6, 1), 2.21, "alike", 490, 48, .457, FLOORS) for pr, P in (K[:2], ((5.14, 1.70), 204.7), ((5.28, 1.748), 205.4), ((5.83, 1.640), 204.6))]
    B += [(g, *K, 2.21, how, peak, tau, pick, FLOORS) for g, how, peak, tau, pick in (("three", "alike", 490, 48, .457), ("two", "alike", 490, 48, BEST), ("two", "alike", 490, 46, .457), ("three", "alike", 490, 46, BEST),
          ("two", "unequal", 490, 48, .457), ("two", "alike", 48*48, 48, .457), ("two", "unequal", 48*48, 48, .457))]
    B += [("87, low", (.7, .45), 222.1, L, 2.21, "alike", 590, 59, .457, u) for u in (FLOORS, (0,)) for L in (2.0, 18.3)]
    B += [("two", *K[:2], 5.0, 2.21, "alike", 490, 48, .457, FLOORS), ("two", *K, 2.21, "alike", 490, 48, .457, (0,))]
    RD.spread()
    with Pool(2) as p: out = p.map(bound, B, 1)
    print("grid, widths, price, bits lost, factor, rests, peak, terms, gain of the pick, floors: attempts; kB on normal noise; bytes an attempt; shape at the least")
    for j, v in zip(B, out): print("  %s, %s, %.1f, %.1f, %.2f, %s, %d, %d, %.2f, %s: %.1f; %.0f; %.0f; %s" % (*j[:9], "yes" if len(j[9]) > 1 else "no", *v[:3], " ".join("%d" % x for x in v[5][:7])))
    print("on the rated widths the verifier takes a share of %.2f at the least shape, so M = (attempts x share)^(1/17) = %.2f" % (out[2][5][7], (out[2][0]*out[2][5][7])**(1/T)))
    check("control: on ML-DSA-87 the code returns %.1f and %.1f attempts (26 and 20 in print, rounded down)" % (out[0][0], out[1][0]), 25.5 <= out[0][0] < 27.5 and 19.5 <= out[1][0] < 21.5)
    check("w (a - 1) is over 2.1e6 in each line", all(v[3] > 2.1e6 for v in out))
    check("control seen to fail: with no floor a few narrow places bring the bound down to %.0f attempts" % out[-1][0], out[-1][0] < 1500)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
