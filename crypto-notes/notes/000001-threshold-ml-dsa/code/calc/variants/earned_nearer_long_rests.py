"""The long rests of section 3 in proofs/lower-bounds/reject-earned.md: how long a rest is that a proof must cover at 17 of 25, and the bound with all shifts read at this length.

Run: python3 earned_nearer_long_rests.py   (about three minutes on four cores)
The key is the sharing that attains the least factor (Theorem B1 of proofs/rime-variants.md), with normal coefficients at the widths (0.7, 0.45). The length of a rest is its
squared shift in the mean over challenges and places, over the mean of this over keys: a sum of 3,840 weighted squares, at the shape where the bound is least. A proof may set
aside keys of chance 2^-124, as the rows of proofs/rime-earned.md do, and covers the others with one M. If j rests beside one coalition have the length x, it pays on j Q_a attempts.
A check of all sets that passes a share s of the keys ends lengths at its level, and costs log2(1 / s) of the bits that may be lost.
Exact: the angles between rests. Estimated: tails by a saddle point, and the longest of a party's 735,471 rests by a normal field with the correlations of their lengths, with the
25 parties taken as independent. The reading itself lies outside (W4). Prices and the bound are those of earned_nearer_road_end.py.
"""
import sys
from fractions import Fraction
from math import comb, erfc, exp, factorial, log, log2, pi, sqrt
from multiprocessing import Pool

import numpy as np
from numba import njit
from scipy.optimize import brentq
from scipy.special import log_ndtr, logsumexp, ndtr, ndtri

import _earned_road_end as RD

T, N, G, ASIDE, FIELDS, checks = 17, 25, 9, 124, 4000, []
PAIR, PRICE = RD.KEY
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
# ---- angles between rests, by the eigenspaces of the Johnson graph on the sets X of holders of a piece ----
eber = lambda n, k, j, m: sum((-1)**h*comb(m, h)*comb(k - m, j - h)*comb(n - k - m, j - h) for h in range(min(j, m) + 1))
def parts(S, i, S2, i2, n=N, g=G):
    """<P_m a, P_m a'> for the vectors a(X) = 1[i in X] / |S and X| of two rests."""
    c = np.zeros((g + 1,)*5, np.int64); c[0, 0, 0, 0, 0] = 1      # |X|, |X'|, |X and X'|, |S and X|, |S' and X'|
    for p in range(n):
        new = np.zeros_like(c)
        for a, b in ((0, 0), (1, 0), (0, 1), (1, 1)):
            if (p == i and not a) or (p == i2 and not b): continue
            d = (a, b, a*b, a*(p in S), b*(p in S2)); new[tuple(slice(x, None) for x in d)] += c[tuple(slice(0, g + 1 - x) for x in d)]
        c = new
    top = min(g, n - g); w = [sum(Fraction(int(c[g, g, g - j, k, l]), k*l) for k in range(1, g + 1) for l in range(1, g + 1)) for j in range(top + 1)]
    return [(comb(n, m) - (comb(n, m - 1) if m else 0))*sum(w[j]*Fraction(eber(n, g, j, m), comb(g, j)*comb(n - g, j)) for j in range(top + 1))/comb(n, g) for m in range(top + 1)]
def sharing(t=T, n=N):
    """The least factor, and the cosine of two rests."""
    g, S = n - t + 1, set(range(t)); own = parts(S, 0, S, 0, n, g); root = [sqrt(x*(comb(n, m) - (comb(n, m - 1) if m else 0))) for m, x in enumerate(own)]
    return sum(root)**2/comb(n, g), lambda *z: sum(float(x/y)*r for x, y, r in zip(parts(*z, n, g), own, root))/sum(root)
# ---- tails of lengths ----
def weights(shape):
    """The share of one coefficient in the mean squared shift, and the count of such coefficients: first part, centred row, scored rows."""
    s1, sa, sb, _, m, _, sr = shape; w = np.array([(PAIR[0]/s1)**2, (PAIR[1]/sr)**2, PAIR[1]**2*((256 - m)/sa**2 + m/sb**2)/256]); df = np.array([1792, 256, 1792]); return w/(w @ df), df
def tail(x, j, c, w, df):
    """ln of the chance that j rests with cosines c all have a length over x > 1: tilt the sum of lengths to j x, and read the tilted lengths as normal."""
    k = np.array([1 + (j - 1)*c, 1 - c]); at = lambda th: k/(1 - 2*th*w[:, None]*k)      # eigenvalues of the covariance, along the ones and across
    th = brentq(lambda th: (df*w) @ (at(th) @ [1/j, 1 - 1/j]) - x, 0, .4999/(w.max()*k[0])); e = at(th); v, r = [2*(df*w*w) @ y**2 for y in (e @ [1/j, 1 - 1/j], (e[:, 0] - e[:, 1])/j)]
    r = min(r, v*(1 - 1e-9))*(j > 1); z = np.linspace(-9, 9, 3601); mu, s = sqrt(r)*z, sqrt(v - r)
    inner = logsumexp(j*(-th*mu + (th*s)**2/2 + log_ndtr(mu/s - th*s)) - z*z/2) + log((z[1] - z[0])/sqrt(2*pi))
    return -df @ (np.log1p(-2*th*w[:, None]*k) @ [.5, (j - 1)/2]) - th*j*x + inner
level = lambda ln_p, j, c, w, df: brentq(lambda x: tail(x, j, c, w, df) - ln_p, 1.001, 2.5)
# ---- the longest rest of one party: a normal field on the sets of 8 idle parties among 24 ----
@njit
def faces(n, k):
    """For each size j, the places of the subsets with one member less."""
    rank, size = np.zeros(1 << n, np.int32), np.zeros(k + 2, np.int64); count = np.zeros(k + 1, np.int64)
    for j in range(1, k + 1):
        m, c = (1 << j) - 1, 0
        while m < 1 << n: rank[m] = c; c += 1; low = m & -m; up = m + low; m = (((up ^ m) >> 2)//low) | up
        count[j] = c; size[j + 1] = size[j] + c*j
    out = np.empty(size[k + 1], np.int32); count[0] = 1
    for j in range(1, k + 1):
        m, c = (1 << j) - 1, size[j]
        while m < 1 << n:
            r = m
            while r: low = r & -r; out[c] = rank[m ^ low]; c += 1; r ^= low
            low = m & -m; up = m + low; m = (((up ^ m) >> 2)//low) | up
    return out, size, count
@njit
def field(seed, beta, out, size, count):
    """sum_j beta_j A_j on white noise, for A_j(I, I') = C(|I and I'|, j), by sums down to subsets and up again."""
    np.random.seed(seed); k = len(beta) - 1; u = [np.random.standard_normal(count[k])]
    for j in range(k, 0, -1):
        v = np.zeros(count[j - 1])
        for a in range(count[j]):
            for b in range(j): v[out[size[j] + a*j + b]] += u[-1][a]
        u.append(v)
    acc = beta[0]*u[k]
    for j in range(1, k + 1):
        v = beta[j]*u[k - j]
        for a in range(count[j]):
            for b in range(j): v[a] += acc[out[size[j] + a*j + b]]
        acc = v
    return acc
def root_of(kernel, n, k):
    """beta for the square root of the kernel that has the value kernel[d] on two sets that differ in d members."""
    lam = [sqrt(max(sum(kernel[d]*eber(n, k, d, m) for d in range(k + 1)), 0)) for m in range(k + 1)]
    return np.linalg.solve([[comb(k - m, j - m)*comb(n - m - j, k - j) if j >= m else 0 for j in range(k + 1)] for m in range(k + 1)], np.array(lam))/[factorial(k - j)**2 for j in range(k + 1)]
def tops(job): return [field(s, job[1], *FACES).max() for s in job[0]]
lost = lambda job: (2.0 if job[0] == "two" else PRICE - 203.8) + (log2(job[2][2]) if job[2] and job[2][0] == "check" else 0)
def bound(job):
    """The length that a rule gives at the shape of the bound, and the bound at this length. Two turns settle the shape."""
    lv, j, rule = job; shape = START
    for _ in range(2):
        w, df = weights(shape); x = 1.0 if rule is None else level(log_ndtr(-rule[1]), 1, 0, w, df) if rule[0] == "check" else level(-rule[1]*RD.LN2, j, COS, w, df)
        r = RD.over_shapes(PAIR, PRICE, lost(job), j*2.0**44, T*sqrt(T*2.21*x), sqrt(T*2.21*x), 10)
        if r[3] == shape: break
        shape = r[3]
    return x, r[0], r[1], tail(max(x, 1.001), j, COS, w, df)/RD.LN2, shape
START = (121000, 44000, 20000, 20000, 41, 0, 65000)
if __name__ == "__main__":
    F, cos = sharing(); S = set(range(T)); moved = lambda d, less=0: set(range(less, T - d + less)) | set(range(T, T + d))      # d idle parties come in, for party 0 (if less) and the last ones
    same = [cos(S, 0, moved(d), 0) for d in range(9)]; COS = cos(S, 0, S - {0} | {T}, T); share = [comb(8, d)*comb(16, d)/comb(24, 8) for d in range(9)]
    other = [(16*comb(15, d)*comb(8, d), cos(S, 0, moved(d), 1)) for d in range(9)] + [(16*comb(15, d - 1)*comb(8, d), cos(S, 0, moved(d, 1), 1)) for d in range(1, 9)]
    other += [(8*comb(16, d)*comb(7, d - 1), cos(S, 0, moved(d), T)) for d in range(1, 9)] + [(8*comb(16, d - 1)*comb(7, d - 1), cos(S, 0, moved(d, 1), T)) for d in range(1, 9)]
    assert sum(a for a, b in other) == 24*comb(24, 8)
    print("1. the least factor %.4f; cosines of two rests of a party whose sets differ in 1 to 8 members: %s; beside one coalition: %.3f" % (F, " ".join("%.2f" % x for x in same[1:]), COS))
    print("   correlation of two lengths (the squared cosine) in the mean: one party %.4f, two parties %.4f" % (sum(a*b*b for a, b in zip(share, same)), sum(a*b*b for a, b in other)/(24*comb(24, 8))))
    from itertools import combinations
    X = list(combinations(range(7), 4)); vec = lambda s, i: np.array([(i in x)/max(len(s & set(x)), 1) for x in X]); W = np.array([vec(set(s), i) for s in combinations(range(7), 4) for i in s])
    e, U = np.linalg.eigh(W.T @ W); inv = (U/np.sqrt(e)) @ U.T; f7, c7 = sharing(4, 7); a = vec({0, 1, 2, 3}, 0); pairs = [({0, 1, 4, 5}, 0), ({1, 2, 3, 4}, 4), ({0, 1, 4, 5}, 1)]
    gap = lambda M: max(abs(a @ M @ vec(*z)/(a @ M @ a) - c7({0, 1, 2, 3}, 0, *z)) for z in pairs)
    check("at 4 of 7 (factor %.3f) whole matrices give the same cosines, within %.0e" % (f7, gap(inv)), gap(inv) < 1e-9); check("control seen to fail: independent pieces give others, by %.2f" % gap(np.eye(len(X))), gap(np.eye(len(X))) > .05)
    w, df = weights(START); rng = np.random.default_rng(1); e = rng.chisquare(df, (10**6, 3)); L = np.array([(1 - COS)*rng.noncentral_chisquare(df, COS*e/(1 - COS)) @ w for _ in range(G)])
    print("2. lengths: deviation %.4f; the saddle point against 10^6 draws" % sqrt(2*df @ w**2))
    for j, x in ((1, 1.09), (3, 1.05), (9, 1.02)):
        hits = int((L[:j].min(0) > x).sum()); p = exp(tail(x, j, COS, w, df)); check("%d over %.3f: %d hits (error %.0f), estimate %.0f" % (j, x, hits, sqrt(hits), p*1e6), abs(p*1e6/hits - 1) < .15)
    p, hits = exp(tail(1.02, 9, 0, w, df)), int((L.min(0) > 1.02).sum()); check("control seen to fail: nine independent rests would give %.2g hits" % (p*1e6), p*1e6 < hits/100)
    FACES, kern = faces(9, 3), [1, .5, .3, .25]; Z = np.array([field(s, root_of(kern, 9, 3), *FACES) for s in range(20000)]); sets = sorted(sum(1 << x for x in c) for c in combinations(range(9), 3))
    want = np.array([[kern[3 - bin(u & v).count("1")] for v in sets] for u in sets]); off = abs(np.cov(Z.T) - want).max(); check("the field on 84 sets meets its covariances within %.3f" % off, off < .05)
    check("control seen to fail: they are not those of independent values", abs(np.cov(Z.T) - np.eye(84)).max() > .4)
    FACES, beta = faces(24, 8), root_of([x*x for x in same], 24, 8); RD.spread(); RD.front()
    with Pool(4) as pool:
        top = np.sort(np.concatenate(pool.map(tops, [(range(a, FIELDS, 40), beta) for a in range(40)], 1))); at = lambda s: float(np.quantile(top, s)); err = lambda s: (at(s + sqrt(s*(1 - s)/FIELDS)) - at(s - sqrt(s*(1 - s)/FIELDS)))/2
        print("3. the longest rest in deviations, on %d fields of %d sets | as a length" % (FIELDS, comb(24, 8)))
        shares = (2**-10, .25, .5, .85)
        for name, s in [("one party, the median", .5)] + [("all parties, passed by a share %.3g of the keys" % x, x**(1/N)) for x in shares]: print("   %s: %.3f (error %.3f) | %.3f" % (name, at(s), err(s), level(log_ndtr(-at(s)), 1, 0, w, df)))
        free = -ndtri(log(2)/(N*comb(24, 8))); print("   half of the keys, if all %d rests were independent: %.3f | %.3f" % (N*comb(24, 8), free, level(log_ndtr(-free), 1, 0, w, df)))
        print("   the length that j = 1 to 9 rests beside one coalition all pass with chance 2^-%d: %s" % (ASIDE, " ".join("%.3f" % level(-ASIDE*RD.LN2, j, COS, w, df) for j in range(1, G + 1))))
        jobs = [(lv, G, None) for lv in ("level", "two")] + [(lv, G, ("check", at(x**(1/N)), x)) for lv, xs in (("level", shares), ("two", shares[2:])) for x in xs]
        jobs += [("level", j, ("none", ASIDE)) for j in (1, 2, 3, 5, 9)] + [("two", j, ("none", ASIDE)) for j in (1, 9)] + [("level", 1, ("none", b)) for b in (64, 100, 204)]
        out = pool.map(bound, jobs, 1)
    print("4. the bound at 2.21: loss, rests j, rule | length; attempts; kB on normal noise; log2 of the chance that j rests pass this length; shape")
    for j, r in zip(jobs, out): print("   %s, %d, %s | %.3f; %.2f; %.2f; %.0f; %s" % (*j[:2], "mean length" if j[2] is None else "a check that passes %.3g" % j[2][2] if j[2][0] == "check" else "no check, 2^-%d set aside" % j[2][1], *r[:4], " ".join(map(str, r[4]))))
    check("at each level of a check nine rests beside one coalition pass it with a chance over 2^-%d" % ASIDE, all(r[3] > -ASIDE for j, r in zip(jobs, out) if j[2] and j[2][0] == "check"))
    side = [(j[1]*2.0**44/RD.LN2/lost(j), 1.2*r[1]) for j, r in zip(jobs, out)]
    check("the side terms of the bound stay as small as in earned_nearer_road_end.py", all(.04*q/(17*n) > 2.1e6 and 17*n/sqrt(q) < 8e-4 for q, n in side))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
