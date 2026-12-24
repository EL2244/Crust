"""Numbers for proofs/lower-bounds/local-nonce-sharing.md.

Run:  python3 local-nonce-sharing.py              prints the figures and checks each one
      python3 local-nonce-sharing.py --controls   changes one constant in each check; each must then fail

The columns 'recursive' and 'hyperplanes' of Table 1 come from recursive-sharing.py and hyperplane-sharing.py, whose outputs part 7 reads.
"""
import re
import sys
from fractions import Fraction as Fr
from itertools import combinations, product
from math import ceil, comb, exp, log2, sqrt
from pathlib import Path

import numpy as np
from mpmath import findroot, log, mp, mpf

mp.dps = 40
CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def alt(real, control):
    return control if CONTROLS else real


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


print("1. The length b of the shift, and Theorem 1")
tau, rho2 = 49, mpf(20) / 3
b2 = tau * (1280 * rho2 / mpf(alt(124000, 100000)) ** 2 + 1536 * rho2 / mpf(24500) ** 2)
b1 = tau * 1280 * rho2 / mpf(124000) ** 2
print(f"   b = {float(b2 ** 0.5):.4f}, first block {float(b1 ** 0.5):.4f}")
check("b = 0.0294 for a stock key at deviations 124,000 and 24,500, and 0.0052 on the first block",
      round(float(b2 ** 0.5), 4) == 0.0294 and round(float(b1 ** 0.5), 4) == 0.0052)
lam = mpf(49) / 1280
check("Cantelli's inequality gives at least 0.765", 1 - 2 * lam / (2 * lam + alt(0.25, 0.2)) > 0.765)


def thm1(T, bb, p):
    L = 1 + log(2 / p)
    return float(log(0.047 / (1 + 16 * L / (T * bb)), 2)), float(log(0.19 / (1 + 48 * L / (T * bb)) ** 0.5, 2))


h2, t2 = thm1(alt(2, 4), b2, mpf(1) / 2)
h1, _ = thm1(2, b1, mpf(1) / 2)
print(f"   T = 2, p = 1/2: Hellinger 2^{h2:.2f}, total variation 2^{t2:.2f}, first block 2^{h1:.2f}")
check("epsilon >= 2^-18.9 and epsilon' >= 2^-10.5 at T = 2, and 2^-23.9 on the first block (printed rounded down)",
      h2 >= -18.9 and t2 >= -10.5 and h1 >= -23.9 and h2 < -18.8)
need = float(log(0.047 * 2 ** alt(64, 60) * 2 * b2 / 16, 2))
check(f"an error of 2^-64 needs ln(1/p) > 2^46 (it is 2^{need:.2f})", need > 46)

print("2. Theorem 2")


def thm2(T, bb):
    f = lambda le: 2 * mp.exp(le) + 8 * (sqrt(T) + 1) / mp.sqrt(bb) * mp.exp(le) * mp.sqrt(1 + log(2 / mp.exp(le))) - 0.765
    return float(findroot(f, -9) / log(2))


e25, e25f = thm2(alt(25, 16), b2), thm2(25, b1)
eps = 2 * e25 - 2 * float(log(1 + 2 ** e25 / 2, 2))
print(f"   T = 25: epsilon' >= 2^{e25:.2f}, first block 2^{e25f:.2f}; epsilon >= 2^{eps:.2f}")
check("epsilon' >= 2^-12.8 at T = 25, 2^-15.4 on the first block, and epsilon >= 2^-25.7",
      round(e25, 1) == -12.8 and round(e25f, 1) == -15.4 and eps >= -25.75)

print("3. What Theorem 3 allows of the factor")
b0 = alt(0.0203, 0.025)
allow = {t: 2 * float(log(2)) / (t * b0) ** 2 for t in (7, 17)}
print("   F <= 2 ln(1/p) / (T b0)^2 at p = 1/2:", {t: round(v, 1) for t, v in allow.items()})
check("at most 69 at T = 7 and 11.7 at T = 17 (68.7 and 11.6)", 68 < allow[7] <= 69 and 11.5 < allow[17] <= 11.7)

print("4. Table 1, the exact columns")


def optimum(T, N, f=None):
    f = f or T - alt(1, 2)

    def g(i):
        o = N - 2 * f + i
        tot = Fr(0)
        if o < 0:
            return tot
        for a in range(i + 1):
            for b in range(f - i + 1):
                for c in range(f - i + 1):
                    d = T - a - b - c
                    if 1 <= d <= o:
                        tot += Fr(comb(i, a) * comb(f - i, b) * comb(f - i, c) * comb(o, d) * d, (T - a - b) * (T - a - c))
        return tot
    n = min(f, N - f)
    gs = [g(f - x) for x in range(n + 1)]
    eig = []
    for j in range(n + 1):
        lam = sum(gs[x] * sum((-1) ** t * comb(j, t) * comb(f - j, x - t) * comb(N - f - j, x - t) for t in range(x + 1))
                  for x in range(n + 1))
        eig.append((comb(N, j) - (comb(N, j - 1) if j else 0), float(lam)))
    return eig


def factor(T, N, eig, public=0):
    hi = eig[public:]
    m = sum(x[0] for x in hi)
    s = sqrt(m * sum(x[0] * x[1] for x in hi)) + sum(x[0] * sqrt(x[1]) for x in eig[:public])
    return s * s / (comb(N, T - 1) * comb(N, T) * T)


def independent(T, N):
    return sum(comb(T, j) * comb(N - T, T - 1 - j) / (T - j) for j in range(T)) / T


table = {(3, 5): (10, 1.36, 2.11), (5, 9): (126, 1.66, 10.0), (7, 10): (210, 1.67, 11.8), (7, 25): (177100, 2.12, 4946),
         (9, 25): (1081575, 2.21, 20422), (17, 25): (2042975, 2.21, 20422), (2, 64): (64, 1.44, 16.5), (3, 64): (2016, 1.71, 235)}
rows = {}
for (T, N), want in table.items():
    e = optimum(T, N)
    tot = sum(x[0] * x[1] for x in e)
    opt = tot * tot and (sum(x[0] * sqrt(x[1]) for x in e)) ** 2 / (comb(N, T - 1) * comb(N, T) * T)
    ind = independent(T, N)
    rows[(T, N)] = (comb(N, T - 1), opt, ind)
    print(f"   {T} of {N}: C(N, T-1) = {comb(N, T - 1):,}, optimum {opt:.3f}, independent pieces {ind:.2f}")
check("the optimum and the independent pieces of Table 1, to the digits printed",
      all(rows[k][0] == v[0] and abs(rows[k][1] - v[1]) <= 0.005 and abs(rows[k][2] - v[2]) <= (0.051 if v[2] < 100 else 0.5)
          for k, v in table.items()))
check("controls of the optimum: 1.16 at 2 of 3 and 2.60 at 34 of 50",
      [round(sum(x[0] * sqrt(x[1]) for x in optimum(T, N)) ** 2 / (comb(N, T - 1) * comb(N, T) * T), 2)
       for T, N in ((2, 3), (34, alt(50, 40)))] == [1.16, 2.60])

print("5. Independent seeds with public noisy sums, at 7 of 25")
e = optimum(7, 25, 6)
reach = lambda d, r, T=7, N=25: comb(T - 1 - r, d - r) * comb(N - d - r, T - 1 - d) if d >= r else 0  # degree d, eigenspace r


def noisy(precision, T=7, N=25, e=e):
    """The factor when each sum of degree d is public under a noise of its own, whose precision is precision[d]."""
    g = [1 + sum(p * reach(d, r, T, N) for d, p in precision.items()) for r in range(T)]
    return sum(m * x / y for (m, x), y in zip(e, g)) * sum(m * y for (m, _), y in zip(e, g)) / (comb(N, T - 1) * comb(N, T) * T)


sets = [set(j) for j in combinations(range(9), 3)]  # 4 of 9 on whole matrices, with one row for each piece
given = np.eye(len(sets))
for d, p in ((0, 0.3), (1, 0.2), (2, alt(0.7, 0.5))):
    w = np.array([[set(x) <= j for j in sets] for x in combinations(range(9), d)], float)
    given += p * w.T @ w
part = np.array([(0 not in j) / len({0, 1, 2, 3} - j) for j in sets])
direct, formula = part @ np.linalg.solve(given, part) * given.diagonal().max(), noisy({0: 0.3, 1: 0.2, 2: 0.7}, 4, 9, optimum(4, 9, 3))
check(f"the factor by eigenspaces is that on whole matrices at 4 of 9 ({formula:.4f})", abs(direct - formula) < 1e-9)


def top_only(d):
    low, high = -20.0, 20.0
    for _ in range(200):
        a, b = (2 * low + high) / 3, (low + 2 * high) / 3
        low, high = (low, b) if noisy({d: exp(a)}) < noisy({d: exp(b)}) else (a, high)
    return noisy({d: exp(low)})


best, every, alone, least_precision, least_gain = [], [], [], 1, 2
for top in range(1, 6):
    unit = sqrt(sum(m * x for m, x in e[top + 1:]) / sum(m for m, _ in e[top + 1:]))
    want, precision = [sqrt(x) / unit for _, x in e[:top + 1]], {}  # the best precisions of the pieces on the eigenspaces up to top
    for r in range(top, alt(-1, top - 1), -1):
        precision[r] = (want[r] - 1 - sum(p * reach(d, r) for d, p in precision.items())) / reach(r, r)
    best.append(factor(7, 25, e, top + alt(1, 0)))
    every.append(noisy(precision))
    alone.append(top_only(top - alt(0, 1)))
    least_precision, least_gain = min(least_precision, *precision.values()), min(least_gain, *want)
digits = lambda v: [round(v[0]), round(v[1], 1), round(v[2], 1), round(v[3], 2), round(v[4], 2)]
sums, ranks = ([sum(x[:top + 1]) for top in range(1, 6)] for x in ([comb(25, d) for d in range(6)], [m for m, _ in e]))
print("   all degrees up to 1 to 5: vectors", sums, "factor", [round(v, 2) for v in every], f"least precision {least_precision:.4f}")
print("   the top degree only: vectors", ranks, "factor under independent noise", [round(v, 2) for v in alone],
      "and under correlated noise", [round(v, 2) for v in best])
check("26, 326, 2,626, 15,276, 68,406 sums, each under a noise of its own, give 62, 8.6, 3.2, 2.28, 2.12",
      sums == [26, 326, 2626, 15276, 68406] and least_precision > 0 and digits(every) == [62, 8.6, 3.2, 2.28, 2.12])
check("the 25, 300, 2,300, 12,650, 53,130 sums of the top degree give 62, 9.8, 8.4, 32, 270 under independent noise",
      ranks == [comb(25, d) for d in range(1, 6)] == [25, 300, 2300, 12650, 53130] and
      [round(alone[0]), round(alone[1], 1), round(alone[2], 1), round(alone[3]), round(alone[4])] == [62, 9.8, 8.4, 32, 270])
check("under correlated noise, whose variance is free on each eigenspace, they give the first list",
      least_gain > 1 and digits(best) == [62, 8.6, 3.2, 2.28, 2.12])

print("6. Obstacles of section 6")
check("an opened w gives 1,536 equations per attempt, and ten attempts reach the key of dimension 15,360",
      -(-15360 // alt(1536, 1280)) == 10)
check("a hidden w gives 1,280 equations per pass on K and s1, and 13 passes reach dimension 16,640",
      -(-(15360 + 1280) // alt(1280, 1536)) == 13)

print("7. How short the induced parts are at the standard's width (Theorem 3 (iii), first block)")
allowed = 2 * log(mpf("5.1"))  # 2 ln(1/p), at the 5.1 expected attempts of FIPS 204, Table 1
longer = lambda T: float((allowed / T / (tau * 1280 * rho2 / (mpf(2) ** alt(40, 38) / 12 / T))) ** 0.5)  # root mean square over T equal pieces, whose variances add to that of the box
print(f"   times the length of the key: {longer(1):.0f} if one piece carries the whole width, {longer(5):.0f} and {longer(17):.0f} for 5 and 17 equal pieces")
check("the parts may be some 850 times longer than the key", 840 < longer(1) <= 850)


def reached(name):
    """The least value of each row in the output of another script, as it prints them."""
    out = {}
    for T, N, F in re.findall(r"^(\d+) of (\d+)\b.*?\| ([\d.,]+) \| True", Path(__file__).with_name(name).read_text(), re.M):
        out[int(T), int(N)] = min(float(F.replace(",", "")), out.get((int(T), int(N)), float("inf")))
    return out


halves, planes = reached("recursive-sharing.out"), reached("hyperplane-sharing.out")
least = lambda T, N, F, e=1: 1 + ceil(float(log(comb(N, T - 1)) / (e * log(1 + 2 * sqrt(T * F)))))
check("the count of Proposition 5 gives M >= 4 at 2 of 64 and M >= 5 at 3 of 64 over R, 3 and 3 over C, and 7 at 17 of 25",
      [int(least(2, alt(64, 1000), planes[2, 64])), int(least(3, 64, planes[3, 64])), int(least(2, 64, planes[2, 64], 2)),
       int(least(3, 64, planes[3, 64], 2)), int(least(17, 25, 2.21))] == [4, 5, 3, 3, 7])
check("and no more than M >= T at the least factor of a small sharing in each other row",
      all(least(T, N, min(F, planes.get((T, N), F))) <= alt(T, 2) for (T, N), F in halves.items() if N < 64) and any(N < 64 for _, N in halves))

print("8. Pieces under a test on z alone (Corollary 3.1), on one coefficient")
G1, BETA = 2 ** 19, 196
BND = G1 - BETA  # the test passes |z| < BND


def means(lo, mass, piece, bound=BND, beta=BETA):
    """For a nonce with integer masses on lo, lo + 1, ..: the mass of a pass, the mean of z and minus the mean of each
    piece on a pass, at each shift. piece[i] holds the sum of piece i's values times mass at each value of the nonce."""
    cum = lambda v: np.concatenate(([0], np.cumsum(v, dtype=np.int64)))
    y = np.arange(lo, lo + len(mass), dtype=np.int64)
    c0, c1, cp = cum(mass), cum(mass * y), [cum(v) for v in piece]
    out = {}
    for d in range(-beta, beta + 1):
        a, b = max(-bound + 1 - d - lo, 0), min(bound - d - lo, len(mass))
        p = int(c0[b] - c0[a])
        out[d] = (p, [Fr(int(c1[b] - c1[a]), p) + d] + [Fr(-int(v[b] - v[a]), p) for v in cp])
    return out


def slopes(m):
    """The slope at 0 of each mean, the largest departure from it, and the largest step of the logarithm of the mass."""
    ds = sorted(m)[:-1]
    k = [m[1][1][i] - m[0][1][i] for i in range(len(m[0][1]))]
    xi = [max(abs(m[d + 1][1][i] - m[d][1][i] - k[i]) for d in ds) for i in range(len(k))]
    return [float(x) for x in k], [float(x) for x in xi], max(abs(log(mpf(m[d + 1][0]) / m[d][0])) for d in ds)


n = G1  # two equal boxes of n values each, from -n/2 + 1 to n/2; the two pieces are alike, so each has half of the mean
y2 = np.arange(-n + 2, n + 1, dtype=np.int64)
tri = n - np.abs(y2 - 1)
two = means(-n + 2, 2 * tri, [tri * y2, tri * y2])
k, xi, lam2 = slopes(two)
print(f"   two boxes: slopes {k[0]:.5f}, {k[1]:.5f}, {k[2]:.5f}; departures at most {max(xi):.1e}")
check("two equal boxes: the onlooker's slope is 0.999, the slopes sum to 1, and the means are linear within 10^-5",
      round(k[0], 3) == alt(0.999, 0.99) and abs(sum(k) - 1) < 1e-12 and max(xi) < 1e-5)

w = 40  # a wide box, and a narrow one of half-width w; the flat top covers the test at every shift
wide, narrow = np.ones(2 * (G1 + alt(w, -150)) + 1, dtype=np.int64), np.ones(2 * w + 1, dtype=np.int64)
h = len(wide) // 2
vals = np.arange(-h, h + 1, dtype=np.int64)
mass = np.convolve(wide, narrow)
first = np.convolve(wide * vals, narrow)
lo = -h - w
k, xi, _ = slopes(means(lo, mass, [first, mass * np.arange(lo, lo + len(mass), dtype=np.int64) - first]))
print(f"   a wide box and a narrow one: slopes {k}, departures {xi}")
check("a wide box with a narrow one: the wide piece has slope 1 exactly", k == [0, 1, 0] and max(xi) == 0)

y = np.arange(-G1, G1, dtype=np.int64)  # a uniform nonce in binary digits: makers hold the top ten, doubled to stay integral
digit = [2 ** j * (2 * (((y + G1) >> j) & 1) - 1) for j in range(19, 9, -1)]
k, xi, _ = slopes(means(-G1, np.ones(2 * G1, dtype=np.int64), digit, beta=BETA - 1))
ratio = [2 ** (j - 1) / (k[20 - j] / 2) / G1 for j in range(19, 9, -1)]
print("   binary digits: slopes", [round(x / 2, 4) for x in k[1:]], "deviation over slope, in gamma_1:", round(max(ratio), 3))
check("binary digits: digit j has slope 2^-j, and its deviation over its slope is gamma_1",
      abs(k[0]) < 1e-9 and all(abs(k[j] / 2 * 2 ** j - 1) < 1e-3 for j in range(1, 11)) and
      all(abs(r - alt(1, 2)) < 1e-3 for r in ratio) and max(xi) < 1e-9)

lam = 1 / (2 * (BND - BETA - 2 - 50))  # a symmetric unimodal coefficient with centre at most 50 from 0
top = 2 ** -19.99
ups = top * 1280 * alt(4, 12)
tilt = ups * exp(2 * ups) * exp(2 * top * 1280 * BETA) * 28
print(f"   lambda {lam:.3e}, upsilon {ups:.5f}, tilt {tilt:.4f}; lambda for two boxes {float(lam2):.1e}")
check("lambda is below 2^-19.99, where upsilon is below 0.005, the spread of weights below 1.62 and the tilt below 0.23",
      lam < top and ups < 0.005 and exp(2 * top * 1280 * BETA) < 1.62 and tilt < 0.23 and lam2 < lam)

x50 = float(findroot(lambda x: 256 * mp.erfc(x / mp.sqrt(2)) - 0.5, 3))
passes = lambda dev, margin: log2(x50 ** 2 * dev ** 2 / (tau * margin ** 2))
box = G1 / sqrt(alt(3, 12))
own = sqrt(w * (w + 1) / 3 + 48 * 20 / 3)  # the narrow box, and the other 48 terms of the shift
rows8 = [passes(2 * G1, 0.27), passes(G1 / sqrt(6) / 0.999, 0.5), passes(box, 0.5), passes(G1, 0.5), passes(own, 0.5),
         log2(4 * G1 ** 2 / 6 / tau)]
print("   passes (log2):", [round(v, 1) for v in rows8])
check("2^41.4 passes at most; 2^35.1, 2^36.1 and 2^37.6 in the table; under 2^10 for z less the wide piece; 2^31.8 at an error"
      " of one half", [round(v, 1) for v in rows8] == [41.4, 35.1, 36.1, 37.6, 9.4, 31.8])
more = [passes((1 + sqrt(25)) * box, 0.27), passes(sqrt(alt(24, 12) * w * (w + 1) / 3 + 48 * 20 / 3), 0.5)]
check(f"2^{more[0]:.1f} passes for 25 Gaussian pieces of a nonce as wide as the box, and 2^{more[1]:.1f} for z less the wide piece"
      " beside 24 narrow boxes; printed 2^43 and 2^13.4", round(more[0]) == 43 and round(more[1], 1) == 13.4)

# A box with a margin of 10 only: the means bend, and the other 48 terms of the shift smooth them.
bent = means(-(BND + 9), np.ones(2 * (BND + 9) + 1, dtype=np.int64), [np.arange(-(BND + 9), BND + 10, dtype=np.int64)])
rest = np.array([1.0])
for _ in range(alt(48, 1)):
    rest = np.convolve(rest, np.ones(9) / 9)
off = len(rest) // 2
psi = [sum(p * float(bent[r - off + v][1][1] - bent[r - off - v][1][1]) / 2 for r, p in enumerate(rest)) for v in range(5)]
gaps = [psi[v + 1] - psi[v] for v in range(4)]
print("   a margin of 10: departure", round(slopes(bent)[1][1], 3), "steps of the smoothed mean", [round(float(g), 3) for g in gaps])
check("a margin of 10: the steps of the smoothed mean lie between 0.70 and 0.73", all(0.70 < g < 0.73 for g in gaps))

# The whole ring at a toy size, by enumeration of all challenges: degree 16, weight 4, a box with no margin.
N16, W4, B16 = 16, 4, 2000
s16 = [2, -1, 0, 1, -2, 2, 1, 0, -1, 2, 0, -2, 1, 1, 2, -1]
toy = means(-B16 + 1, np.ones(2 * B16 - 1, dtype=np.int64), [np.arange(-B16 + 1, B16, dtype=np.int64)], B16, 2 * W4)
kt, xt, lt = slopes(toy)
rot = np.array([[(1 if k_ >= e else -1) * s16[(k_ - e) % N16] for k_ in range(N16)] for e in range(N16)])
total, acc = 0.0, np.zeros(N16)
for sup in combinations(range(N16), W4):
    for sg in product((1, -1), repeat=W4):
        d = sum(a * rot[e] for a, e in zip(sg, sup))
        wt = float(np.prod([toy[int(t)][0] / (2 * B16 - 1) for t in d]))
        g = np.array([float(toy[int(t)][1][0]) for t in d])
        total += wt
        for a, e in zip(sg, sup):
            acc += wt * a * np.array([(1 if m + e < N16 else -1) * g[(m + e) % N16] for m in range(N16)])
err = np.abs(acc / total / W4 - kt[0] * np.array(s16)).max()
ut = float(lt) * sum(map(abs, s16))
bound = alt(ut * exp(2 * ut) * exp(2 * float(lt) * N16 * 2 * W4) * 2 * sqrt(W4) * kt[0], 1e-6)
print(f"   toy ring: slope {kt[0]}, departure {xt[0]}, error {err:.5f}, bound {bound:.3f}")
check("toy ring: the mean on passes is the slope times the key, within the bound on the tilt", xt[0] == 0 and err <= bound < 0.02)

print("\nRing weights with slack, for short-shares.md: the witness of three slots, rounded into the ring, at 2 of 3")
zs = np.exp(1j * np.pi * (2 * np.arange(256) + 1) / 256)
cls, van = np.array([min(j, 255 - j) % 3 for j in range(256)]), np.vander(zs, 256, increasing=True)
# Coefficients that lie on a tie are rounded down, so that the result does not follow the noise of the solver.
ring = lambda vals: van @ (np.floor(np.real(np.linalg.solve(van, vals)) * alt(64, 8) + 0.5 - 1e-7) / alt(64, 8))
al = [ring(np.where((cls == i) | ((cls + 1) % 3 == i), 1, -1).astype(complex)) for i in range(3)]
be = [ring(np.where(cls == i, 0, 3).astype(complex)) for i in range(3)]  # share i is al r + be s
worst = max((abs(al[j] / (al[j] * be[h] - al[h] * be[j])) ** 2 * (abs(al[h]) ** 2 + abs(be[h]) ** 2)).sum()
            / (abs(al[j]) ** 2 / (abs(al[j]) ** 2 + abs(be[j]) ** 2)).sum() for j in range(3) for h in range(3) if h != j)
print(f"   worst pair {worst:.3f}")
check("coefficients in Z/64 give 1.27, under 4/3", round(worst, 2) == 1.27)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
