"""Numbers for proofs/lower-bounds/plain-nonce.md.

Run:  python3 plain-nonce.py              prints the tables and checks them against known figures
      python3 plain-nonce.py --controls   changes one constant or one hypothesis in each check; each must then fail

Needs numpy and scipy. Parts 7 and 8 and one line of part 6 are Monte Carlo estimates with fixed seeds. About seven minutes.

Part 8 serves section 8 of the text. The error of a face with unit normal n and margin t is the mean of (<n, c s> - t)_+ over
keys, for each unit of surface, and all faces get the error of an axis face. Margins are in deviations of one coefficient of
c s, along the unit normal. Exact counts take coefficients in different polynomials, which read disjoint parts of the key.
Faces at random places take a saddle point for each challenge, which is checked against these counts. On the second block the
normal of a long face of the sorted tile has a part along the all-ones vector, and rare challenges that are large at the root
next to 1 lead its error, so these faces draw challenges that lean to this root, with exact weights. Erosion is counted at
first order in the margin, as in part 7.
"""
import itertools
import sys
from fractions import Fraction as Fr
from math import ceil, comb, e, erf, exp, floor, gamma, lgamma, log, log2, pi, sqrt

import numpy as np
from scipy.linalg import toeplitz
from scipy.optimize import brentq, linprog, minimize, minimize_scalar
from scipy.sparse import lil_matrix
from scipy.special import log_ndtr, logsumexp, ndtr
from scipy.stats import poisson

CONTROLS = "--controls" in sys.argv
Q, G1, G2, BETA, N1, N2, TAU, RHO2, LN2 = 8380417, 2**19, 261888, 196, 1280, 1536, 49, 20 / 3, log(2)
failed = []


def check(name, test):
    ok = bool(test(CONTROLS))
    good = ok != CONTROLS
    print(("  control fails as it must: " if CONTROLS and good else "  check passes: " if good else "  WRONG: ") + name)
    if not good:
        failed.append(name)


def show(*a):
    if not CONTROLS:
        print(*a, flush=True)


# 1. Nonces for a signature
low = lambda b: (16 * (2 * (G2 - b) - 1) / Q) ** N2
first = lambda b: ((2 * (G1 - BETA) - 1) / (2 * (G1 - BETA + b))) ** N1
show("1. windows: mass %.5f, %.3f nonces, %.3f times the stock rate" % (low(BETA), 1 / low(BETA), 1 / first(BETA)))
for w in (4, 8):
    show("   widened by %d: mass %.4f, %.2f nonces, %.2f times" % (w, low(BETA - w), 1 / low(BETA - w), low(BETA - w) / low(BETA) / first(BETA)))
check("the stock rate is 1/5.1 (FIPS 204, Table 1)", lambda c: abs(first(BETA) * low(BETA - (50 if c else 0)) - 1 / 5.1) < 0.002)

# 2. Gaussian and ball nonces. Lengths are in units of gamma1, and a radius r stands for r sqrt(n). One radius serves all deviations and
# all balls, so no grid is scanned. Sums over integers pass their integrals by at most one term, unit cubes move a radius by CELL, and
# round an integer offset the weights of a discrete Gaussian sum to s sqrt(2 pi) or more.
B0, CELL = BETA / G1, 1 / (2 * G1)


def in_ball(r, n=N1, more=0.0):
    """ln of Chernoff's bound on the share of the box within radius r of any offset; more: what a sum adds to the mean over one coefficient."""
    f = lambda u: n * (exp(u) * r * r + log(sqrt(pi / exp(u)) * erf(sqrt(exp(u))) / 2 + more))
    return min(n * log(1 + more), minimize_scalar(f, bounds=(-8, 8), method="bounded", options={"xatol": 1e-10}).fun)


def gauss_out(r, n=N1, cell=CELL):
    """ln of a bound on the chance that a Gaussian of any deviation s lies in the box and beyond radius r. Chernoff's parameter 1/2s^2 - a
    gives the form of in_ball at a, times the volume of the box and the density at radius r, which is largest at s = r. The parameter is
    0 at s^2 = 1/2a, and wider Gaussians lie in the box less often."""
    return in_ball(r, n, cell) + n * log(2 / (r * sqrt(2 * pi * e)))


def ball_in(r, n=N1, cell=CELL):
    """ln of a bound on the share in the box of each ball of radius r or more."""
    return in_ball(r + cell, n) + n * log(2) - (n / 2 * log(pi * n) + n * log(r - cell) - lgamma(n / 2 + 1))


def entries(kb, ex=1, off=0.0):
    """log2 of the three bounds at the best radius r of the test set, or at a radius off from it."""
    stock = lambda r: ex * (kb * LN2 + in_ball(r + B0, more=CELL))
    forms = (lambda r: np.logaddexp(stock(r), gauss_out(r - B0)), lambda r: max(stock(r), ball_in(r - B0)), lambda r: np.logaddexp(stock(r), ball_in(r - B0)))
    best = [minimize_scalar(f, bounds=(0.40, 0.56), method="bounded", options={"xatol": 1e-10}).x + off for f in forms]
    return [f(r) / LN2 for f, r in zip(forms, best)], best


TABLE = {0: (-110, -107, -106), 32: (-98, -95, -94), 64: (-86, -84, -83), 128: (-68, -64, -64), 192: (-53, -49, -48)}
for kb in TABLE:
    v, r = entries(kb)
    show("2. budget 2^%d: Gaussian %.2f, ball %.2f, radially decreasing %.2f, at radii %s" % (kb, *v, ", ".join("%.0f" % (x * G1) for x in r)))
show("   with a square root, budget 2^64: Gaussian %.1f" % entries(64, 0.5)[0][0])
check("each entry lies under the table, by less than a bit but for the -86 of the Lean statement",
      lambda c: all(y - 1 - (y == -86) < x < y for kb in TABLE for x, y in zip(entries(kb, off=0.0004 if c else 0)[0], TABLE[kb])))
direct = lambda r, a, s: -N1 * r * r * (1 / (2 * s * s) - a) + N1 * log(np.exp(-a * (np.arange(1 - G1, G1) / G1) ** 2).sum() / (s * G1 * sqrt(2 * pi)))
summed = lambda r: minimize_scalar(lambda a: max(direct(r, a, s) for s in r * np.array([0.99, 1, 1.01])), bounds=(0.5, 2.2), method="bounded").fun
check("Chernoff's sum over the integers meets the Gaussian term within 0.01 bit",
      lambda c: 0 <= (gauss_out(244871 / G1 - B0) - summed(244871 / G1 - (-B0 if c else B0))) / LN2 < 0.01)
lean = [in_ball(245000 / G1 + B0, more=CELL), gauss_out(245000 / G1 - B0), in_ball(245815 / G1 + B0, more=CELL), ball_in(245815 / G1 - B0)]
show("   at the radii 245,000 and 245,815 of the Lean statement: stock %.2f, Gaussian %.2f; stock %.2f, balls %.2f" % tuple(x / LN2 for x in lean))
check("these lie under its -151, -87, -148 and -84", lambda c: all(x / LN2 + c < y for x, y in zip(lean, (-151, -87, -148, -84))))


def squares(weight, lo, hi, n):
    """Entry k: the total weight of the integer vectors with n coefficients in lo..hi and squared length k."""
    one = np.zeros(max(lo * lo, hi * hi) + 1)
    np.add.at(one, np.arange(lo, hi + 1) ** 2, weight(np.arange(lo, hi + 1)))
    out = np.array([1.0])
    for _ in range(n):
        out = np.convolve(out, one)
    return out


def small(n=8, g=12, r=0.45, wide=40):
    """Exact counts for n coefficients in a box of 2g - 1 integers, at offsets 0, 2 and 5, over the three bounds at radius r: the largest ratios."""
    k, cell, flat = ceil(n * (r * g) ** 2), 1 / (2 * g), lambda x: 1.0 + 0 * x
    every = np.cumsum(squares(flat, -wide, wide, n))[: wide * wide + 1]
    worst = [0, 0, 0]
    for o in (0, 2, 5):
        worst[0] = max(worst[0], squares(flat, 1 - g - o, g - o, n)[: floor(n * (r * g) ** 2) + 1].sum() / (2 * g) ** n)
        for s in g * np.geomspace(0.05, 5, 40):
            total = np.exp(-np.arange(-2000, 2001) ** 2 / (2 * s * s)).sum()
            worst[1] = max(worst[1], squares(lambda x: np.exp(-x * x / (2 * s * s)) / total, 1 - g - o, g - 1 - o, n)[k:].sum())
        box = np.cumsum(squares(flat, 1 - g - o, g - 1 - o, n))
        worst[2] = max(worst[2], (box[np.minimum(np.arange(k, len(every)), len(box) - 1)] / every[k:]).max())
    return worst


exact = small()
bounds = lambda r: [exp(in_ball(r, 8, 1 / 24)), exp(gauss_out(r, 8, 1 / 24)), exp(ball_in(r, 8, 1 / 24))]
show("   8 coefficients in a box of 23 integers, exact over bound: stock %.2f, Gaussians %.2f, balls %.2f" % tuple(x / y for x, y in zip(exact, bounds(0.45))))
check("the exact share of the stock nonce lies under its bound", lambda c: exact[0] <= bounds(0.3 if c else 0.45)[0])
check("so do Gaussians of 40 deviations and all balls past the radius", lambda c: all(x <= y for x, y in zip(exact[1:], bounds(0.9 if c else 0.45)[1:])))
show("   deviation 10 cut to the box: within 2^%.1f of uniform" % (-N1 * log2(sqrt(pi * 200) * erf(1 / sqrt(200)) / 2)))
s = 24500
show("   opened w at 24,500, all residuals inside: 2^%.1f" % (N2 * log2(1 - (s * exp(-(BETA / s) ** 2 / 2) / sqrt(2 * pi) + BETA * ndtr(BETA / s)) / G2)))
exact_ball = lambda r: N1 / 2 * log(pi * N1) + N1 * log(r) - lgamma(N1 / 2 + 1) - N1 * log(2)
check("Chernoff's share of a small ball is above its exact share, within 8 bits", lambda c: 0 <= (in_ball(0.12) - exact_ball(0.125 if c else 0.12)) / LN2 < 8)

# 3. Two independent pieces
A2 = lambda p: p ** (1 / p) / (p / (p - 1)) ** ((p - 1) / p)


def pieces(kb, modq, ex=1, young=True, thick=4):
    def f(v):
        g, r = exp(v[0]), 1 + exp(v[1])
        C = A2(2 / (2 - 1 / r)) * sqrt(A2(r)) if young else 1
        w = 2 * G1 + 2 * g + 2
        kr = 2 * Q * ((1 - w / 2 / Q) ** (1 - r) - 1) / (r - 1) if modq else w
        a = LN2 + ex * ((kb + 2) * LN2 + N1 * log((g + thick * BETA) / (2 * G1)) - v[2])
        return np.logaddexp(a, N1 * (log(C) + (log(kr) - log(g)) / r) + v[2] / r)
    best = min(minimize(f, [log(g), log(r - 1), N1 * log(g / (2 * G1)) + 200], method="Nelder-Mead", bounds=[(5, 13), (-4, 3), (None, None)],
                        options={"xatol": 1e-7, "fatol": 1e-9, "maxiter": 20000, "maxfev": 20000}).fun for g in (8e3, 2e4) for r in (1.5, 2, 3))
    return min(0, best / LN2)


for kb in (32, 64, 128, 192, 256):
    show("3. budget 2^%d: modulo q %.1f, over the integers %.1f" % (kb, pieces(kb, 1), pieces(kb, 0)))
show("   with a square root, budget 2^64: %.1f; two uniform pieces of full width: 2^%.0f" % (pieces(64, 1, 0.5), N1 * log2(0.75)))
check("the sharp constant gives a bound", lambda c: pieces(64, 0, young=not c) < -80)
check("the bound lies above the true rate of two uniform pieces", lambda c: pieces(0, 0, thick=0) > N1 * log2(0.95 if c else 0.75))


def halves(kb, c4=0.65, u=20250):  # the elementary form: 8 B / m0 ((u + 4 beta) / 2 gamma1)^n + c4^(n/4) (W^n m0 / u^n)^(1/2)
    heavy, light = 3 + kb + N1 * log2((u + 4 * BETA) / (2 * G1)), N1 / 4 * log2(c4) + N1 / 2 * log2((2 * G1 + 2 * u + 2) / u)
    return min(0, min(np.logaddexp2(heavy - m, light + m / 2) for m in np.arange(heavy, heavy + 200, 0.25)))


def window_ratio(q, w):  # largest sum of (window sums)^4 over w^2 (sum of g^(4/3))^3 that a power iteration finds
    K = np.array([[(y - x) % q < 2 * w for y in range(q)] for x in range(q)], float)
    best = 0
    for s in (0.2, 0.5, 1, 2):
        g = np.exp(-((np.arange(q) - q // 2) / (w * s)) ** 2)
        for _ in range(300):
            g = (K.T @ (K @ g) ** 3) ** 3
            g /= g.max()
        best = max(best, ((K @ g) ** 4).sum() / (g ** (4 / 3)).sum() ** 3 / w**2)
    return best


show("   by half windows, modulo q: " + ", ".join("2^%d: %.1f" % (kb, halves(kb)) for kb in (32, 64, 128, 192, 256)))
check("small circles keep the constant 2.6", lambda c: max(window_ratio(q, w) for q, w in ((31, 2), (61, 4), (151, 10))) < (1.9 if c else 2.6))


# 4. A joint grid with local pieces
def lp(g, m, T, V):
    ys = list(itertools.product(range(g), repeat=T))
    idx = {k: i for i, k in enumerate((v, j, y) for v in V for j in range(0, g * 2**m, g) for y in ys)}
    G = [(h, y, z) for h in range(T) for y in ys if y[h] == 0 for z in range(min(V), g * 2**m + T * g + max(V))]
    n, row = len(idx), 0
    M = lil_matrix((len(V) * len(G), n + len(G)))
    for col, (h, y, z) in enumerate(G):
        for v in V:
            for t in range(g):
                yy = y[:h] + (t,) + y[h + 1:]
                k = idx.get((v, z - v - sum(yy), yy))
                if k is not None:
                    M[row, k] = 1
            M[row, n + col] = -1
            row += 1
    c = np.zeros(n + len(G))
    c[:n] = -1 / n
    return round(-linprog(c, A_eq=M.tocsr(), b_eq=np.zeros(row), bounds=[(0, 1)] * n + [(0, None)] * len(G)).fun * g * 2**m, 6)


formula = lambda g, m, T, V: g * 2**m - (T - 1) * (g - 1) - (max(V) - min(V))
check("the linear program returns the formula", lambda c: all(lp(*a) == formula(*a) for a in
      ([(8, 2, 2, (-2, 2))] if c else [(4, 2, 1, (-1, 0, 1)), (4, 2, 2, (-1, 0, 1)), (4, 2, 3, (-1, 0, 1)), (8, 2, 2, (0, 1))])))
grid = lambda T, m: (max(0, min(2**20 - (T - 1) * (2 ** (20 - m) - 1) - 2 * BETA, 2 * (G1 - BETA) - 1)) / 2**20) ** N1
for T in (2, 3, 5, 9, 17, 67):
    least = lambda p: min(m for m in range(5, 21) if grid(T, m) >= p)
    cost = {m: m / grid(T, m) for m in range(8, 21) if grid(T, m) > 1e-9}
    b = min(cost, key=cost.get)
    show("4. T = %d: least m %d (rate 0.33), %d (0.05); best m %d saves %d%% of the joint bits a pass; at the first m %+d%%"
         % (T, least(0.33), least(0.05), b, floor(100 * (1 - cost[b] / cost[20])), round(100 * (cost[least(0.33)] / cost[20] - 1))))
check("twenty joint bits give the stock rate on the first block", lambda c: abs(grid(17, 15 if c else 20) - first(BETA)) < 1e-9)
show("   a box of half the width passes %.3f" % (1 - 2 * BETA / G1) ** N1)


def excess(n, u, k):  # the exact mean of (k - S)_+ for a sum S of n draws, uniform on [0, u)
    return Fr(sum((-1) ** j * comb(n, j) * comb(k - u * j + n, n + 1) for j in range(min(n, k // u) + 1)), u**n)


def widened(u, m, T, b, k):  # one coefficient, the window of Lemma 5 with k more values at each end: its distance from key-free, worst shift
    W, far = u * 2**m, 0
    for v in range(-b, b + 1):
        seen = {(y[1:], j + sum(y) + v) for j in range(0, W, u) for y in itertools.product(range(u), repeat=T)}
        window = range(b + (T - 1) * (u - 1) - k, W - b + k)
        far = max(far, sum((y, z) not in seen for y in itertools.product(range(u), repeat=T - 1) for z in window))
    return Fr(far, W * u ** (T - 1))


check("the tail of the other pieces is the error of a wider window", lambda c: all(widened(4, 3, T, 2, k) == excess(T - 1, 4, k + c) / 32 for T in (2, 3, 4) for k in (1, 2, 3)))
k = max(k for k in range(2 * BETA) if N1 * excess(66, 16, k) / 2**20 <= Fr(1, 2**112))
lost = 66 * 15 - 2 * k + 2 * BETA
show("   T = 67, u = 16, uniform pieces, worst shifts, error at most 2^-112 over all coefficients: the window loses %d values (error 2^%.1f), passes %.3f, bound %.3f"
     % (lost, log2(N1 * excess(66, 16, k) / 2**20), (1 - lost / 2**20) ** N1, grid(67, 16)))

# 5. A public offset and a narrow Gaussian term
MS = np.array([1, 1.05, 1.1, 1.2, 1.35, 1.5, 1.75, 2, 2.3, 2.6, 3, 3.5, 4, 4.6, 5.3, 6, 7, 8, 9.5, 11, 13, 15, 18, 22, 30, 45, 60, 120, 300.0])


def offset(blocks, sig, kb, eb=64):
    eps, a = 2.0**-eb, [TAU * RHO2 / s**2 for s in sig]
    lam = TAU * max(a)
    B = sqrt(max(0, sum(b[0] * x for b, x in zip(blocks, a)) - lam))
    chi = np.append(np.arange(0, 9.1, 0.1), min(B / lam, 9))
    den = sqrt(1 - eps) - np.sqrt(eps / np.exp(log_ndtr(-chi)))
    chi, den = chi[den > 0.01], den[den > 0.01]
    tot = np.tile(kb * LN2 / MS, (len(chi), 1))
    for (n, g, out), s, x in zip(blocks, sig, a):
        hi = min(9, (g - BETA) / s)
        t = np.linspace(-9 if out else max(-9, -BETA / s), hi, 400)
        lP = log_ndtr(t)
        h = np.exp(-t * t / 2 - 0.5 * log(2 * pi) - lP)
        th = chi * x / B if B else 0 * chi
        ex = MS[None, :, None] * (lP[None, None, :] + th[:, None, None] * (t * h + h * h)[None, None, :])
        tot = tot + n * np.log((g - BETA - hi * s + s * np.trapezoid(np.exp(np.minimum(ex, 600)), t, axis=2)) / g) / MS[None, :]
    return min(0, ((-chi * B + chi**2 * lam / 2 - 2 * np.log(den))[:, None] + tot).min())


def worst(blocks, kb, eb=64):
    if len(blocks) == 1:
        v, s = max((offset(blocks, [s], kb, eb), s) for s in 2 ** np.arange(3, 16.01, 1 / 4))
        r = minimize_scalar(lambda u: -offset(blocks, [exp(u)], kb, eb), bounds=(log(s) - 0.25, log(s) + 0.25), method="bounded")
        return min(r.fun, -v), [exp(r.x)]
    v, s, t = max((offset(blocks, [s, t], kb, eb), s, t) for s in 2 ** np.arange(8, 15.1, 1 / 2) for t in 2 ** np.arange(8, 14.1, 1 / 2))
    r = minimize(lambda u: -offset(blocks, np.exp(u), kb, eb), [log(s), log(t)], method="Nelder-Mead", options={"xatol": 2e-3, "fatol": 1e-4})
    return min(r.fun, -v), list(np.exp(r.x))


SECOND, FIRST = (N2, G2, 0), (N1, G1, 1)
if not CONTROLS:
    for name, bl in (("second block", [SECOND]), ("first block", [FIRST]), ("both blocks", [FIRST, SECOND])):
        for kb, eb in ((0, 64), (16, 64), (32, 64), (64, 64), (0, 32), (16, 32)):
            v, s = worst(bl, kb, eb)
            show("5. %s, 2^%d candidates, error 2^-%d: %.2f nats, %.1f attempts, deviations" % (name, kb, eb, v, exp(v)), [round(x) for x in s])
    show("   second block with offsets over the line, one candidate, errors 2^-64 and 2^-32: %.1f and %.1f attempts" % tuple(exp(worst([(N2, G2, 1)], 0, eb)[0]) for eb in (64, 32)))
    show("   narrow terms (10 and 100, each at 1 and 2^64 candidates), second block:", [round(float(-offset([SECOND], [s], kb)), 1) for s in (10, 100) for kb in (0, 64)])
    show("   a clipped test with a secret window: about %.1f nats" % min(N2 * (BETA / 2 + s / sqrt(2 * pi)) / G2 + 9 * sqrt(N2 * TAU * RHO2) / s for s in range(300, 6000, 10)))
check("with no edge a wide term costs nothing", lambda c: -offset([(N2, G2 if c else 1e9, 0)], [2**16], 0) < 0.2)

# 6. Margins below beta, and bounds from volume
d = {0: 1}
for _ in range(TAU):
    nxt = {}
    for k, v in d.items():
        for x in range(-4, 5):
            nxt[k + x] = nxt.get(k + x, 0) + v
    d = nxt
over = lambda b: Fr(sum((k - b) * v for k, v in d.items() if k > b), 9**TAU)
margin = lambda bits: next(b for b in range(197) if 2 * over(b) * (Fr(N1, 2 * G1) + Fr(N2, 2 * G2)) <= Fr(1, 2**bits))
for bits in (128, 100, 80, 64):
    b = margin(bits)
    show("6. wrong lift 2^-%d: margin %d, both blocks %.4f, first block alone %.4f" % (bits, b, first(b) * low(b), first(b) * low(BETA)))
check("no coefficient of c s passes beta", lambda c: over(195 if c else 196) == 0)
rng = np.random.default_rng(1)
roots = np.exp(1j * pi * (2 * np.arange(256) + 1) / 256)


def challenge():
    c = np.zeros(256)
    c[rng.choice(256, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    return c


gm = np.array([np.exp(np.log(abs(np.polyval(challenge(), roots))).mean()) for _ in range(2000)])
D = 2 * G2
show("   volume: %.4f nats for any tile, %.3f for balanced tiles (8 times the root norm: mean %.1f, from %.0f to %.0f); cube %.3f and %.3f"
     % (-N2 * log(1 - 8 / D), N2 * 8 * gm.mean() / D, 8 * gm.mean(), 8 * gm.min(), 8 * gm.max(), -log(first(BETA)), -log(low(BETA))))
check("the root norm of a challenge is at most sqrt(tau)", lambda c: gm.max() <= sqrt(TAU) * (0.7 if c else 1))

# 7. Other tiles
SG = sqrt(TAU * 2**26 / 12)
ramp = lambda t: np.where(abs(t) < 1, np.sin(pi * t / 2) ** 2, 1.0)


def foam(L, a, n):  # ramps of length 1 each side of a cut, cuts uniform on [-a, a], L points for each unit of length
    k = rng.poisson(2 * (a + 1) * L, n)
    blk = np.repeat(np.arange(n), k)
    x, u = rng.uniform(-a - 1, a + 1, k.sum()), np.empty(k.sum())
    todo = np.arange(k.sum())
    while len(todo):
        c = rng.uniform(-a, a, len(todo))
        ok = rng.uniform(size=len(todo)) < ramp(x[todo] - c)
        u[todo[ok]] = c[ok]
        todo = todo[~ok]
    X = np.linspace(-a - 1, a + 1, 2001)
    t = X[:, None] - np.linspace(-a, a, 801)[None, :]
    A = ramp(t).mean(1)
    up = np.interp(x, X, (ramp(t) * (t > 0)).mean(1) / A)
    s = x - u
    gr = np.where(abs(s) < 1, pi / np.tan(pi * np.where(abs(s) < 1, s, 0.5) / 2), 0)
    same = np.exp(np.bincount(blk, np.log(np.maximum(np.where(s > 0, up, 1 - up), 1e-300)), n))
    surf = (np.sqrt(np.bincount(blk, gr * gr, n)) * (1 - same)).mean() / L
    return surf, exp(-np.bincount(blk, np.log(np.interp(x, X, A)), n).mean()), (blk, gr, same)


def hints(L, a):
    u = np.linspace(-a, a, 2001) * L * D / N2
    m = N2 * ((SG * sqrt(2 / pi) * np.exp(-u * u / 2 / SG**2) + u * (1 - 2 * ndtr(-u / SG))).mean() - BETA) / D
    return m, poisson.sf(55, m)


def exact_erosion(L, a, n):
    _, _, (blk, gr, same) = foam(L, a, n)
    tot = 0
    for i in range(n):
        g = gr[blk == i]
        g = g[g != 0]
        c, v = challenge(), np.zeros((6, 256))
        for w, p in zip(g, rng.choice(N2, len(g), replace=False)):
            r = np.roll(c, p % 256)
            r[: p % 256] *= -1
            v[p // 256] += w * r
        tot += 4 * abs(v).sum() / BETA * (1 - same[i])
    return tot / n / L


if not CONTROLS:
    for a in (8, 2):
        for L in (1, 2, 4, 6, 7.5, 9, 16, 24):
            s, tr, _ = foam(L, a, 40000 if L < 10 else 15000)
            show("7. foam, cuts within %d ramps, load %g: surface %.2f, trials %.2g, hints %.0f, over 55 in %.0f%%" % ((a, L, s, tr) + (hints(L, a)[0], 100 * hints(L, a)[1])))
    show("   erosion by all keys:", [round(float(exact_erosion(L, 8, 2000)), 2) for L in (1, 4, 9, 24)])
check("with no foam the mean count of hints is 38.2", lambda c: abs(hints(6 if c else 1e-9, 8)[0] - 38.2) < 0.2)
check("at a small load both measures of erosion agree", lambda c: abs(exact_erosion(4 if c else 0.05, 8, 4000) / foam(4 if c else 0.05, 8, 200000)[0] - 1) < 0.15)

cg = lambda t: log(np.sinh(4.5 * t) / (9 * np.sinh(t / 2)))
dcg = lambda t: 4.5 / np.tanh(4.5 * t) - 0.5 / np.tanh(t / 2)


def rate(m, n):  # large-deviation exponent of a sum of n key coefficients
    t = brentq(lambda t: n * dcg(t) - m, 1e-9, 60)
    return t * m - n * cg(t)


def margins(b, top=400, more=3):  # a face that moves R coefficients gets the exponent of an axis face plus 3 nats
    I = rate(b, TAU) + more
    return np.array([b] + [brentq(lambda m: rate(m, TAU * R) - I, 1, 4 * TAU * R - 1) for R in range(2, top + 1)])


def sorted_tile(n, side, mu, m, reps):  # Voronoi cell of side * Z^n under |x|^2 - (sum x)^2 / (n + mu)
    c = 0 if mu is None else 1 / (n + mu)
    R, r = np.arange(1, len(m) + 1), np.arange(n + 1)
    passed = good = near = 0
    hs = []
    for _ in range(reps):
        x = np.sort(rng.uniform(-0.5, 0.5, n))
        S = x.sum()
        dn = r - 2 * np.append(0, np.cumsum(x[::-1])) - c * ((S - r) ** 2 - S * S)
        up = r + 2 * np.append(0, np.cumsum(x)) - c * ((S + r) ** 2 - S * S)
        if mu == 0:  # r moves down tie with n - r moves up, and the fewer moves are taken
            dn, up = dn[: n // 2 + 1], up[: n // 2 + 1]
        if dn.min() < up.min():
            x[n - dn.argmin():] -= 1
        else:
            x[: up.argmin()] += 1
        x = np.sort(x)
        S = x.sum()
        gap = np.minimum(R / 2 - c * R * R / 2 - np.cumsum(x[::-1])[: len(m)] + c * R * S, R / 2 - c * R * R / 2 + np.cumsum(x)[: len(m)] - c * R * S)
        near += (gap / np.sqrt(R - 2 * c * R * R + c * c * R * R * n)).min() < 0.04 / n
        if (gap >= m / side).all():
            h = (abs(x + rng.normal(0, SG / side, n)) > 0.5).sum()
            passed, good = passed + 1, good + (h <= 55)
            hs.append(h)
    return near / reps / (1 - exp(-0.08)), passed / reps, good / reps, np.mean(hs)


def exact_tile(n, side, mu, reps, height=np.inf, top=400):
    """The pass rate of the same tile when each face erodes by 4 |c* n|_1 for its normal n. The faces are those of the R largest
    or least coefficients, so the rate errs a little high. A prism of this half height also loses the margin of the mean."""
    g, k, R, r, total = np.random.default_rng(7), 0 if mu is None else 1 / (n + mu), np.arange(1, top + 1), np.arange(n + 1), 0.0
    for _ in range(reps):
        c = np.zeros(256)
        c[g.choice(256, TAU, replace=False)] = g.choice([-1, 1], TAU)
        rows = toeplitz(c, np.append(c[0], -c[:0:-1]))  # coefficient i of c s is row i times s
        ones = rows.sum(0)
        x, place = np.sort(g.uniform(-0.5, 0.5, n)), g.permutation(n)
        S = x.sum()
        dn = r - 2 * np.append(0, np.cumsum(x[::-1])) - k * ((S - r) ** 2 - S * S)
        up = r + 2 * np.append(0, np.cumsum(x)) - k * ((S + r) ** 2 - S * S)
        x = np.sort(x - (r[1:] > n - dn.argmin()) if dn.min() < up.min() else x + (r[1:] <= up.argmin()))
        ok = True
        for y, p in ((x[::-1], place[::-1]), (-x, place)):
            gap = (R / 2 - k * R * R / 2 - np.cumsum(y)[:top] + k * R * y.sum()) * side
            near = np.nonzero(gap < 4 * R * (TAU + k * n / 256 * abs(ones).sum()))[0]  # no other face can bind
            if ok and len(near):
                m = near[-1] + 1
                v = np.zeros((m, n // 256, 256))
                v[np.arange(m), p[:m] // 256] = rows[p[:m] % 256]
                ok = (gap[near] >= 4 * abs(v.cumsum(0)[near] - k * R[near, None, None] * ones).sum((1, 2))).all()
        total += ok * (1 - 4 * abs(ones).sum() / 256 / height)
    return total / reps


if not CONTROLS:
    for b in (173, 186):
        m = margins(b)
        show("   margins at %d in deviations, faces of 1, 2, 10, 50:" % b, [round(float(m[R - 1] / sqrt(TAU * RHO2 * R)), 1) for R in (1, 2, 10, 50)])
        for mu in (None, N2, 0):
            show("   sorted tile, second block, margin %d, mu %s: surface %.2f, pass %.3f, with at most 55 hints %.3f, hints %.0f" % ((b, mu) + sorted_tile(N2, D, mu, m, 30000)))
    show("   margins 196 R, exact for the cube alone:", [round(sorted_tile(N2, D, mu, 196.0 * np.arange(1, 401), 20000)[1], 3) for mu in (None, N2, 0)])
    for h in (0.003, 0.006):
        p = sorted_tile(N1, 2 * (G1 - BETA + 173) * (1 - h), 0, margins(173), 20000)[1]
        ends = [1 - 12.5 * sd / (h * G1) for sd in (sqrt(TAU * RHO2 / N1), sqrt(TAU * TAU * RHO2 / 3 / N1))]
        show("   prism on the first block, height %g: pass %.3f to %.3f, cube %.3f, share of the box 2^%.0f" % (h, p * ends[1], p * ends[0], first(173), log2(e * h) + N1 * log2(1 - h)))
    show("   exact margins, second block: pass %.3f at mu 1536 and %.3f at mu 0, cube %.3f" % (exact_tile(N2, D, N2, 30000), exact_tile(N2, D, 0, 30000), low(BETA)))
    show("   exact margins, prism on the first block: pass %.3f at height 0.003 and %.3f at 0.006, cube %.3f"
         % (*[exact_tile(N1, 2 * G1 * (1 - h), 0, 200000, h * G1) for h in (0.003, 0.006)], first(BETA)))
check("with no slant the exact margins give the cube's rate", lambda c: abs(exact_tile(N2, D * (0.8 if c else 1), None, 5000) - low(BETA)) < 0.02)
K = sum(exp((R - 1.5) * log(R) - lgamma(R + 1) - R) for R in range(1, 200000))
show("   surface of the permutohedron beside the cube's: %.4f" % K)
check("the sorted tile at mu = 0 has the permutohedron's surface", lambda c: abs(sorted_tile(N2, D, None if c else 0, margins(173), 30000)[0] - K) < 0.05)

E8 = [v for i, j in itertools.combinations(range(8), 2) for a in (1, -1) for b in (1, -1) for v in [np.eye(8)[i] * a + np.eye(8)[j] * b]]
E8 = np.array(E8 + [np.array(s) for s in itertools.product((0.5, -0.5), repeat=8) if sum(x < 0 for x in s) % 2 == 0])
frame = []
for r in E8:
    if all(abs(r @ s) < 1e-9 for s in frame):
        frame.append(r)
width = lambda F: max(-linprog(-np.eye(8)[i], A_ub=E8 @ F.T, b_ub=np.ones(240), bounds=[(None, None)] * 8).fun for i in range(8)) / sqrt(0.5)
show("   E8: surface %.2f in the usual frame, %.2f in a frame of roots, share of the box 2^-%d; Leech: from %.2f to 1, share 2^-%d"
     % (width(np.eye(8)), width(np.array(frame) / sqrt(2)), round(N1 * log2(sqrt(2))), (pi**12 / gamma(13)) ** (1 / 24), N1))
check("a frame of roots fits the cell of E8 exactly", lambda c: abs(width(np.eye(8) if c else np.array(frame) / sqrt(2)) - 1) < 1e-6)
v = []
for _ in range(0 if CONTROLS else 1000):
    t = 0
    for _ in range(5):
        y = rng.uniform(-0.5, 0.5, 2048)
        y = y[rng.uniform(size=2048) < np.cos(pi * y) ** 2][:256]
        h = np.convolve(challenge(), pi / G1 * np.tan(pi * y))
        t += 4 * abs(h[:256] - np.append(h[256:], 0)).sum()
    v.append(exp(-t))
if v:
    show("   density cos^2: loses %.2f nats; divergence from uniform %.0f bits" % (-log(np.mean(v)), N1 * (1 - LN2) / LN2))

# One low part tried on several challenges (outside Corollary 2)
def again(reuse, runs=20000):
    g, s2 = np.random.default_rng(5), np.random.default_rng(6).integers(-4, 5, (6, 256))
    rows = []
    for _ in range(200):
        c = np.zeros(256, int)
        c[g.choice(256, TAU, replace=False)] = g.choice([-1, 1], TAU)
        rows.append(np.concatenate([(h := np.convolve(c, s))[:256] - np.append(h[256:], 0) for s in s2]))
    rows, hits = np.array(rows), np.zeros(2)
    for _ in range(runs):
        r = g.integers(-G2 + 1, G2 + 1, N2)
        edge = np.nonzero(abs(r) >= G2 - 2 * BETA)[0]
        ok = (abs(r[edge][None, :] - rows[g.choice(200, 64, replace=False)][:, edge]) < G2 - BETA).all(1)
        hits += [ok[:2].any(), ok.any()] if reuse else ok[0]
    return hits / runs


tries = again(not CONTROLS)
show("   one low part on 2 and 64 challenges: passes with chance %.2f and %.2f" % tuple(tries))
check("about 0.33 and 0.40", lambda c: abs(tries[0] - 0.335) < 0.01 and abs(tries[1] - 0.40) < 0.01)

# 8. Margins of slanted faces at equal error, and the foam under them
rng, E0, TW = np.random.default_rng(8), float(over(173)), np.exp(1j * pi * np.arange(256) / 256)
times = lambda c, v: (np.fft.ifft(np.fft.fft(c * TW) * np.fft.fft(v * TW)) * TW.conj()).real  # products in Z[X]/(X^256 + 1)
DEV = sqrt(TAU * RHO2)
mean = lambda x: (np.mean(x), np.std(x) / sqrt(len(x)))
length = lambda n, mu, R: sqrt(R - 2 * R * R / (n + mu) + R * R * n / (n + mu) ** 2)  # of the normal of a face of the sorted tile


def counted(R, b=173):  # the margin of a face on R polynomials, at the error of an axis face with margin b, from exact counts
    tail = lambda m: float(excess(TAU * R, 9, 4 * TAU * R - m)) - float(over(b)) * sqrt(R)
    lo, hi = 0, 4 * TAU * R
    while hi - lo > 1:
        lo, hi = ((lo + hi) // 2, hi) if tail((lo + hi) // 2) > 0 else (lo, (lo + hi) // 2)
    return (lo + tail(lo) / (tail(lo) - tail(hi))) / sqrt(R)


def own_margin(w):  # the margin on <w, s> for w = c* n, set for this challenge and this unit normal
    w = abs(w[abs(w) > 1e-9])

    def f(t):
        x = t * w
        spread = (x * x * (0.25 / np.sinh(x / 2) ** 2 - 20.25 / np.sinh(4.5 * x) ** 2)).sum()
        return (np.log(np.sinh(4.5 * x) / (9 * np.sinh(x / 2))) - x * dcg(x)).sum() - log(t * sqrt(2 * pi * spread) * E0)

    t = brentq(f, 0.3, 2.5, xtol=1e-7)
    return (w * dcg(t * w)).sum()


LEAN = np.array([x * np.cos(pi * np.arange(256) / 256 - pi * p / 12) for x in (0, 0.6, 0.9, 1.2, 1.5) for p in range(24)])
SYM = np.zeros((257, len(LEAN), TAU + 1))  # elementary symmetric sums of cosh over the places from j on
SYM[:, :, 0] = 1
for j in range(255, -1, -1):
    SYM[j, :, 1:] = SYM[j + 1, :, 1:] + np.cosh(LEAN[:, j, None]) * SYM[j + 1, :, :-1]


def leaning(m):  # challenges of mass proportional to exp(<a, c>) for a row a of LEAN, with the logs of their weights against uniform ones
    i, left, c = rng.integers(len(LEAN), size=m), np.full(m, TAU), np.zeros((m, 256))
    for j in range(256):
        take = rng.random(m) * SYM[j, i, left] < np.cosh(LEAN[i, j]) * SYM[j + 1, i, left - 1] * (left > 0)
        c[:, j] = take * np.where(rng.random(m) * (1 + np.exp(-2 * LEAN[i, j])) < 1, 1, -1)
        left -= take
    return c, -logsumexp(c @ LEAN.T - np.log(SYM[0, :, TAU] / comb(256, TAU)), axis=1, b=1 / len(LEAN))


def one_margin(n, mu, R, runs, lean=False, apart=False):
    """One margin for all challenges and places, on the face of the sorted tile that moves R coefficients, with its error."""
    size, at, K, logw = length(n, mu, R), np.cos(pi * (np.arange(10) + 0.5) / 10), [], []
    t0 = sqrt(R) * brentq(lambda t: TAU * R * (cg(t) - t * dcg(t)) - log(E0), 1e-3, 3)
    for _ in range(runs // 500):
        v = np.full((500, n), -R / (n + mu))
        places = 256 * np.arange(R) + rng.integers(256, size=(500, R)) if apart else rng.random((500, n)).argpartition(R, axis=1)[:, :R]
        np.put_along_axis(v, places, 1 - R / (n + mu), 1)
        c, lw = leaning(500) if lean else (np.array([challenge() for _ in range(500)]), np.zeros(500))
        h = np.cosh(np.multiply.outer(t0 * (0.8 + at / 2), times(c[:, None], v.reshape(500, -1, 256) / size).reshape(500, n)))
        K.append(np.log(((((16 * h + 8) * h - 12) * h - 4) * h + 1) / 9).sum(2))  # the moment function of a key coefficient, in cosh
        logw.append(lw)
    cheb, x = np.polynomial.chebyshev, np.linspace(-1, 1, 201)
    fit, t, logw = cheb.chebfit(at, np.concatenate(K, 1), 9), t0 * (0.8 + x / 2), np.concatenate(logw)
    K, front = cheb.chebval(x, fit), np.log(t * t * np.sqrt(2 * pi * cheb.chebval(x, cheb.chebder(fit, 2))) * 2 / t0 * E0)

    def errors(m):  # each draw at its own saddle point, over the target
        j = (K - t * m).argmin(1)
        return np.exp(logw + (K - t * m - front)[np.arange(runs), j])

    m = brentq(lambda m: log(errors(m).mean()), 9 * DEV, 16 * DEV)
    return m, mean(errors(m))[1] / log(errors(m).mean() / errors(m + 1).mean())


def wide_foam(L, rounds=6, blocks=60000, faces=3000):  # surface, its rise when each face takes its own margin, their product, and trials
    areas, trials, ratio = [], [], np.ones(faces)
    for _ in range(rounds):
        _, tr, (blk, gr, same) = foam(L, 8, blocks)
        areas.append(np.sqrt(np.bincount(blk, gr * gr, blocks)) * (1 - same) / L)
        trials.append(log(tr))
    ends, a = np.searchsorted(blk, np.arange(faces + 1)), areas[-1][:faces]
    for i in np.nonzero(a)[0]:
        g, v = gr[ends[i]:ends[i + 1]], np.zeros(N2)
        v[rng.choice(N2, len(g), replace=False)] = g / np.linalg.norm(g)
        ratio[i] = own_margin(times(challenge(), v.reshape(6, 256)).ravel()) / 173
    (s, se), r = mean(np.concatenate(areas)), a @ ratio / a.sum()
    return s, r, s * r, sqrt((se * r) ** 2 + s * s * ((a * (ratio - r)) ** 2).sum() / a.sum() ** 2), exp(np.mean(trials))


def full_foam(d, runs, weigh=True):  # blocks of d coefficients, each sine over a whole cell: surface, erosion by all keys, hints on 1,536
    out = []
    for _ in range(runs):
        y = rng.uniform(0, 1, 4096)  # the place of the point between its two cuts
        y = y[rng.uniform(size=4096) < (np.sin(pi * y) ** 2 if weigh else 1)][:N2]
        g = np.where(np.arange(N2) < d, pi / np.tan(pi * y), 0)
        out.append((np.linalg.norm(g) / (d / 2), 4 * abs(times(challenge(), g.reshape(6, 256))).sum() / BETA / (d / 2),
                    np.minimum(1, abs(y - 0.5 + rng.normal(0, SG / D, N2))).sum()))  # the cut is uniform over a cell
    return [x for col in zip(*out) for x in mean(col)]


check("the closed form gives the tail of part 6", lambda c: all(excess(TAU, 9, 4 * TAU - b - c) == over(b) for b in (143, 173, 195)))
for b in (173, 141):
    limit = brentq(lambda t: log(DEV * (exp(-t * t / 2) / sqrt(2 * pi) - t * ndtr(-t)) / float(over(b))), 5, 12)
    show("8. axis margin %d, exact counts, faces on 1, 2, 4, 6 polynomials:" % b, ["%.2f" % (counted(R, b) / DEV) for R in (1, 2, 4, 6)], "normal limit %.2f" % limit)
two = np.zeros((6, 256))
two[1, 5] = two[4, 200] = sqrt(0.5)
check("the margin for one challenge meets the exact count", lambda c: abs(own_margin(times(challenge(), two).ravel()) - counted(1 if c else 2)) < 0.2)
check("the margin for all challenges meets the exact count", lambda c: abs(one_margin(N2, 1e12, 4, 500, apart=True)[0] - counted(6 if c else 4)) < 0.2)
c, logw = leaning(40000)
check("weighed, leaning challenges have the square 49 at the root next to 1", lambda x: abs((abs(c @ TW) ** 2 * np.exp(0 if x else logw)).mean() / TAU - 1) < 0.05)
above, took = [], margins(173, more=0 if CONTROLS else 3)
for name, n, mu, lean, runs, sizes in (("second block, mu 1536", N2, N2, False, 30000, (2, 4, 10, 50)), ("the same, leaning challenges", N2, N2, True, 10000, (50, 100, 200, 400)),
                                       ("first block, mu 0", N1, 0, False, 30000, (2, 4, 10, 50, 400))):
    need = {R: one_margin(n, mu, R, runs, lean) for R in sizes[: 1 if CONTROLS else None]}
    above += [m + 2 * se < took[R - 1] / length(n, mu, R) for R, (m, se) in need.items() if R <= 100 or mu == 0]
    show("   one margin for all challenges, sorted tile, %s, %d draws each:" % (name, runs),
         ", ".join("%d: %.2f +- %.2f (part 7 takes %.2f)" % (R, m / DEV, se / DEV, took[R - 1] / length(n, mu, R) / DEV) for R, (m, se) in need.items()))
check("the margins of part 7 lie above these, on the second block up to 100 coefficients", lambda c: all(above))
if not CONTROLS:
    R, rates = np.arange(1, 401), []
    for m in (took, np.where(R > 100, BETA * R * (1 + (N2 - 2 * R) / (2 * N2)), took)):
        rng = np.random.default_rng(9)
        rates.append(sorted_tile(N2, D, N2, m, 30000)[1])
    show("   second block, mu 1536, 30,000 draws: pass %.4f, and %.4f if faces of over 100 coefficients take the margin that no shift passes" % tuple(rates))
    rows = {L: wide_foam(L) for L in (9, 10)}
    for L, row in rows.items():
        show("   foam, cuts within 8 ramps, load %d, 360,000 blocks, a margin for each of 3,000 faces and its challenge: surface %.3f, margins %.3f times 173, erosion %.3f +- %.3f, trials %.2g" % (L, *row))
    x, drop = (rows[9][2] - 1) / (rows[9][2] - rows[10][2]), rows[9][2] - rows[10][2]
    se, tr = sqrt(((1 - x) * rows[9][3]) ** 2 + (x * rows[10][3]) ** 2) / drop, rows[9][4] ** (1 - x) * rows[10][4] ** x
    show("   it breaks even at load %.2f +- %.2f, with %d +- %d trials and over 55 hints in %.0f%%" % (9 + x, se, round(tr, -2), round(tr * se * log(rows[10][4] / rows[9][4]), -2), 100 * hints(9 + x, 8)[1]))
for d in (N2,) if CONTROLS else (128, 256, N2):
    full = full_foam(d, 3000, not CONTROLS)
    show("   full foam, blocks of %d, 3,000 draws: surface %.4f +- %.4f, erosion by all keys %.3f +- %.3f, hints %.1f +- %.1f, trials 2^%.0f a block in the mean"
         % (d, *full, -d * log2((np.sin(pi * np.arange(4096) / 4096) ** 2).mean())))
check("the full foam has just under the surface 4 pi sqrt(n) of Kindler et al.", lambda c: 0.97 < full[0] / (4 * pi * sqrt(N2) / (2 * N2)) < 1)
print("failed:", failed if failed else "none")
sys.exit(1 if failed else 0)
