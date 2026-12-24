"""Numbers for proofs/lower-bounds/matched-tests.md: matched local tests beside f corrupt signers, and parts that each party deals.

Run:  python3 matched-tests.py              prints the tables and checks
      python3 matched-tests.py --controls   raises each bound by a tenth and halves each B; the checks against rules, splits, rows and dealings must then fail
psi(j, B) is -2 ln of the least singular value of the shift by B on polynomials of degree under j. Lambda is the sum of Theorem 2 (ii).
"""
import sys
from itertools import combinations
from math import asinh, comb, exp, factorial, floor, log, log10, sqrt

import numpy as np
from numpy.polynomial.hermite_e import hermeroots
from scipy.optimize import linprog, minimize, minimize_scalar

UP = 1.1 if "--controls" in sys.argv else 1.0
checks = []


def check(name, ok, control=False):
    checks.append((bool(ok), control))
    print("ok  " if ok else "FAIL", name)


def psi(j, b):
    s = np.array([[b ** (l - k) * sqrt(factorial(l) / factorial(k)) / factorial(l - k) if l >= k else 0.0 for l in range(j)] for k in range(j)])
    return -2 * log(np.linalg.svd(s, compute_uv=False)[-1])


root = lambda j: max(hermeroots([0] * j + [1]))
ups = lambda t, f: (1 + sqrt((t - 1) * f / (t - f))) ** 2 / t
lam = lambda t, f: [sqrt(ups(t - k, f - k) / (t - k)) for k in range(f + 1)]
big = lambda t, f: sum(x ** (2 / 3) for x in lam(t, f)) ** 1.5
any_split = lambda t, f, b0, extra=0.0: b0 * big(t, f) / sqrt(1 + extra + b0 * b0 * sum(x * x for x in lam(t, f)) / 4)
down = lambda x: "%g" % (floor(x / 10 ** (floor(log10(x)) - 1)) * 10 ** (floor(log10(x)) - 1))

B65 = sqrt(49 * (1280 * 6.3 ** 2 / 124000 ** 2 + 1536 * 1.41 ** 2 / 24500 ** 2))
B87 = sqrt(60 * (1792 * 2.56 / 32 + 2048 * 0.28) / 5.0e8)
print(f"1. T = 2f + 1: T sqrt(Upsilon) / f, Lambda / f, and least attempts at b0 = {B65:.5f}:")
print("   (i) two moments, to 2^-35 | (i) ten moments, to 2^-60 | (i) L <= 2^-36 at gamma = 0.85, best j | (ii), to 2^-35 | (iii) at K = 1000 (f + 1), sum of eta_i <= 2^-35")
for f in (4, 8, 12, 16, 33, 50, 100):
    t, h, k = 2 * f + 1, f + 1, 1000 * (f + 1)
    b, mu = B65 * sqrt(ups(t, f)), -t * log(1 - sqrt(2) * 2.0 ** -35)
    loss = lambda j: 3 ** (j - 1) * h ** (j - 2) * 2.0 ** -36 / 0.85 ** (j - 1)
    top, j = max((t * (psi(j, b) + log(1 - loss(j))), j) for j in range(2, 12) if loss(j) < 1)
    print(f"   f = {f}: {t * sqrt(ups(t, f)) / f:.3f}, {big(t, f) / f:.3f}; {down(exp(2 * t * asinh(b / 2) - mu))} | {down(exp(t * (psi(6, b) + log(1 - 3 ** 5 * 2.0 ** -60))))}"
          f" | {down(exp(top))} (j = {j}) | {down(exp(any_split(t, f, B65) - mu))} | {down(exp(any_split(t, f, B65, (f + 1) / k) + log(1 - sqrt(2) * k * 2.0 ** -35)))}")
print(f"2. b0 = {B87:.4f}: least attempts on equal widths at f = 10, 16, 33 for 14, 12, 10 moments matched to 2^-60:",
      ", ".join(down(exp((2 * f + 1) * (psi(m // 2 + 1, B87 * sqrt(ups(2 * f + 1, f))) + log(1 - 3 ** (m // 2) * 2.0 ** -60)))) for f, m in ((10, 14), (16, 12), (33, 10))))
grid = np.geomspace(1e-3, 3, 60)
check("psi(2, B) = 2 asinh(B / 2)", all(abs(psi(2, b) - 2 * asinh(b / 2)) < 1e-9 for b in grid))
check("psi(j, B) >= x_j B - (x_j^2 + j - 1) B^2 / 2 for j = 2 to 12", all(psi(j, b) >= root(j) * b - (root(j) ** 2 + j - 1) * b * b / 2 - 1e-9 for j in range(2, 13) for b in grid[:45]))
check("T sqrt(Upsilon) >= 2f for f < T <= 400", all(t * sqrt(ups(t, f)) >= 2 * f for t in range(2, 401) for f in range(1, t)))
check("Lambda >= 0.649 f^2 sqrt(2f / (f + 1)) / (2f + 1) and sum of lambda_k^2 <= 2 at T = 2f + 1, for f = 1 to 500",
      all(big(2 * f + 1, f) >= 0.649 * f * f * sqrt(2 * f / (f + 1)) / (2 * f + 1) and sum(x * x for x in lam(2 * f + 1, f)) <= 2 for f in range(1, 501)))

# the best rule on a fine grid whose coefficients 1 to 2j - 2 lie within eps / sqrt(2j - 2), by a linear program
u = np.arange(-12, 12, 0.02) + 0.01


def best_rule(j, b, eps):
    w = np.exp(-(u - b) ** 2 / 2) * 0.02 / sqrt(2 * np.pi)
    he = [np.ones_like(u), u]
    for i in range(1, 2 * j - 2):
        he.append(u * he[i] - i * he[i - 1])
    rows = [w * (s * he[i] / sqrt(factorial(i)) - eps / sqrt(2 * j - 2)) for i in range(1, 2 * j - 1) for s in (1, -1)]
    return -log(-linprog(-w, A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=(0, 1), method="highs").fun)


for n, name, cases in ((3, "matched", ((2, 0.3, 0), (2, 1.0, 0), (3, 0.3, 0), (4, 0.2, 0))), (4, "nearly matched", ((2, 0.3, 0.01), (2, 1.0, 0.1), (3, 0.3, 0.001), (4, 0.2, 0.001)))):
    best = [(j, b, e, best_rule(j, b, e), psi(j, b) + log(1 - (sqrt(2) if j == 2 else 3 ** (j - 1)) * e)) for j, b, e in cases]
    print(f"{n}. ln M of the best {name} rule on a grid | the bound:", "; ".join(f"j = {j}, B = {b}, eps = {e}: {x:.4f} | {y:.4f}" for j, b, e, x, y in best))
    check(f"no {name} rule passes the bound", all(x >= UP * y - 1e-6 for j, b, e, x, y in best), True)


def least_split(t, f, b0, parts, orders, k):
    """Least sum of 2 asinh(B_i / 2) over fractions for each block, at the lengths b lambda in each block's own order; a signer may take k times its plain squared length for B_i^2."""
    sq = np.zeros((t, len(parts)))
    for n, (part, order) in enumerate(zip(parts, orders)):
        sq[list(order), n] = part * (b0 * np.array(lam(t, f))) ** 2
    pay = lambda y: 2 * np.arcsinh(np.sqrt(y) / 2).sum()

    def cost(z, rest):
        a = np.exp(z.reshape(rest.shape))
        return pay((rest * (a * (rest > 0)).sum(axis=0) / a).sum(axis=1)) / b0
    used = [i for i in range(t) if sq[i].any()]
    best = lambda rest: b0 * min(minimize(cost, rng.normal(size=rest.size), (rest,), "L-BFGS-B", bounds=[(-9, 9)] * rest.size).fun for _ in range(5)) if rest.size else 0.0
    return min(pay(k * sq[list(cut)].sum(axis=1)) + best(sq[[i for i in used if i not in cut]]) for r in range(len(used) + 1) for cut in combinations(used, r))


rng, split = np.random.default_rng(1), []
for t, f, b0, parts, orders, k in ((3, 1, 0.02, (0.4, 0.6), ((0, 1), (0, 1)), 1e9), (3, 1, 1.0, (0.4, 0.6), ((0, 1), (1, 2)), 1e9), (5, 2, 0.02, (0.1, 0.9), ((0, 1, 2), (4, 3, 2)), 1e9),
                                   (5, 2, 0.5, (0.2, 0.3, 0.5), ((0, 1, 2), (2, 1, 0), (1, 0, 2)), 1e9), (3, 1, 0.02, (0.4, 0.6), ((0, 1), (1, 0)), 20), (5, 2, 0.02, (0.5, 0.5), ((0, 1, 2), (0, 1, 2)), 6)):
    split.append((t, f, b0, k, least_split(t, f, b0, parts, orders, k), any_split(t, f, b0, (f + 1) / k)))
print("5. best fractions for each block | the bound of (ii) and (iii):", "; ".join(f"T = {t}, f = {f}, b0 = {b0}, K = {k:g}: {x:.4f} | {y:.4f}" for t, f, b0, k, x, y in split))
check("no fractions pass the bound", all(x >= UP * y - 1e-9 for t, f, b0, k, x, y in split), True)

# ---- (M1) before the check on keys, from the printed rows: signers, f, V, B, variances of the tested vector, variances that f signers miss ----
rows = []
for t, n, f, pv, nv, beta, v, b in ((7, 10, 3, (8738330, 347056), (28620558, 1136706), (231694, 112516, 77813), 66.5e6, 0.0414), (9, 13, 4, (3324659, 132044), (70630292, 2805182), (102376, 48276, 33214), 55.5e6, 0.0415),
                                    (13, 19, 6, (359523, 14279), (243070389, 9653884), (33003, 14348, 9865), 41.6e6, 0.0419), (17, 25, 8, (29849, 1186), (580856828, 23069550), (14840, 5904, 4184), 33.2e6, 0.0427)):
    g = n - t + 1
    w = lambda k: sum(beta[a] * comb(k - 1, a) * comb(g - k, 2 - a) for a in range(3)) / 2 ** 20
    piece = lambda taken: sum(comb(t - 1, k - 1) * comb(n - t, g - k) * (1 / k - taken * w(k)) ** 2 for k in range(1, g + 1))
    noise = sum(comb(t - 1, a) * comb(n - t, 2 - a) * (beta[a] / 2 ** 20) ** 2 for a in range(3))
    rows.append((f"ramp, {t} of {n}", t, f, v, b, [(piece(1) * pv[l] + noise * nv[l]) / 2 ** 20 for l in (0, 1)],
                 [1 / (1 / (comb(n - f, t - 1 - f) * pv[l]) + comb(g, 3) ** 2 / (comb(n - f, 3) * nv[l])) / 2 ** 20 for l in (0, 1)]))
for t, n, v, b, weights, dense in ((5, 9, 51101654, 393, (1, 2, 5), 64), (7, 10, 48613225, 443, (1, 2, 2, 3, 6), 64), (11, 15, 36278017, 453, (1, 1, 4, 4), 54), (13, 19, 29393764, 443, (1, 1, 4, 4), 34), (17, 25, 23337092, 447, (1, 1, 2, 4), 30)):
    var = [sum(x * x for x in weights) / 4, dense / 128]
    rows.append((f"narrow, {t} of {n}", n, t - 1, v, b / 1e4, var, [(n - t + 1) * x for x in var]))
for t, n, v, b in ((3, 5, 96523268, 715), (4, 7, 74581976, 798), (5, 9, 62471038, 863), (7, 10, 59559441, 989)):
    var = [max(sum((i + j) % n < t for j in range(lo, hi)) for i in range(1, n + 1)) / (hi - lo) * 20 / 3 for lo, hi in ((0, 1280), (1280, 2816))]
    rows.append((f"stock, {t} of {n}", n, t - 1, v, b / 1e4, var, [20 / 3, 20 / 3]))
shift = lambda var, v: sqrt(49 * (1280 * var[0] / 32 + 1536 * var[1]) / v)
print("6. b0 sqrt(Upsilon), mean shift of a tested vector before the check, B, and gamma:")
for name, t, f, v, b, var, miss in rows:
    print(f"   {name}: {shift(miss, t * v) * sqrt(ups(t, f)):.4f}, {shift(var, v):.4f}, {b:.4f}, {1 - 2 * 1183 ** 2 / v:.3f}")
spare = [(b / shift(var, v)) ** 2 for name, t, f, v, b, var, miss in rows]
print(f"   B^2 over the mean squared shift: {min(spare):.2f} to {max(spare):.2f}")
check("each row keeps (M1)", all(x * (0.25 if UP > 1 else 1) >= 1 for x in spare), True)
check("each mean shift is at least b0 sqrt(Upsilon), and gamma >= 0.85", all(shift(var, v) >= shift(miss, t * v) * sqrt(ups(t, f)) * (1 - 1e-9) and 2 * 1183 ** 2 <= 0.15 * v for name, t, f, v, b, var, miss in rows))


# ---- parts that each party deals ----
def factor(n, f):
    h = n - f
    beta = sqrt((n - 2) * f / ((n - 1) * (h - 1)))
    return minimize_scalar(lambda p: (sqrt((1 - p) ** 2 + p * p / (n - 1)) + abs(p) * beta) ** 2, bounds=(-1, 2), method="bounded", options=dict(xatol=1e-12)).fun


closed = lambda n: (sqrt((n - 1) * (n - 2)) + sqrt(2)) ** 2 / n ** 2
print("7. gain in variance at 2f = N - 1:", ", ".join(f"N = {n}: {100 * (1 - closed(n)):.2f}%" for n in (3, 5, 7, 9, 13, 17, 25)))
check("the closed form is the least value", all(abs(factor(n, (n - 1) // 2) - closed(n)) < 1e-7 for n in range(3, 60, 2)))
check("the bound on the gain decreases in N, for odd N up to 2,001", all(closed(n) < closed(n + 2) < 1 for n in range(3, 2000, 2)))
check("no gain at 2f >= N", all(factor(n, f) > 1 - 1e-9 for n in range(4, 40) for f in range((n + 1) // 2, n - 1)))


def ratio(z, n, f):
    """Mean variance of a part times N - f, over the least variance that a set of f misses, when the set sees its own dealings and its parts."""
    blocks = z.reshape(n, n, n)  # dealer k, coordinate, part i
    r = np.zeros((n * n, n, n))
    for k in range(n):
        r[k * n:(k + 1) * n, k, :] = blocks[k]
    miss = []
    for c in combinations(range(n), f):
        rest = [k for k in range(n) if k not in c]
        s, seen = r[:, rest, :].sum(axis=(1, 2)), r[:, rest, :].sum(axis=1)[:, list(c)]
        e = s - seen @ np.linalg.lstsq(seen, s, rcond=None)[0]
        miss.append(e @ e)
    miss = np.array(miss)
    return (z @ z) / n * (n - f) / ((miss ** -40.0).sum() ** (-1 / 40)), (z @ z) / n * (n - f) / miss.min()


rng, found = np.random.default_rng(1), []
for n, f in ((3, 1), (4, 2), (5, 2), (3, 2)):
    runs = [minimize(lambda z: ratio(z, n, f)[0], np.array([0.1 * np.eye(n) + np.outer(x, x) for x in np.eye(n)]).ravel() + 0.05 * rng.normal(size=n ** 3),
                     method="L-BFGS-B", options=dict(maxiter=400)) for _ in range(3)]
    found.append((n, f, min(ratio(x.x, n, f)[1] for x in runs), closed(n) if 2 * f == n - 1 else 1.0))
print("8. descent over all dealings | the bound:", "; ".join(f"N = {n}, f = {f}: {x:.3f} | {y:.3f}" for n, f, x, y in found))
check("no dealing passes the bound", all(x >= UP * y - 1e-6 for n, f, x, y in found), True)
sys.exit(0 if all(ok != (UP > 1 and control) for ok, control in checks) else 1)
