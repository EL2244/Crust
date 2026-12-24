"""Constants and checks for proofs/lower-bounds/squares-quadratic.md: the leak of one pass of a nonce of degree two.

Run: python3 squares-quadratic-leak.py

Part 1 computes the constants of the theorem in exact fractions, the figures of the corollary and the patterns of cycles.
Part 2 checks steps of the proof on small cases, in floating point, by sums over all signs and quadrature.
Each check has a control, a changed claim that must not hold.
"""
import itertools
import math
from collections import Counter
from fractions import Fraction as Fr
from math import comb, factorial as fac

import numpy as np
from numpy.polynomial.hermite_e import hermegauss, hermeval

rng = np.random.default_rng(7)


def report(name, holds, control_breaks, text=""):
    print(f"{'pass' if holds and control_breaks else 'FAIL'} {name}: {text}".rstrip(": "))
    assert holds, name
    assert control_breaks, name + " (the control held)"


def down(x):
    """log2 of x, rounded down to two places."""
    return f"{math.floor(100 * math.log2(x)) / 100:.2f}"


# Part 1: the constants.

def times(a, b):
    return [sum(a[i] * b[k - i] for i in range(k + 1)) for k in range(7)]


SEC = [Fr(1)]                                              # series in s^2
for k in range(1, 7):
    SEC.append(-sum(Fr((-1) ** i, fac(2 * i)) * SEC[k - i] for i in range(1, k + 1)))
TAN = times([Fr((-1) ** k, fac(2 * k + 1)) for k in range(7)], SEC)   # tan s / s
XI = [times(SEC, [Fr(-1, 2) ** k / fac(k) for k in range(7)])]       # XI[o][k]: s^2k in (tan s / s)^o sec s exp(-s^2 / 2)
for o in range(12):
    XI.append(times(XI[-1], TAN))
PATTERNS = {3: {(1, 0, 1): 3}, 4: {(1, 0, 1): 4, (2, 0, 1): 4, (2, 2, 0): 2},
            6: {(1, 0, 1): 6, (2, 0, 1): 6, (2, 0, 2): 18, (2, 1, 1): 30, (3, 0, 1): 6, (3, 1, 1): 36, (3, 3, 0): 8,
                (4, 0, 1): 6, (4, 2, 0): 9}}               # (common edges, new single edges, longer new paths)


def loss(n):
    return Fr(101, 100) * Fr(38, 37) ** n


def pair(i, l, h):
    return sum(fac(r) * comb(i, r) ** 2 * fac(2 * i - 2 * r) * XI[2 * i - 2 * l][l - r] * h ** (l - r)
               for r in range(l + 1)) / (fac(i) * fac(i - l))


def branches(d, delta, xi):
    """c, the sums S_i, and the five lower bounds on the divergence over kappa alpha^6."""
    assert xi ** 3 >= delta ** 4
    c, h = (1 - 12 * delta ** 4) / (12 + 90 * xi), delta * d
    s = {i: pair(i, i, h) / d ** i + sum(n * pair(i, l, h) * delta ** a * xi ** b / d ** l for (l, a, b), n in PATTERNS[i].items())
         for i in PATTERNS}
    light = [c / (2 * loss(2 * i) * (comb(2 * i, i) * c + s[i] + d ** -i)) for i in PATTERNS]
    return c, s, [h ** 4 / (30 * loss(4)), 1 / (26 * 9 ** 4 * loss(8))] + light


ratio = Fr(27183, 10000) * Fr(14143, 10000) / 8            # over e sqrt(2) / 8
report("the exponential moment is under 1.445", 1 + ratio ** 2 / (1 - ratio) < Fr(1445, 1000), 1 + ratio ** 2 / (1 - ratio) > Fr(144, 100))
small = 1 / (1 - Fr(75, 4 * 300 ** 2))                     # over exp(75 K chi^2 / 4)
report("the factor 1.01", Fr(1445, 1000) ** 2 * small < Fr(101, 100) ** 75, Fr(1445, 1000) ** 2 > Fr(1009, 1000) ** 75)
report("the series have no negative term", min(min(row) for row in XI) >= 0, min(times(SEC, [Fr(-1) ** k / fac(k) for k in range(7)])) < 0)
for d, delta, xi, twice in ((Fr(1), Fr(1, 9), Fr(535, 10000), 36), (Fr(1, 4), Fr(1, 6), Fr(918, 10000), 47)):
    c, s, low = branches(d, delta, xi)
    print(f"d = {d}, delta = {delta}, xi = {float(xi)}: c over {math.floor(c * 10 ** 4) / 10 ** 4}")
    print("  P(6, l) for l = 0 to 6, rounded up:", ", ".join(str(math.ceil(pair(6, l, delta * d) * 10) / 10) for l in range(7)))
    print("  S_3, S_4, S_6, rounded up:", ", ".join(str(math.ceil(s[i] * 10) / 10) for i in s))
    print("  log2 of the bounds, rounded down (two heavy cases; cycles of 3, 4, 6):", ", ".join(down(x) for x in low))
    report(f"all five are over 2^-{twice / 2:g}", min(low) ** 2 > Fr(1, 2 ** twice), min(low) ** 10 < Fr(1, 2 ** (5 * twice - 1)),
           f"the least is {float(min(low)) * 2 ** (twice / 2):.4f} times that")
grid = [min(branches(Fr(k, 50), Fr(1, 9), Fr(535, 10000))[2]) / Fr(k, 50) ** 6 for k in range(1, 51)]
flat = [min(branches(Fr(k, 50), Fr(1, 9), Fr(535, 10000))[2]) / Fr(k, 50) ** 3 for k in range(1, 51)]
report("over d^6 the bound is least at d = 1, 50 values", min(grid) == grid[-1], min(flat) < flat[-1])

# The corollary at K = 2816, ratio 160, Y = 555, B = 8.4e-4, J = 2^60, p_0 = 1/2 (floating point).
K, G, Y, B, J = 2816, 160, 555, 8.4e-4, 2.0 ** 60
chi, alpha = B * B / (4 * K), G / (1 + G)
tail = (-B * B / (4 * chi) + chi * Y * Y) / math.log(2) + K / 2                     # log2 of tail
slack = math.log2(J) + tail + math.log2(1 + 2 * (J * (B * B / (2 * alpha * chi) + 1) + K + 2))
left = math.exp(-K * chi * chi / 2) * J / 2 * chi / (1 + chi) * alpha ** 6
report("the premises of the figure", B <= 9 * 0.05226 / Y and chi * math.sqrt(K) <= 1 / 300 and slack < -2500, 8.5e-4 > 9 * 0.05226 / Y,
       f"capacity {math.log2(1 + G) / 2:.2f} signs, log2 of the slack under {math.ceil(slack)}")
report("four signs leave over 2.9 nats", left * 2 ** -23.5 > 2.9, left * 2 ** -18 / 4 ** 6 < 2.9, f"{left * 2 ** -23.5:.3f}")
most = J * chi / (1 + chi) * alpha ** 6
first, second = most * 2 ** -18, most * 2 ** -23.5
report("N attempts on a seed, under 1.004 from N = 265 and N = 6", max(first / 265, second / 6) < 1.004, min(first / 264, second / 5) > 1.004,
       f"at most {math.ceil(10 * first) / 10} / N and {math.ceil(10 * second) / 10} / N; 265 K is 2^{math.log2(265 * K):.1f}")
count = lambda d: d * math.log(1 + G) / 2 - math.log(2)    # the bound of Theorem 2 on squares, over kappa m
report("from d = 0.28 on the count is the largest bound, and below the first is under 0.13 / N", count(0.28) > 2 ** -18 and first * 0.28 ** 6 < 0.13,
       count(0.27) < 0, f"{first * 0.28 ** 6:.4f} / N")


def reach(each, t):
    """An upper and a lower bound on the best that any delta, xi and d up to 1 / each give, times J kappa alpha^6.
    The first heavy bound grows with delta d. The bound for 6-cycles decreases in delta d, delta, xi and 1 / d, and xi is least here."""
    low = branches(1 / Fr(each), t ** 3, t ** 4)[2]
    return most * max(float(low[0]) / alpha ** 2, float(low[4])), most * float(min(low))


six, ten, less = reach(6, Fr(57, 100))[0] / 2, 2.9 * reach(10, Fr(143, 250))[0], reach(Fr(11, 2), Fr(71, 125))[1] / 2
report("no delta and xi reach six signs at p_0 = 1/2, or ten at any p_0 and chi", max(six, ten) < 1.004 and 2 * (1 + chi) / math.log(2) < 2.9,
       less > 1.004, f"at most {math.ceil(100 * six) / 100} and {math.ceil(100 * ten) / 100}; 5.5 signs give {less:.2f}")


def cycles(i, m):
    for vs in itertools.permutations(range(m), i):
        if vs[0] == min(vs) and vs[1] < vs[-1]:
            yield vs


def overlaps(i, m):
    """Each cycle of i edges on m vertices that meets the cycle 0, 1, ..., i - 1 in 1 to i - 1 edges: common edges and new paths."""
    ring = {frozenset((a, (a + 1) % i)) for a in range(i)}
    for vs in cycles(i, m):
        old = [frozenset((vs[a], vs[(a + 1) % i])) in ring for a in range(i)]
        if 0 < sum(old) < i:
            start = next(a for a in range(i) if old[a - 1] and not old[a])
            walk = [(vs[(start + a) % i], vs[(start + a + 1) % i], old[(start + a) % i]) for a in range(i)]
            runs = [(flag, list(g)) for flag, g in itertools.groupby(walk, key=lambda e: e[2])]
            yield (frozenset(frozenset(e[:2]) for e in walk if e[2]),
                   frozenset((frozenset((g[0][0], g[-1][1])), len(g)) for flag, g in runs if not flag),
                   [e[:2] for e in walk if not e[2]])


def patterns(i, m):
    return Counter((len(old), sum(n == 1 for _, n in new), sum(n > 1 for _, n in new)) for old, new in {x[:2] for x in overlaps(i, m)})


report("patterns of two cycles, from all cycles on 2i - 2 vertices", all(patterns(i, 2 * i - 2) == PATTERNS[i] for i in PATTERNS),
       all(patterns(i, i) != PATTERNS[i] for i in PATTERNS), f"{sum(sum(v.values()) for v in PATTERNS.values())} patterns")


# Part 2: the steps, on small cases.

def signs(n):
    return np.array(list(itertools.product((1.0, -1.0), repeat=n)))


def one_pass(m, edges, w, alpha, chi, test):
    """One coordinate. Gives the mean weight, the divergence of the total, and the bound of Lemma 1 over kappa."""
    w = np.array(w, float) / np.linalg.norm(w)
    y = np.linspace(-12, 12, 2401)
    gauss = lambda t, v: np.exp(-t * t / (2 * v)) / math.sqrt(2 * math.pi * v)
    eps, phi, v = signs(m), gauss(y, 1.0) * (y[1] - y[0]), gauss(y, 1 + chi) / gauss(y, 1.0)
    n, sums = test[0] + len(test[1]), np.zeros(6)
    for s in signs(len(edges)):
        x = math.sqrt(alpha) * sum(s[k] * w[k] * eps[:, a] * eps[:, b] for k, (a, b) in enumerate(edges))
        f = gauss(y[:, None] - x, 1 - alpha).mean(axis=1) / gauss(y, 1.0)
        z = np.sum(phi * f * v)
        psi = np.prod(s[test[1]]) * hermeval(y, [0] * test[0] + [1]) / math.sqrt(fac(test[0]))
        psi = psi ** test[2]
        sums += [z, np.sum(phi * f * v * np.log(np.maximum(f / z, 1e-300))), np.sum(phi * f * psi), z * np.sum(phi * psi),
                 np.sum(phi * f * psi ** 2), np.sum(phi * psi ** 2)]
    z, kl, e1, e0, q1, q0 = sums / 2 ** len(edges)
    return z, kl / z, (e1 - e0) ** 2 / (2 * float(loss(n * test[2])) * (q1 + q0))


GRAPHS = [(2, [(0, 1)], [1], []), (3, [(0, 1), (1, 2), (0, 2)], [1, 1, 1], [0, 1, 2]),
          (4, [(0, 1), (1, 2), (2, 3), (0, 3)], [1, 2, 1, 1], [0, 1, 2, 3]),
          (4, [(0, 1), (1, 2), (2, 3), (0, 3), (0, 2), (1, 3)], [1, 2, 1, 1, 3, 1], [0, 1, 4])]
runs = [one_pass(m, e, w, alpha, 1 / 300, test) for m, e, w, ring in GRAPHS for alpha in (0.2, 0.5, 0.85)
        for test in [(4, [], 1), (4, [], 2)] + ([(len(ring), ring, 1)] if ring else [])]
report("Lemma 1, 33 cases", all(z <= 1 + 1e-12 and kl >= b for z, kl, b in runs), any(kl < 3 * b for _, kl, b in runs),
       f"least ratio of the divergence to the bound {min(kl / b for _, kl, b in runs):.2f}")


def form(w, edges):
    """Coefficients of a1^k a2^(i - k) in the product of the <a, W_e>."""
    c = np.ones(1)
    for e in edges:
        c = np.convolve(c, w[::-1, e])
    return c


def hermite(c, y):
    i = len(c) - 1
    return sum(c[k] * hermeval(y[..., 0], [0] * k + [1]) * hermeval(y[..., 1], [0] * (i - k) + [1]) for k in range(i + 1))


def per(c):
    return sum(c[k] ** 2 * fac(k) * fac(len(c) - 1 - k) for k in range(len(c)))


def columns(n, flat):
    w = np.linalg.qr(rng.normal(size=(n, 2)))[0].T
    if flat:                                               # all weight but one column on the first axis
        w = np.zeros((2, n))
        w[0, :-1], w[1, -1] = rng.uniform(0.8, 1.2, n - 1), 1
        w[0] /= np.linalg.norm(w[0])
    return w, np.sum((w.T @ w) ** 4) ** 0.25


# The transform: each part has at most the norm that T4 gives, and none lies below the size of the set.
top, below = Counter(), 0
for trial in range(12):
    w, h = columns(9, False)
    s = signs(9)
    y = s @ w.T
    for o in (0, 2, 4, 6):
        for j in range(13):
            c = [np.mean(np.prod(s[:, :o], axis=1) * hermite(np.eye(j + 1)[k], y)) / (fac(k) * fac(j - k)) for k in range(j + 1)]
            norm = math.sqrt(per(c) / fac(j))
            if j < o or (j - o) % 2 or XI[o][(j - o) // 2] == 0:
                below = max(below, norm)
            else:
                cover = math.sqrt(per(form(w, range(o))) / fac(o)) * float(XI[o][(j - o) // 2]) * h ** ((j - o) // 2)
                top[j - o] = max(top[j - o], norm / cover)
report("the parts of the transform, 12 matrices", max(top.values()) <= 1 + 1e-9 and below < 1e-9, min(top[2], top[4]) > 0.5,
       "largest ratios to the bound, 0 to 12 degrees over the lowest: " + ", ".join(f"{top[j]:.2f}" for j in range(0, 13, 2)))

# Means and pairs, for sets of i of 13 edges in two coordinates.
nodes, weights = hermegauss(7)
noise, weights = np.array(list(itertools.product(nodes, nodes))), np.outer(weights, weights).ravel() / weights.sum() ** 2
worst, off, heavy = Counter(), 0, []
for flat in (False, True):
    w, h = columns(13, flat)
    s, alpha, g = signs(13), 0.95, np.sum(w * w, axis=0)
    y = math.sqrt(alpha) * (s @ w.T)[:, None, :] + math.sqrt(1 - alpha) * noise[None, :, :]
    mean = lambda f, e: float(np.mean(np.prod(s[:, sorted(e)], axis=1) * (f @ weights)))
    fourth = sum(form(w, [e] * 4) for e in range(13))
    heavy.append(-mean(hermite(fourth, y), []) / (math.sqrt(24) * h * h) / (alpha * h) ** 2)
    for i in PATTERNS:
        one = form(w, range(i))
        off = max(off, abs(mean(hermite(one, y), range(i)) / per(one) / alpha ** (i / 2) - 1))
        for l in range(i + 1):
            other = list(range(i - l, 2 * i - l))
            two = form(w, other)
            got = abs(mean(hermite(one, y) * hermite(two, y), set(range(i)) ^ set(other)))
            cap = per(one) * per(two) * float(pair(i, l, Fr(h))) / np.prod(g[i - l:i])
            worst[i, l] = max(worst[i, l], got / cap)
report("the two means", off < 1e-9 and all(abs(x - 6 ** -0.5) < 1e-9 for x in heavy), all(x < 2 ** -0.5 for x in heavy))
report("the bound on pairs, 32 cases", max(worst.values()) <= 1, max(worst.values()) > 0.5, f"largest ratio {max(worst.values()):.2f}")

# Walks on random weights, after the deletion of light vertices.
gap, ends = 9, 0
for trial in range(30):
    m = int(rng.integers(4, 9))
    g = np.triu(rng.exponential(size=(m, m)) ** rng.integers(1, 4) * (rng.random((m, m)) < 0.8), 1)
    g = g + g.T
    d = g.sum() / (2 * m)
    while (low := [a for a in range(m) if 0 < g[a].sum() < d]):
        g[low[0]] = g[:, low[0]] = 0
    keep = g.sum(axis=1) > 0
    g = g[keep][:, keep]
    xi, n = (np.sum(g ** 4) / 2 / d ** 4) ** (1 / 3), len(g)
    g = g / np.sqrt(np.outer(g.sum(axis=1), g.sum(axis=1)))
    c = {i: sum(np.prod([g[v[a], v[(a + 1) % i]] for a in range(i)]) for v in cycles(i, n)) for i in PATTERNS}
    top = max(np.diag(g @ g))                              # the sharper value max X_a, which is at most xi
    trace, rest = np.trace(np.linalg.matrix_power(g, 6)), 6 * np.sum(np.diag(g @ g) ** 3)
    gap = min(gap, 12 * c[6] + 72 * top * c[4] + 18 * top * c[3] + rest - trace, xi - top, 12 * xi ** 3 - rest)
    ends = max(ends, max(np.triu(np.linalg.matrix_power(g, j), 1).max() / top for j in range(2, 6)))
m = 1000                                                   # a clique with equal weights, by formulas
c = {i: math.perm(m, i) / (2 * i) / (m - 1) ** i for i in PATTERNS}
xi = (comb(m, 2) * (2 / (m - 1)) ** 4) ** (1 / 3)
clique = [k * c[6] + 72 * xi * c[4] + 18 * xi * c[3] + 12 * xi ** 3 for k in (12, 6)]
report("closed walks, 30 graphs and a clique of 1,000", gap >= -1e-12 and clique[0] >= 1, clique[1] < 1, f"with 6 for 12 the clique gives {clique[1]:.2f}")
report("walks between two fixed ends", ends <= 1 + 1e-12, ends > 0.5, f"largest ratio {ends:.2f}")

# The cycles that overlap a fixed one, on 10 vertices with near-equal weights.
g = np.triu(rng.uniform(0.9, 1.1, (10, 10)), 1)
g = g + g.T
g = g / np.sqrt(np.outer(g.sum(axis=1), g.sum(axis=1)))
delta, xi, share = g.max(), max(np.diag(g @ g)), []
for i in PATTERNS:
    got = Counter()
    for old, _, new in overlaps(i, 10):
        got[len(old)] += np.prod([g[e] for e in new])
    share += [got[l] / sum(n * delta ** a * xi ** b for (k, a, b), n in PATTERNS[i].items() if k == l) for l in got]
report("the weight of overlapping cycles", max(share) <= 1, max(share) > 0.5, f"largest ratio {max(share):.2f}")


def spread(w):
    """A pass reads edges 0 to 2 of a clique on four signs, and a failed attempt has the row w. Its weight, summed over the other public signs."""
    edges, x2 = list(itertools.combinations(range(4), 2)), 1 + 0.8             # alpha = 0.8, chi = 1, p_0 = 1/4
    got = [np.mean([1 - math.exp(0.8 * sum(w[k] * s[k] * eps[a] * eps[b] for k, (a, b) in enumerate(edges)) ** 2 / (2 * x2)) / (4 * math.sqrt(x2))
                    for rest in signs(3) for s in [np.concatenate((seen, rest))]]) for eps in signs(4) for seen in signs(3)]
    return max(got) / min(got) - 1


own, shared = spread(np.array([0, 0, 0, 1, 1, 2]) / 6 ** 0.5), spread(np.array([1, -1, 0, 1, 1, 2]) / 8 ** 0.5)
report("a failure on edges of its own sums out to a constant", own < 1e-12, shared > 0.01, f"with two shared edges it moves by {100 * shared:.0f}%")
