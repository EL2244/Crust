"""Numeric checks of the bound on squares in one dimension, of the cases outside its class, and of the quadratic lemmas.

Run: python3 squares-checks.py

Each check is printed with a control, a changed constant or hypothesis under which it must fail.
Nonce plus noise has variance 1: the nonce has a = G / (1 + G), the noise b = 1 - a, and the rescaled shift has variance h.
"""
import itertools
import math
from collections import Counter

import numpy as np
from numpy.polynomial.hermite_e import hermegauss, hermeval

LN2 = math.log(2)
rng = np.random.default_rng(5)


def report(name, holds, control_fails, text=""):
    print(f"{'pass' if holds and control_fails else 'FAIL'} {name}: {text}".rstrip(": "))
    assert holds, name
    assert control_fails, name + " (the control did not fail)"


def bound(g, h, m):
    return h / (1 + h) * (math.log(1 + g) / 2 - m * LN2)


def leak(points, probs, g, h, label=None, tilt=None, nz=4001, nu=48):
    """The least divergence of (shift, shown value, response) on a pass from a product, by quadrature."""
    a = g / (1 + g)
    xs, ws = hermegauss(nu)
    ws, us = ws / ws.sum(), xs * math.sqrt(h)
    span = max(abs(points)) * 1.2 + 9
    z = np.linspace(-span, span, nz)
    lab = np.zeros((len(points), nz), dtype=int) if label is None else label(z)
    cols = np.tile(np.arange(nz), (len(points), 1))

    def table(u):
        wt = probs * np.exp(-points * u - a * u * u / 2) * (1 if tilt is None else tilt(u))
        out = np.zeros((lab.max() + 1, nz))
        np.add.at(out, (lab, cols), wt[:, None] * np.exp(-(z[None, :] - points[:, None] - a * u) ** 2 / (2 * (1 - a))))
        return out

    tabs = [table(u) for u in us]
    marg = sum(w * t for w, t in zip(ws, tabs))
    total = 0.0
    for w, t in zip(ws, tabs):
        ok = (t > 1e-300) & (marg > 1e-300)
        total += w * np.sum(t[ok] * np.log(t[ok] / marg[ok]))
    return total / marg.sum()


def random_nonce(m, g):
    pts, pr = rng.normal(size=2 ** m), rng.dirichlet(np.ones(2 ** m))
    return pts * math.sqrt(g / (1 + g) / np.sum(pr * pts * pts)), pr


# One pass: the bound holds on random nonces, and fails with one sign fewer.
low, low_control = 9, 9
for _ in range(40):
    m, g, h = int(rng.integers(0, 3)), float(10 ** rng.uniform(-0.3, 2.3)), float(10 ** rng.uniform(-1.6, 0.3))
    v = leak(*random_nonce(m, g), g, h, nu=60)
    low, low_control = min(low, v - bound(g, h, m)), min(low_control, v - bound(g, h, max(m - 1, 0)))
report("one pass, 40 random nonces", low > 0, low_control < 0, f"least margin {low:.3f}; with m - 1 for m {low_control:.3f}")


# The last piece: the shares grow, so the last is at least the average. It is not always twice the average.
def shares(points, probs, g, k):
    a, h = g / (1 + g), 1 / k
    tot, z = 1 + h, np.linspace(-14, 14, 14001)
    beta, lam = tot * (1 - a) / (1 + h * a), tot / (1 + h * a)
    wt = probs * np.exp(h * points ** 2 / (2 * (1 + h * a)))
    wt, d = wt / wt.sum(), [0.0]
    for t in np.arange(1, k + 2) * h:
        var = t * (tot - t) / tot + beta * (t / tot) ** 2
        q = sum(w * np.exp(-(z - lam * p * t / tot) ** 2 / (2 * var)) for w, p in zip(wt, points)) / math.sqrt(2 * math.pi * var)
        ok = q > 1e-300
        d.append(np.sum(q[ok] * (np.log(q[ok]) + z[ok] ** 2 / (2 * t) + math.log(2 * math.pi * t) / 2)) * (z[1] - z[0]))
    return np.diff(d)


cases = [shares(*random_nonce(int(rng.integers(0, 3)), g), g, k) for g in (0.5, 3, 15) for k in (1, 4, 8) for _ in range(3)]
report("shares of the pieces grow, 27 cases", all(np.all(np.diff(s) > -1e-9) for s in cases),
       any(s[-1] < 2 * s.mean() for s in cases), f"least ratio of last to mean {min(s[-1] / s.mean() for s in cases):.2f}")

# The cap on the logarithm of the ratio of densities, for one candidate centre.
gap, gap_control = 9, 9
for _ in range(2000):
    g, h = float(10 ** rng.uniform(-1, 2)), float(10 ** rng.uniform(-2, 0))
    a, y, z, w = g / (1 + g), *(rng.normal(size=3) * [1, 1, math.sqrt(h)])
    b = 1 - a
    slope, var = y / b - a * z / b, h * b / (b + h * a)
    ratio = slope * w - a * w * w / (2 * b) - var * slope ** 2 / 2 + math.log(1 + h * g) / 2
    gap = min(gap, w * w / (2 * h) + math.log(1 + h * g) / 2 - ratio)
    gap_control = min(gap_control, w * w / (2 * h) - ratio)
report("cap on the ratio of densities, 2,000 cases", gap >= 0, gap_control < 0)


# Cases outside the class: each beats the bound, and the same case inside the class does not.
def lattice(n, width, a):
    k = np.arange(-n, n + 1)
    p = np.exp(-k * k / (2.0 * width ** 2))
    p /= p.sum()
    return k, p, math.sqrt(a / np.sum(p * k * k))


k, p, step = lattice(60, 20, 10 / 11)
v, w = leak(k * step, p, 10, 0.25, nz=6001), leak(np.array([-1, 1]) * math.sqrt(10 / 11), np.array([0.5, 0.5]), 10, 0.25)
report("the nonce is a free cell", v < bound(10, 0.25, 0), w > bound(10, 0.25, 1) > 0,
       f"{v:.4f} against {bound(10, 0.25, 0):.3f}; one sign {w:.3f} against {bound(10, 0.25, 1):.3f}")
k, p, step = lattice(120, 20, 7 / 8)
after = lambda z: np.abs(k[:, None] - np.round(7 / 8 * z / step).astype(int)[None, :])
before = lambda z: np.tile(np.abs(k)[:, None], (1, len(z)))
v, w = (leak(k * step, p, 7, 0.01, label=f, nz=8001, nu=24) for f in (after, before))
report("value opened after the response", v < bound(7, 0.01, 1), w > bound(7, 0.01, 1), f"{v:.4f} against {bound(7, 0.01, 1):.4f}; opened before it {w:.4f}")
k, p, step = lattice(40, 8, 15 / 16)
kk, ee, pp = np.repeat(k, 2), np.tile([1, -1], len(k)), np.repeat(p, 2) / 2
lab = lambda z: np.tile(((2 * kk - ee + 81) // 2)[:, None], (1, len(z)))
v = leak(kk * step, pp, 15, 0.0004, label=lab, tilt=lambda u: 1 - ee * math.tanh(2 * 15 / 16 * u / step), nz=6001, nu=24)
w = leak(kk * step, pp, 15, 0.0004, label=lab, nz=6001, nu=24)
report("test that reads a root", v < bound(15, 0.0004, 1), w > bound(15, 0.0004, 1), f"{v:.5f} against {bound(15, 0.0004, 1):.5f}; blind test {w:.5f}")
v, w = (leak(np.array([x]), np.array([1.0]), 1, 0.09) for x in (0.0, math.sqrt(0.5)))
report("nonce with no variance", v < bound(1, 0.09, 0), w > bound(1, 0.09, 0), f"{v:.4f} against {bound(1, 0.09, 0):.4f}; full variance {w:.4f}")


def most(prime, first, second, nonce):
    seen = {}
    for x, y in itertools.product(range(prime), repeat=2):
        seen.setdefault((first(x, y) % prime, second(x, y) % prime), set()).add(nonce(x, y) % prime)
    return max(map(len, seen.values()))


stale = most(11, lambda x, y: x + y * y, lambda x, y: y + x * x, lambda x, y: y)
report("stale mask, modulo 11, no square", stale == 4, most(11, lambda x, y: y, lambda x, y: x + y * y, lambda x, y: y) == 1, f"{stale} nonces")
root = most(5, lambda x, y: x - y * y, lambda x, y: x * x, lambda x, y: y)
report("a root that is a mask, modulo 5, one square", root > 2, most(5, lambda x, y: x - y, lambda x, y: y * y, lambda x, y: x) == 2, f"{root} nonces")
ring = sum(x * x % 15 == 1 for x in range(15))
report("a ring that is no field", ring == 4, sum(x * x % 13 == 1 for x in range(13)) == 2, f"{ring} roots of 1 modulo 15")


def constant_nonce(log_passes, b2, g, k=2816):
    """A bound on the loss of order 2 for a constant nonce, with p0 = exp(-B sqrt(K)) / 2 and the view at shift 0 as simulator."""
    b = math.sqrt(b2 * k)
    p0 = math.exp(-b) / 2
    return max(2.0 ** log_passes / p0 * math.log1p(p0 * math.expm1(t) ** 2 / (1 - p0) + p0 * math.exp(2 * t) * math.expm1(b2 * g))
               for t in (2 * b, -2 * b))


report("constant nonce, 2^38 passes, B^2 = 2^-53", max(constant_nonce(38, 2.0 ** -53, g) for g in (1, 6, 160, 2816)) <= 1,
       constant_nonce(41, 2.0 ** -53, 160) > 1, f"loss {constant_nonce(38, 2.0 ** -53, 160):.2f} at ratio 160")

# Quadratic nonces. Closed walks of length 6, sorted by multiplicities of edges and degrees of vertices.
count = Counter()
for walk in itertools.product(range(6), repeat=6):
    if all(walk[i] != walk[(i + 1) % 6] for i in range(6)):
        count[frozenset(Counter(frozenset((walk[i], walk[(i + 1) % 6])) for i in range(6)).items())] += 1
shapes = {}
for graph, c in count.items():
    degrees = Counter(v for e, _ in graph for v in e)
    shapes.setdefault((tuple(sorted(mu for _, mu in graph)), tuple(sorted(degrees.values()))), set()).add(c)
want = {((1,) * 6, (2,) * 6): 12, ((1,) * 6, (2, 2, 2, 2, 4)): 24, ((1, 1, 1, 1, 2), (1, 2, 2, 2, 3)): 12,
        ((1, 1, 1, 1, 2), (2, 2, 3, 3)): 36, ((1, 1, 1, 3), (2, 2, 2, 2)): 12, ((2, 2, 2), (1, 1, 2, 2)): 6,
        ((2, 2, 2), (1, 1, 1, 3)): 12, ((2, 2, 2), (2, 2, 2)): 24, ((2, 4), (1, 1, 2)): 6, ((6,), (1, 1)): 2}
report("counts of closed walks", shapes == {s: {c} for s, c in want.items()}, shapes != {s: {12} for s in want}, "ten shapes")
worst = 0
for _ in range(60):
    wts = {frozenset(e): x for e, x in zip(itertools.combinations(range(6), 2), rng.random(15) ** rng.integers(1, 9) * (rng.random(15) < rng.random()))}
    even = sum(c * math.prod(wts[e] ** mu for e, mu in graph) for graph, c in count.items() if all(mu % 2 == 0 for _, mu in graph))
    cubes = sum(sum(x * x for e, x in wts.items() if v in e) ** 3 for v in range(6))
    worst = max(worst, even / cubes if cubes else 0)
report("walks with no odd edge weigh at most 6 times the sum of cubes", worst <= 6, worst > 2, f"largest ratio {worst:.2f}")


def mass(nv, edges, w, xi, i):
    eps = np.array(list(itertools.product((1, -1), repeat=nv)))
    y = (np.array([eps[:, s] * eps[:, t] for s, t in edges]).T * xi) @ w.T
    total = 0.0
    for tup in itertools.combinations_with_replacement(range(w.shape[0]), i):
        c = Counter(tup)
        total += np.mean(np.prod([hermeval(y[:, e], [0] * mu + [1]) for e, mu in c.items()], axis=0)) ** 2 / math.prod(map(math.factorial, c.values()))
    return total


def even_sets(edges, g, i):
    return sum(np.prod(g[list(s)]) for s in itertools.combinations(range(len(edges)), i)
               if all(c % 2 == 0 for c in Counter(v for e in s for v in edges[e]).values()))


holds, fails, ratio = True, False, 1e9
for _ in range(12):
    nv = int(rng.integers(3, 6))
    pairs = list(itertools.combinations(range(nv), 2))
    edges = [pairs[i] for i in rng.choice(len(pairs), int(rng.integers(3, min(len(pairs), 7) + 1)), replace=False)]
    w = np.linalg.qr(rng.normal(size=(len(edges), int(rng.integers(1, 3)))))[0].T
    g = np.sum(w * w, axis=0)
    m4, m6 = (np.mean([mass(nv, edges, w, np.array(xi), i) for xi in itertools.product((1, -1), repeat=len(edges))]) for i in (4, 6))
    low4, low6, delta = even_sets(edges, g, 4) + np.sum(g ** 4) / 6, even_sets(edges, g, 6), w.shape[0] / nv
    holds &= m4 >= low4 - 1e-12 and m6 >= low6 - 1e-12
    fails |= m4 < even_sets(edges, g, 4) + np.sum(g ** 4) / 2
    ratio = min(ratio, (low4 + low6) / min(delta ** 6 / 24, delta ** 4 / 72))
report("masses from even sets, 12 graphs", holds, fails)
report("mass at degree 4 or 6", ratio >= 1, ratio < 1000, f"least ratio to the bound {ratio:.0f}")
forest = [(0, 1), (0, 2), (0, 3), (3, 4), (4, 5), (4, 6)]
cycle = [(0, 1), (1, 2), (2, 3), (0, 3)]
fm = {round(mass(7, forest, np.eye(6), np.array(xi), 4), 9) for xi in itertools.product((1, -1), repeat=6)}
cm = {round(mass(4, cycle, np.eye(4), np.array(xi), 4), 9) for xi in itertools.product((1, -1), repeat=4)}
report("a forest has mass K/6 at degree 4", fm == {1.0}, cm != {round(4 / 6, 9)})


def mass_leaks(g, h, i, factor):
    a = g / (1 + g)
    pts, (xs, ws) = np.array([-1.0, 1.0]) * math.sqrt(a), hermegauss(80)
    ws, t = ws / ws.sum(), h / (1 + a * h)
    mean, sd = pts * (1 - a * t), math.sqrt(1 - a + a * a * t)
    mm = lambda l: np.mean([np.sum(ws * hermeval(mu + sd * xs, [0] * l + [1])) for mu in mean]) ** 2 / math.factorial(l)
    total = sum(mm(l) for l in range(1, 2 * i + 1))
    return leak(pts, np.array([0.5, 0.5]), g, h, nu=60) >= factor * i * h * mm(i) / (4 * (1 + 3 ** (i - 1) * (1 + i * h) * math.sqrt(total)))


grid = list(itertools.product((0.05, 0.2, 1, 6), (0.01, 0.3), (2, 4)))
report("mass in the response leaks the shift, 16 cases", all(mass_leaks(*c, 1) for c in grid), not all(mass_leaks(*c, 4) for c in grid))
