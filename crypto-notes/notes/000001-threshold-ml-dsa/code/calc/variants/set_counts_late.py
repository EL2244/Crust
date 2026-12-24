"""A key check when a set first meets, on the lasting key on small groups (ideas/test-hidden/glaze-pooled-keys.md).

Run: python3 set_counts_late.py
classes() bounds the correlations of pairs of honest rests. The cap of the check at a chance per rest comes from a convolution bound on mean + r sd of 128 gamma sums.
Controls: the bound on correlations is met by two pairs of rests and fails if halved, and the convolution bound lies above an estimate by splitting on the check with its cut.
"""
from math import log2

from scipy.stats import gamma

from _block_keys_model import *
from _group_keys import KEYS, C, gcd

TOP, STEP = 30.0, 0.004


def tail(shape, load, cap, r, grid=0.03, mu=1.06):
    x = np.arange(0, TOP + STEP / 2, STEP)
    cells = lambda n, s: np.where(gamma.sf(x, n, scale=s)[:-1] < 0.5, -np.diff(gamma.sf(x, n, scale=s)), np.diff(gamma.cdf(x, n, scale=s)))
    mass, out = cells(shape[0], load[0] / shape[0]), 0
    for n, l in zip(shape[1:], load[1:]):
        mass = np.convolve(mass, cells(n, l / n))[:len(x) - 1]
    beyond = gamma.sf(TOP - 3 * STEP, sum(shape), scale=max(l / n for n, l in zip(shape, load)))
    for a in np.arange(0.35, 1.3, 0.1):
        f, base = (lambda y: y + r * (y - mu) ** 2 / (2 * a)), mu - a / (2 * r)
        size = int(128 * (cap - r * a / 2 - base) / grid) + 1
        if size > 1:
            one = np.bincount(np.minimum(np.ceil((np.maximum(f(x[:-1]), f(x[:-1] + len(shape) * STEP)) - base) / grid).astype(int), size - 1), mass, size)
            one[-1] += beyond
            for _ in range(7):
                w = np.convolve(one, one)
                one = w[:size].copy()
                one[-1] += w[size:].sum()
            out = min(out, log2(max(one[-1], 1e-320)))
    return out


def classes(key):
    """(log2 of a count, a bound on the correlation) for pairs of honest rests: of two parties, and of one party on two sets."""
    t, n, m, h, k, whole = key.t, key.n, key.m, key.h, key.n - key.t, key.variance(key.t)
    w, al = {p: float(x) for p, x in key.weights(t).items()}, {z: float(x) for z, x in key.alpha.items()}
    far, g = (lambda z: w[z, 1] ** 2 * al[z] * key.kappa[z]), (lambda z, j: abs(w.get((z, j), 0)))
    two, one = [], []
    for u, v, a in np.ndindex(2, 2, k + 1):  # u, v: whether each party is absent from the other's set; a: absent from both
        if count := C(n - 2, k - u) * C(k - u, a) * C(n - 2 - k + u, k - v - a):
            cov = g(2, 2 - u) * g(2, 2 - v) * al[2] + al[3] * (a * g(3, 2 - u) * g(3, 2 - v) + (k - u - a) * g(3, 2 - u) * g(3, 3 - v) + (k - v - a) * g(3, 3 - u) * g(3, 2 - v)
                                                               + (n - 2 - 2 * k + u + v + a) * g(3, 3 - u) * g(3, 3 - v))
            cov += u * v * sum(far(z) * (1 if z <= h or gcd(z, h) > 1 else (h - 1) / h) * C(a, z - 2) for z in range(4, m + 1))
            two.append((log2(C(m, 2) * count), cov / whole))
    for a in range(k):
        if count := C(n - 1, k) * C(k, a) * C(n - 1 - k, k - a):
            kinds = ((a, 0, 0), (k - a, 0, 1), (k - a, 1, 0), (n - 1 - 2 * k + a, 1, 1))
            cov = g(1, 1) ** 2 * al[1] + sum(c * g(2, 1 + x) * g(2, 1 + y) for c, x, y in kinds) * al[2] + sum(far(z) * C(a, z - 1) for z in range(4, m + 1))
            cov += al[3] * sum((C(c, 2) if i == j else c * d) * g(3, 1 + x + x2) * g(3, 1 + y + y2) for i, (c, x, y) in enumerate(kinds) for j, (d, x2, y2) in enumerate(kinds) if i <= j)
            one.append((log2(m * count / 2), cov / whole))
    return two, one


def exact(key, i, idle, j, other):
    w = key.weights(key.t)
    x, y = (key.rest(a, [p for p in range(key.n) if p not in b], w) for a, b in ((i, idle), (j, other)))
    return float(sum(x[p] * y[p] * key.alpha[len(p[0])] for p in x if p in y)) / key.variance(key.t)


key, rest = KEYS[17, 25, 4], list(range(2, 9))
(a, b), (two, one) = (exact(key, 0, [1] + rest, 1, [0] + rest), exact(key, 0, [1] + rest, 0, [9] + rest)), (max(r for _, r in x) for x in classes(key))
ok = two / 2 < a <= two + 1e-9 and one / 2 < b <= one + 1e-9
print("correlations of two pairs of rests at 17 of 25, h = 4: %.3f and %.3f; bounds %.3f and %.3f" % (a, b, two, one))
grid, bound = np.arange(1.5, 2.41, 0.05), {}
for t, n, h in ((17, 25, 3), (23, 34, 4)):
    key = KEYS[t, n, h]
    var, rests = key.variance(t), n * C(n - 1, t - 1)
    line = cheapest(gr.F87, gr.NARROW, t, n, t, var, rests, True, True)
    v, shape = variances(line)
    w = [256 * x * r * r / float(y) for x, r, y in zip(shape, (1, 0.663, 0.663), v)]
    bound[t] = np.array([-tail(shape, [x / sum(w) for x in w], c, 54.9 / 60) for c in grid])
    levels = [x * (1 - float(line.row.omega2)) / 1.005 / (60 * var * sum(w)) for x, _ in Check(line, [var, var]).ladder(1, 1500, 10, 1e9, 2.0 ** -85)]
    seen = [(round((j + 1) * log2(10)), levels[j], float(np.interp((j + 1) * log2(10), bound[t], grid))) for j in (8, 17, 23)]
    ok = ok and all(x < y < x + 0.07 for _, x, y in seen)
    print("%d of %d: bits, the cap by splitting on the check, and by the bound:" % (t, n), ", ".join("%d %.2f %.2f" % x for x in seen))
print("all checks and controls hold" if ok else "FAILED")
