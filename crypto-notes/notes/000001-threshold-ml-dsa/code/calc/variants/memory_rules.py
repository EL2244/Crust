"""The bounds of proofs/lower-bounds/memory-rules.md: least factors with certificates, and the count that ends a counted key with no marks. The prices are in memory_rules_prices.py and memory_rules_doors.py.
Run: python3 memory_rules.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)
Controls return printed figures, and two controls must fail."""
import _glaze_counted as gc
import _glaze_sized as gs
from _memory_rules import *
from math import exp, log2

ok, T, N, M, Q, SETS = True, 17, 25, 9, 2.0 ** 44, C(25, 17)


def check(good, text):
    global ok
    ok = ok and bool(good)
    print(("ok    " if good else "FAIL  ") + text, flush=True)


down, CELL = (lambda x: int(1000 * float(x) + 1e-9) / 1000), 4092 ** 2 / 12  # a coalition sees cells of the image only
print("1. The least factor if each set has the count r_S: all sharings | groups of 1, 2, 3, m (lower values, rounded down; the upper ones agree within 0.1%)")
PRINTED = {(13, 19): (2.05, (7.07, 3.90, 2.97, 2.26), (2.68, 1.63, 1.32, 1.30)), (17, 25): (2.21, (9.09, 4.91, 3.63, 2.42), (4.53, 2.56, 1.98, 1.65))}
for (t, n), (b1, none, mid) in PRINTED.items():
    for rs in (1e-6, 1.4, 23, 360, 1440):
        x = [every(t, n, even(t, n, rs))] + [seeds(t, n, h, even(t, n, rs)) for h in (1, 2, 3, n - t + 1)]
        near = lambda table: all(0.98 < y[1] / z <= 1.001 for y, z in zip(x[1:], table))
        check(all(0 <= y[0] / y[1] - 1 < 1e-3 for y in x) and (rs != 1e-6 or abs(x[0][1] - b1) < 0.005 and near(none)) and (rs != 23 or near(mid)), "%d of %d, r_S %g: %.3f | %s" % (t, n, rs, down(x[0][1]), ", ".join("%.3f" % down(y[1]) for y in x[1:])))
g = every(T, N, even(T, N, 1e-6))[3]
wider = [seeds(T, N, M, even(T, N, rs), M) for rs in (1e-6, 1.4, 23, 360)]
check(all(y[0] < z for y, z in zip(wider, (2.397, 2.241, 1.635, 1.032))), "control: where sets of all sizes serve several signers, groups of 9 go under these values: %s" % ", ".join("%.3f" % y[0] for y in wider))
check(value([Fr(1.02 * x) for x in g], even(T, N, 1e-6)) > 2.22, "control: a dual vector that is 2%% too long passes the true value; the dual vector at no count is %s" % ", ".join("%.4f" % x for x in g))


def grams(key, rho, inner=False):
    """Precisions of the hidden draws, the key as a form on them, and for each level the sum of the squared misses over its sets of honest signers. The attacker runs all choices of
    its own members alike, so hidden copies of sets that hold corrupt parties enter through one sum for each window and size. With inner, it is given these copies."""
    t, m, w = key.t, key.m, key.weights(key.t)
    fold = lambda z, x: ((z, x), 1) if z[-1] < m else ((tuple(i if i < m else m for i in z), x), C(t - 1, sum(i >= m for i in z)))
    rests = {y: [fold(*p) + (float(v),) for i in y for p, v in key.rest(i, y + tuple(range(m, m + t - a)), w).items() if p[not inner][-1] < m] for a in range(1, m + 1) for y in combinations(range(m), a)}
    draws = {((i,), (i,)): 1 for i in range(m)} | {p: c for x in rests.values() for p, c, _ in x}
    place, s = {p: i for i, p in enumerate(draws)}, np.array([len(z) == 1 for z, _ in draws] + [m]) / m
    out = np.zeros((m, len(s), len(s)))
    for y, x in rests.items():
        row = s.copy()
        for p, c, v in x:
            row[place[p]] -= v / c
        out[len(y) - 1] += np.outer(row, row) / C(m, len(y))
    return np.diag(1 / np.array([c * float(key.alpha[len(z)]) for (z, _), c in draws.items()] + [W * m / rho ** 2])), s, out


def left(parts, looks, split=None):
    """The variance of a coefficient over rho^2 after looks units of precision for each honest party, at a given split over levels or the best that a search finds."""
    prior, s, out = parts
    t = np.arange(1.0, len(out) + 1)
    turns, split = (1, split) if split is not None else (30, np.ones(len(t)) / len(t))
    for _ in range(turns):
        u = np.linalg.solve(prior + np.tensordot(split * len(t) * looks / t ** 2, out, 1), s)
        pull = np.maximum(np.einsum("i,gij,j->g", u, out, u), 1e-300) / t ** 2
        split = split * np.sqrt(pull / (split @ pull))
        split /= split.sum()
    return float(s @ u)


print("2. Counted rows with no marks, second part: log2 attempts of each party until the deviation is rho / 2; until it is 1/12 | lives of all marks until it is 1/12 | the deviation that lone sets alone leave")
for r in (x for x in gc.ROWS if x.no in (171, 173, 174, 176, 181, 182, 185)):
    w, t = r.rho[1] / 1000, levels(r.t, r.n)
    parts, d = grams(r.keys[1], w), r.k / (1 - (1 - (1 - exp(-3.5)) / exp(r.level / 1000)) ** r.k)
    unit, goal, spread = r.fmt.tau * w * w / (float(r.variances[1]) + CELL) / d, (1 / 12 / w) ** 2, t * sets_with(r.t, r.n) / (t * sets_with(r.t, r.n)).sum()
    reach = lambda x, split=None: gs.least(100, 600, lambda y: left(parts, 2.0 ** (y / 10) * unit, split) <= x) / 10
    lone, whole = left(parts, Q * unit, (t == 1) * 1.0), reach(goal)
    check(whole < 44 and lone > goal, "row %d %s: %.1f; %.1f | 2^%.1f | %.2f" % (r.no, r.name, reach(0.25), whole, reach(goal, spread) - log2(r.blocks * r.k * C(r.n - 1, r.t - 1)), sqrt(lone)))
x = left(grams(KEYS[17, 25, 3], 1.475, True), 1e5)
check(x > 0.99, "control: on the triples with no count, looks at 2^44 attempts leave %.3f of the variance" % x)
print("3. Failed column tests under a credit, nine digits of 11 bits: log2 of the chance of a pass after F refusals: %s; attempts that a refusal must cost for F = 16 at 2^44: 2^40"
      % ", ".join("F = %d: %.0f" % (f, log2(C(f - 1 + 9, 9)) - 99) for f in (1, 16, 1024)))
print("all checks and controls hold" if ok else "FAILED")
raise SystemExit(0 if ok else 1)
