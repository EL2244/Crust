"""What a key on small groups keeps under counts (proofs/glaze-set-counts.md: Table 1, the text under Table 2, and the rule on the size of a set and limit 1 in section 5).

Run: python3 set_counts_key.py
1. The least factor found, by the count of a set. Control: with no count it returns the exact factors, and under a total count a linear program.
2. Whole matrices: a coalition of T - 1 holds its copies and, for each set, the key less the honest rests under the noise that a full count leaves.
3. Lost counts on row 4, and sets of 18 or of all 25 that sign on the weights for 17.
"""
from scipy.optimize import linprog

from _set_counts_rows import *

ok = True
print("1. The factor at r_S = 0.001, 1.4, 23, 360, 1,440 and 5,760")
for t, n in ((13, 19), (17, 25), (23, 34)):
    for h in (1, 2, 3, 4, n - t + 1):
        x = [search(t, n, h, 1e-12, r, 99, None, 800)[0] for r in (1e-3, 1.4, 23.0, 360.0, 1440.0, 5760.0)]
        ok = ok and (h > 4 or abs(x[0] * (1 - SPARE) / Key(t, n, h, min(h, 3)).variance(t) - 1) < 0.005)
        print("  %d of %d, h %d:" % (t, n, h), ", ".join("%.2f" % y for y in x), flush=True)
for t, n, h in ((7, 10, 4), (17, 25, 3)):  # copies for one signer each: the cost is a sum of absolute values
    m, key = n - t + 1, Bare(t, n, h, 1)
    cols = np.array([np.array(col) / sqrt(c * C(m, p[0]) * key.omega[p[0]]) for p, c, col in key.terms(t)[1]]).T
    goal, both = 1 / np.arange(1, m + 1), np.hstack([cols, -cols])
    least = lambda u: linprog(np.ones(2 * m), A_ub=np.vstack([both, -both]), b_ub=np.concatenate([goal + u, u - goal])).fun
    for r in (0.02, 0.1, 0.3):
        a, b = search(t, n, h, r, 1e-9, 99, 1)[0], min(least(u) ** 2 / (1 - SPARE - u * u / r) for u in np.linspace(0, sqrt(r) * 0.98, 300))
        ok = ok and abs(a / b - 1) < 0.01
        print("  total count, %d of %d, h %d, r %g: search %.3f, linear program %.3f, the printed rule (1 - r) F %.3f" % (t, n, h, r, a, b, least(0) ** 2 * (1 - r) / (1 - SPARE)))
print("  under a total count, all groups, r = 0, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5:", "; ".join(
    "%d of %d %s" % (t, n, ", ".join("%.2f" % search(t, n, n - t + 1, r, 1e-9, 99, n - t + 1)[0] for r in (1e-9, 0.02, 0.05, 0.1, 0.2, 0.3, 0.5))) for t, n in ((7, 10), (13, 19), (17, 25))))


made, done = {}, set()


def kept(key, rs, sizes=None, weights=None, fold=False, rho=1.0):
    """The variance of one coefficient of the key, for honest parties 0 .. m - 1. With fold, sets with the same honest signers are taken together."""
    t, n, m = key.t, key.n, key.m
    draws = [(z, x) for g in key.alpha for z in combinations(range(m if fold else n), g) for x in windows(z, key.h) if max(x) < m]
    place, var = {p: i for i, p in enumerate(draws)}, np.array([float(key.alpha[len(z)]) for z, _ in draws] + [W * m / rho ** 2])
    s, total = np.array([len(z) == 1 for z, _ in draws] + [m]) / m, np.diag(1 / var)
    for size, noise in sizes or ((t, rs),):
        assert size >= t  # in a smaller set the factor on the key is not 1
        w = weights or key.weights(size)
        sets = ([(y + tuple(range(m, m + size - len(y))), C(t - 1, size - len(y))) for g in range(1, m + 1) for y in combinations(range(m), g) if C(t - 1, size - g)] if fold
                else [(y, 1) for y in combinations(range(n), size) if y[0] < m])
        name = id(key), size, weights is None
        rows = made.setdefault(name, np.tile(s, (len(sets), 1)))
        for row, (y, _) in zip(rows, sets) if name not in done else ():
            for i in (i for i in y if i < m):
                for p, x in key.rest(i, y, w).items():
                    if p in place:
                        row[place[p]] -= float(x)
        done.add(name)
        total += (rows.T / np.array([sum(i < m for i in y) * noise / c for y, c in sets])) @ rows
    return float(s @ np.linalg.solve(total, s))


print("2. T of N, h, r_S | factor | variance kept | controls: four times the count; no count")
small = [(Counted(t, n, h, *freeze(t, n, h, rs, top)), rs, False, 1.0) for t, n, h, rs, top in ((5, 9, 2, 6.0, 3), (6, 10, 3, 6.0, 3), (7, 12, 2, 20.0, 2))]
ratio = lambda e: float(e.key.leak()[0] / max(y for _, y in budget(e)))
width = lambda e: e.line.row.widths[max(range(2), key=lambda j: budget(e)[j][1])] / 1000  # of the worse part
for key, rs, fold, rho in small + [(e.key, ratio(e), True, width(e)) for e in (ROWS[1], ROWS[3], ROWS[5], ROWS[9])]:
    x = [kept(key, rs / y, fold=fold, rho=rho) for y in (1, 4, 1e7)]
    ok = ok and x[0] >= 1 > x[1] > 100 * x[2]
    print("  %d of %d, %d, %.0f | %.3f | %.3f | %.3f; %.4f" % (key.t, key.n, key.h, rs, key.variance(key.t), *x), flush=True)
e = ROWS[3]
key, rs = e.key, ratio(e)
print("3. Row 4. The deviation kept after 2, 4, 16 and 256 lives of all counts: %s" % ", ".join("%.2f" % sqrt(kept(key, rs / x, fold=True, rho=width(e))) for x in (2, 4, 16, 256)))
print("   pools on one set with one honest signer until the bound on the deviation halves: %.0f" % (3 * rs / (1 - float(key.leak()[1][0])) ** 2))
x = kept(key, rs, [(17, rs), (18, rs)], key.weights(17), True, width(e)), kept(key, rs, [(17, rs), (25, 1e-7)], key.weights(17), True, width(e))
ok = ok and max(x) < 1
print("   variance kept if sets of 18 also sign on these weights, one pool each: %.3f; all 25 with no count: %.3f" % x)
print("all checks and controls hold" if ok else "FAILED")
