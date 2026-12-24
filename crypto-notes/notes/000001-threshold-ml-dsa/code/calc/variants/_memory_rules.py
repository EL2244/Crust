"""Lower and upper values for the factor of a rest when releases may miss a part of the shift (proofs/lower-bounds/memory-rules.md).
A level t holds the sets with t honest signers. lam[t] is the precision of all looks on level t for a miss of 1, times rho^2.
Each solver returns the value of a choice of misses, the value of a dual certificate that is tested in rationals, the misses and the dual vector."""
from functools import cache
from math import isqrt

from _set_counts import *

floats = lambda q: np.array([[[float(x) for x in r] for r in g] for g in q])
form = lambda g, v: sum(a * x * b for a, r in zip(v, g) for x, b in zip(r, v))
above = lambda x: Fr(isqrt(ceil(x * 4 ** 60)) + 1, 2 ** 60)  # a rational over the root of x
value = lambda g, lam: float(sum(g) ** 2 - sum(x * x / Fr(y) for x, y in zip(g, lam))) if sum(g) > 0 else 0.0


@cache
def spaces(t, n):
    """For each eigenspace of the Johnson graph on sets of T - 1, the Gram matrix of the vectors b_t, times d_j / n_U. Sets are folded by their counts in i, in S less i and in the rest."""
    k, size = t - 1, (1, t - 1, n - t)
    kinds = [(a, b, k - a - b) for a in (0, 1) for b in range(t) if 0 <= k - a - b <= n - t]
    at, mass = {u: x for x, u in enumerate(kinds)}, [C(size[1], u[1]) * C(size[2], u[2]) for u in kinds]
    moves = [[(at[tuple(y - (g == p) + (g == q) for g, y in enumerate(u))], u[p] * (size[q] - u[q])) for p in range(3) for q in range(3) if u[p] and size[q] > u[q]] for u in kinds]
    values, out = [(k - j) * (n - k - j) - j for j in range(min(k, n - k) + 1)], []
    for j, own in enumerate(values):
        vs = []
        for x in range(1, min(t, n - t + 1) + 1):
            v = [Fr(u[0] == 0 and t - u[1] == x, x) for u in kinds]
            for other in values[:j] + values[j + 1:]:
                v = [(sum(c * v[y] for y, c in moves[z]) - other * v[z]) / (own - other) for z in range(len(kinds))]
            vs.append(v)
        out.append([[sum(w * a * b for w, a, b in zip(mass, u, v)) * Fr(C(n, j) - C(n, j - 1), C(n, k)) for v in vs] for u in vs])
    return out


def every(t, n, lam, turns=3000):
    """All linear Gaussian sharings. The norm sums the roots of v Q_j v, and the certificate takes a vector of length at most 1 in each eigenspace."""
    exact, best = spaces(t, n), (np.inf,)
    q = floats(exact)
    share, factor = np.ones(len(q)) / len(q), 2.0
    for _ in range(turns):
        m = np.tensordot(1 / share, q, 1)
        whole = m + factor * np.diag(lam)
        d = np.sqrt(np.diag(whole))
        v = np.linalg.solve(whole / np.outer(d, d), factor * lam / d) / d
        size, leak, den = np.sqrt(np.maximum(np.einsum("i,gij,j->g", v, q, v), 0)), lam @ (1 - v) ** 2, share * sqrt(v @ m @ v)
        factor, share = 0.5 * factor + 0.5 * min(20, v @ m @ v / max(1 - leak, 0.05)), np.maximum(size / size.sum(), 1e-6)
        share /= share.sum()
    v = [Fr(x) for x in v]
    roots = [above(form(g, v)) for g in exact]
    dual = [sum(sum(x * y for x, y in zip(g[a], v)) / max(Fr(c), r) for g, c, r in zip(exact, den, roots)) for a in range(len(v))]
    return float(sum(roots)) ** 2 / (1 - leak), value(dual, lam), 1 - np.array(v, float), np.array(dual, float)


@cache
def copies(t, n, h, g0):
    """For each size z of set, the Gram matrix of what one unit of weight gives the honest signers at each level."""
    key = Bare(t, n, h, g0)
    xs = range(min(t, key.m))
    return [[[sum(Fr(col[a] * (a + 1) * col[b] * (b + 1), c * C(key.m, z) * key.omega[z]) for p, c, col in key.terms(t)[1] if p[0] == z) for b in xs] for a in xs] for z in key.omega]


def seeds(t, n, h, lam, g0=None, turns=3000):
    """Keys on groups of h, with any variances and weights, where sets of up to g0 parties serve several signers. The dual vector is scaled so that no size of set passes 1."""
    exact = copies(t, n, h, g0 or min(h, 3))
    g = floats(exact)
    share, factor = np.ones(len(g)) / len(g), 2.0
    for _ in range(turns):
        m = np.tensordot(share, g, 1)
        whole = m + np.diag(1 / lam) / factor
        d = np.sqrt(np.diag(whole))
        y = np.linalg.solve(whole / np.outer(d, d), 1 / d) / d
        q, e = np.sqrt(np.maximum(np.einsum("i,gij,j->g", y, g, y), 0)), 1 - m @ y
        cost, leak = share @ q, lam @ e ** 2
        factor, share = 0.5 * factor + 0.5 * min(20, y @ m @ y / max(1 - leak, 0.05)), np.maximum(share * q / cost, 1e-12)
        share /= share.sum()
    y = [Fr(x) for x in y]
    top = max(above(form(x, y)) for x in exact)
    dual = [x / top for x in y]
    return cost ** 2 / (1 - leak), value(dual, lam), e, np.array(dual, float)


levels = lambda t, n: np.arange(1.0, min(t, n - t + 1) + 1)
even = lambda t, n, rs: sets_with(t, n) / levels(t, n) / rs  # each set has the count r_S
