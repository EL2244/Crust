"""A key on small groups of parties (proofs/glaze-group-keys.md): copies, windows, exact weights, variances and the keys of Table 2.
Variances are in units of rho^2. m = N - T + 1, h is the size of a group with a seed, and copies of up to g0 = min(h, 3) parties serve several signers."""
from fractions import Fraction as Fr
from itertools import combinations
from math import ceil, comb, floor, gcd, lcm, log10, sqrt

import numpy as np

C = lambda n, k: comb(n, k) if 0 <= k <= n else 0
BITS, GRID, W = 24, 5, 8  # weights for several signers in units of 2^-24, copies on the grid 2^-5, and the variance of a party's rounding
# T, N, h: the variances alpha_1 .. alpha_m, and the weights gamma(2, 2), gamma(3, 2), gamma(3, 3) for T signers and, as far as they occur, for all N
TABLE = {
    (7, 10, 2): ("18.5 18.5 52.32 8.719", (466034,), (699051,)),
    (7, 10, 3): ("19.76 16.2 18.11 19.45", (484635, 90956, 118835), (684180, 153005)),
    (13, 19, 2): ("54.66 109.4 772.9 515.3 772.9 154.6 51.53", (133055,), (199656,)),
    (13, 19, 3): ("56.69 93.06 247.7 1101 825.2 110.1 55.01", (136320, 13826, 15738), (190488, 21049)),
    (13, 19, 4): ("52.83 86.72 230.8 296 887.8 177.6 59.19", (136326, 13831, 15739), (190488, 21051)),
    (17, 25, 2): ("89.37 238.4 2360 2360 5898 2360 2360 337.1 84.26", (77646,), (116489,)),
    (17, 25, 3): ("91.68 201.2 738.8 4969 6211 1657 2485 709.8 29.58", (79107, 6154, 6771), (110274, 9140)),
    (17, 25, 4): ("84.2 184.8 678.5 1318 6587 2635 2635 188.2 94.09", (79102, 6155, 6771), (110269, 9141)),
    (17, 25, 5): ("79.95 175.5 644.2 1251 1399 5594 2797 799.1 99.89", (79095, 6158, 6771), (110259, 9142)),
    (23, 34, 4): ("144.8 437.9 2270 6660 53280 37300 74600 13320 26640 4440 1776 40.37", (42967, 2473, 2652), (59778, 3604)),
    (23, 34, 5): ("135.7 410.4 2127 6242 11170 78160 78160 55830 27920 1861 1861 169.2", (42966, 2474, 2652), (59775, 3604)),
}


def windows(members, h):
    """The windows of a set in rising order: the set itself if it has at most h members, else the runs of h members in cyclic order that start at
    each multiple of gcd(z, h)."""
    z = len(members)
    if z <= h:
        return [tuple(members)]
    return [tuple(sorted(members[(a + x) % z] for x in range(h))) for a in range(0, z, gcd(z, h))]


def closed(m, h):
    """The factor of the plain weights at the best variances."""
    return sum(min(z, h) ** -0.5 for z in range(1, m + 1)) ** 2 / m


class Key:
    def __init__(self, t, n, h, g0=None):
        self.t, self.n, self.h, self.g0, self.m = t, n, h, min(h, 3) if g0 is None else g0, n - t + 1
        self.omega = {z: 1 if z <= h else z // gcd(z, h) for z in range(1, self.m + 1)}
        self.kappa = {z: 1 if z <= h else h // gcd(z, h) for z in range(1, self.m + 1)}
        self.row = TABLE.get((t, n, h)) if g0 is None else None
        self.alpha = dict(enumerate(map(Fr, self.row[0].split()), start=1)) if self.row else self.fit()

    def terms(self, size):
        """For sets of this size: the counts t of honest signers, and for each place (z, j) the copies in one rest and what one unit of weight gives
        an honest signer at each t."""
        m, ts, out = self.m, range(size - self.t + 1, self.m + 1), []
        for z in range(1, m + 1):
            for j in range(1, (z if z <= self.g0 else 1) + 1):
                count = C(size - 1, j - 1) * C(self.n - size, z - j) * self.kappa[z]
                if count:
                    out.append(((z, j), count, [C(t - 1, j - 1) * C(m - t, z - j) * self.kappa[z] for t in ts]))
        return list(ts), out

    def least(self, size, alpha):
        ts, terms = self.terms(size)
        a, d = np.array([x[2] for x in terms], float).T, np.array([x[1] * float(alpha[x[0][0]]) for x in terms])
        gram = (a / d) @ a.T
        s = np.sqrt(np.diag(gram))
        return terms, (a.T @ (np.linalg.solve(gram / np.outer(s, s), 1 / np.array(ts, float) / s) / s)) / d, d

    def fit(self, turns=2000):
        """Variances that fill the budget 0.9995 and make the rest of T signers least, rounded up to four digits."""
        share = {z: 1 / self.m for z in self.omega}
        for _ in range(turns):
            alpha = {z: C(self.m, z) * self.omega[z] / share[z] for z in share}
            terms, w, d = self.least(self.t, alpha)
            part = {z: sqrt(share[z] * sum(x * x * y for (p, *_), x, y in zip(terms, w, d) if p[0] == z)) for z in share}
            share = {z: max(part[z] / sum(part.values()), 1e-9) for z in share}
        up = lambda x, e: ceil(x / 10.0 ** e) * Fr(10) ** e
        return {z: up(a / 0.9995, floor(log10(a / 0.9995)) - 3) for z, a in alpha.items()}

    def steps(self, z, rho):
        """The variance of a copy in squared steps of the grid, rounded up."""
        return ceil(self.alpha[z] * Fr(str(rho)) ** 2 * 4 ** GRID)

    def budget(self, rho=None):
        """The sum of the precisions of the copies inside m parties; with rho, at the integer variances less four squared steps."""
        each = lambda z: self.alpha[z] if rho is None else Fr(self.steps(z, rho) - 4, 4 ** GRID) / Fr(str(rho)) ** 2
        return sum(C(self.m, z) * self.omega[z] / each(z) for z in self.alpha)

    def weights(self, size):
        """Exact weights. Those for j >= 2 are multiples of 2^-24, and those for j = 1 solve t p(t) = 1 for each count t of honest signers."""
        ts, terms = self.terms(size)
        many = [p for p, *_ in terms if p[1] > 1]
        if self.row and size in (self.t, self.n):
            whole = self.row[1 + (size == self.n)]
        else:
            whole = [round(x * 2 ** BITS) for (p, *_), x in zip(terms, self.least(size, self.alpha)[1]) if p[1] > 1]
        out = {p: Fr(x, 2 ** BITS) for p, x in zip(many, whole, strict=True)}
        left = {t: Fr(1, t) - sum(out[p] * col[a] for p, _, col in terms if p[1] > 1) for a, t in enumerate(ts)}
        for z in range(1, self.n - size + 2):  # C(m - t, z - 1) is triangular, from t = m down
            out[z, 1] = left[self.m - z + 1] / self.kappa[z]
            for t in ts:
                left[t] -= out[z, 1] * self.kappa[z] * C(self.m - t, z - 1)
        assert not any(left.values())
        return out

    def variance(self, size, weights=None):
        w = weights or self.weights(size)
        return float(sum(count * w[p] ** 2 * self.alpha[p[0]] for p, count, _ in self.terms(size)[1]))

    def counts(self):
        """Seeds of a party; copies in one rest and in all rests of a party; inner copies, whose set holds none of T - 1 given parties; roots that these parties miss."""
        zs = self.kappa
        return (C(self.n - 1, self.h - 1), sum(x[1] for x in self.terms(self.t)[1]), sum(C(self.n - 1, z - 1) * zs[z] for z in zs),
                sum(C(self.m, z) * self.omega[z] for z in zs), sum(C(self.m, g) for g in range(1, self.h + 1)))

    def rest(self, i, s, weights):
        """The copies (Z, H) in the rest of i for the set s, with their weights."""
        idle, others, out = [x for x in range(self.n) if x not in s], [x for x in range(self.n) if x != i], {}
        for z in range(1, self.m + 1):
            for more in combinations(others if z <= self.g0 else idle, z - 1):
                g = tuple(sorted(more + (i,)))
                p = z, len(set(g) & set(s))
                if p in weights:
                    out.update({(g, x): weights[p] for x in windows(g, self.h) if i in x})
        return out


KEYS = {k: Key(*k) for k in TABLE}
