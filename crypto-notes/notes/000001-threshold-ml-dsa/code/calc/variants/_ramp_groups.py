"""A key on small groups for a ramp: exact keys, the witness for more stores, and keys under a count of sets.
Variances are in units of rho^2. X = N - f parties are honest, and u of them are absent from a signer set. The table comes from ramp_groups_search.py."""
import json
from fractions import Fraction as Fr
from itertools import combinations
from math import ceil, comb, floor, gcd, lcm, log2, sqrt
from pathlib import Path

import numpy as np

C = lambda n, k: comb(n, k) if 0 <= k <= n else 0
TABLE, RANGE = json.loads((Path(__file__).absolute().parent / "_ramp_groups.json").read_text()), 496 * 4**12


def windows(members, h):
    z = len(members)
    return [tuple(members)] if z <= h else [tuple(sorted(members[(a + x) % z] for x in range(h))) for a in range(0, z, gcd(z, h))]


def calls(v):
    """The variances of the calls of Sample for a draw of v squared steps: x at 2^30 plus K y, where y may be wide again."""
    if v <= RANGE:
        return [v]
    k = next((2**a for a in range(13) if v - 2**30 <= 4**a * 2**30), 2**13)
    y = -(-(v - 2**30) // k**2)
    assert 2**30 * y >= 4 * (2**30 + k * k * y)
    return [2**30] + calls(y)


class Key:
    def __init__(self, T, N, f, h):
        self.T, self.N, self.f, self.h, self.X, self.k, row = T, N, f, h, N - f, N - T, TABLE[f"{T} {N} {f} {h}"]
        self.levels, self.us = range(1, self.k + 2), range(self.k + 1)
        self.alpha = dict(zip(self.levels, map(Fr, row["alpha"])))
        self.w = {tuple(map(int, x.split())): Fr(y, 2**40) for x, y in row["gamma"].items()}
        left = [Fr(1, self.X - u) - self.share(u) for u in self.us]
        for d in self.us:  # finite differences at 0 give the coefficients of C(u, d)
            self.w[d + 1, 1] = sum((-1)**(d - a) * C(d, a) * left[a] for a in range(d + 1)) / self.kappa(d + 1)
        self.g = min(h, 3)  # the groups whose copies make the key
        self.many, self.scale = C(self.X, self.g), lcm(*[self.X - u for u in self.us])

    def kappa(self, z): return 1 if z <= self.h else self.h // gcd(z, self.h)
    def inner(self, z, X=None): return C(X or self.X, z) * (1 if z <= self.h else z // gcd(z, self.h))
    def uses(self, z, j, size=None): return C((size or self.T) - 1, j - 1) * C(self.N - (size or self.T), z - j) * self.kappa(z)
    def part(self, z, j, u, X=None): return C((X or self.X) - u - 1, j - 1) * C(u, z - j) * self.kappa(z)
    def share(self, u): return sum(y * self.part(z, j, u) for (z, j), y in self.w.items())
    def variance(self, size=None): return sum(y * y * self.alpha[z] * self.uses(z, j, size) for (z, j), y in self.w.items())
    def bits(self, z, rho): return max([e for e in range(11) if self.alpha[z] * Fr(str(rho))**2 * 4**e <= RANGE // 4], default=0)  # of the grid
    def steps(self, z, rho): return ceil(self.alpha[z] * Fr(str(rho))**2 * 4**self.bits(z, rho))
    def budget(self, rho=None): return sum(self.inner(z) / (self.alpha[z] - (Fr(4, 4**max(self.bits(z, rho), 0)) / Fr(str(rho))**2 if rho else 0)) for z in self.levels)
    def squares(self, rho): return float(sum(y * y * self.uses(z, j) / 4**max(self.bits(z, rho), 0) for (z, j), y in self.w.items()))
    def whole(self): return float(C(self.N, self.g) * self.alpha[self.g] / self.many**2)
    def draws(self): return sum(self.uses(z, j) for z, j in self.w), sum(C(self.N - 1, z - 1) * self.kappa(z) for z in self.levels), sum(map(self.inner, self.levels))

    def stores(self, more):
        """A lower bound on the variance that f + more stores leave once all sets have shown the key less their rests: the shortest witness on copies
        whose sets lie among the others, in exact fractions."""
        X = self.X - more
        L, us = [z for z in self.levels if self.inner(z, X)], range(max(0, self.k - self.f - more), min(self.k, X - 1) + 1)
        rows = [[sum(y * self.part(z, j, u, X) * (X - u) for (a, j), y in self.w.items() if a == z) for z in L] for u in us]
        rows.append([Fr(C(X, z), self.many) if z == self.g else Fr(0) for z in L])
        M, basis = [r + [Fr(1)] for r in rows], []
        for c in range(len(L)):  # independent rows, by elimination
            p = next((a for a in range(len(M)) if a not in basis and M[a][c]), None)
            if p is not None:
                basis.append(p)
                M = [r if a == p else [x - r[c] / M[p][c] * y for x, y in zip(r, M[p])] for a, r in enumerate(M)]
        if any(M[a][-1] for a in range(len(M)) if a not in basis):
            return 0.0
        A, d = [rows[a] for a in basis], [self.alpha[z] / self.inner(z, X) for z in L]
        G = [[sum(x * y * v for x, y, v in zip(a, b, d)) for b in A] + [Fr(1)] for a in A]
        for c in range(len(G)):
            G = [r if a == c else [x - r[c] / G[c][c] * y for x, y in zip(r, G[c])] for a, r in enumerate(G)]
        return float(1 / sum(G[a][-1] / G[a][a] for a in range(len(G))))


def counted(T, N, f, h, D, L, rounds=600):
    """Copies of sets of up to D + 1 parties and a private noise for each set, under L sets at each party. It gives the variance of a rest, the noise's
    variance, the largest miss of t p(t), the draws of a rest, and the parts that a check needs. The budget takes the worst choice of joins."""
    X, k = N - f, N - T
    us = list(range(max(0, k - f), min(k, X - 1) + 1))
    t, each = X - np.array(us, float), (lambda z: 1 if z <= h else h // gcd(z, h))
    feats = [(z, j) for z in range(1, max(D + 1, h) + 1) for j in (range(1, z + 1) if z <= h else (1,)) if z - j <= k]
    lv = np.array([z for z, j in feats]) - 1
    seen = np.array([float(C(X, z) * (1 if z <= h else z // gcd(z, h))) for z in range(1, int(lv.max()) + 2)])
    uses = np.array([float(C(T - 1, j - 1) * C(k, z - j) * each(z)) for z, j in feats])
    P = np.array([[float(C(X - u - 1, j - 1) * C(u, z - j) * each(z)) for z, j in feats] for u in us])
    cap = np.array([float((X - u) * C(X, u) * C(f, k - u)) for u in us])
    total = min(float(X) * L, cap.sum())
    w, share, best = np.minimum(cap, total / len(us)), np.ones(len(seen) + 1) / (len(seen) + 1), None
    for _ in range(rounds):
        pen, nw = np.sqrt(seen[lv] / share[lv] * uses), np.sqrt(w / share[-1])
        x = np.linalg.lstsq(np.vstack([nw[:, None] * P / pen, np.eye(len(feats))]), np.concatenate([nw / t, np.zeros(len(feats))]), rcond=None)[0] / pen
        r = abs(1 / t - P @ x)
        s, o = np.sqrt(seen * np.bincount(lv, x * x * uses)), np.argsort(-r)
        E = np.minimum(cap[o], np.maximum(total - np.concatenate([[0], np.cumsum(cap[o])[:-1]]), 0)) @ r[o]**2
        S = s.sum() + sqrt(E)
        if best is None or S < best[0]:
            best = S, sqrt(E) * S, (r * t).max(), s / S, x
        m = w * (r + 1e-30)**0.7
        m *= total / m.sum()
        for _ in range(8):
            over, free = np.maximum(m - cap, 0).sum(), m[m < cap].sum()
            m = np.minimum(m, cap) + np.where(m < cap, m / max(free, 1e-300) * over, 0)
        w = cap if total == cap.sum() else np.maximum(m, total * 1e-14)
        share = np.maximum(np.append(s, sqrt(w @ r**2)), 1e-12)
        share /= share.sum()
    return best[0]**2, best[1], best[2], int(1 + uses[best[3][lv] > 1e-5].sum()), (feats, best[4], seen / np.maximum(best[3], 1e-300))
