"""A key on two fixed blocks of parties (proofs/glaze-block-keys.md): the program of Theorem 1, and the keys from seeds of Table 2.
Blocks are numbered 0 and 1 here. A family is a block and a size p, variances are in units of rho^2 and weights in units of 2^-8."""
from itertools import combinations
from math import comb

import numpy as np
from scipy.optimize import minimize

STEP, NOISE = 2.0 ** -10, 10  # the grid of pieces, and the deviation of a level noise in its steps


# ---- Theorem 1. Functions on the j-subsets of a block that the stabiliser of (S, i) fixes, split by the representations (n - m, m).
def components(n, k, sizes):
    """For a set S of k in a block of n and i in S: the parts of J -> 1[i not in J, k > |J|] / |S - J| in each representation,
    as arrays of one row for each size of J, in a basis that the raising operator carries from size to size."""
    space = lambda j: [(a, b, j - a - b) for a in range(k) for b in (0, 1) if 0 <= j - a - b <= n - k]
    count = lambda t: comb(k - 1, t[0]) * comb(n - k, t[2])

    def raising(j):
        low, high = space(j), space(j + 1)
        out = np.zeros((len(high), len(low)))
        for r, (a, b, c) in enumerate(high):
            for t, times in (((a - 1, b, c), a), ((a, b - 1, c), b), ((a, b, c - 1), c)):
                if times:
                    out[r, low.index(t)] += times * np.sqrt(count((a, b, c)) / count(t))
        return out

    up, out = [raising(j) for j in range(n)], {}
    for m in range(n // 2 + 1):
        if not space(m):
            continue
        basis = np.eye(1)
        if m:
            _, s, vt = np.linalg.svd(up[m - 1].T)
            basis = vt[int((s > 1e-9 * max(1, s.max())).sum()):].T
        if not basis.shape[1]:
            continue
        out[m] = np.zeros((len(sizes), basis.shape[1]))
        for j in range(m, n - m + 1):
            if j > m:
                basis = up[j - 1] @ basis
                basis = basis / np.sqrt((basis ** 2).sum(0))
            if j in sizes and k > j:
                out[m][sizes.index(j)] = basis.T @ [(t[1] == 0) * np.sqrt(float(count(t))) / (k - t[0]) for t in space(j)]
    return out


def optimum(n, t, f=None, mean=False, tol=2e-4, turns=3000, damp=1.0):
    """Lower and upper values of the least largest variance of a part, or with mean of the least largest mean over a set's signers.
    For f < t - 1 on two blocks the lower value rests on an inner minimum, so it is the last one and no bound."""
    f = t - 1 if f is None else f
    js, ks = [j for j in range(n[0] + 1) if 0 <= f - j <= n[1]], [k for k in range(n[0] + 1) if 0 <= t - k <= n[1]]
    size = lambda b, x, whole: x if b == 0 else whole - x
    orbit = [np.array([comb(n[b], size(b, j, f)) for j in js], float) for b in (0, 1)]
    parts, dim = {}, {}
    for a, k in enumerate(ks):
        for b in (0, 1):
            if size(b, k, t):
                for m, x in components(n[b], size(b, k, t), [size(b, j, f) for j in js]).items():
                    key, x = (b, m) if m else (0, 0), x * np.sqrt(orbit[1 - b])[:, None]
                    parts.setdefault(key, {})[b, a] = x @ x.T * (size(b, k, t) / t if mean else 1)
                    dim[key] = comb(n[b], m) - comb(n[b], m - 1) if m else 1
    term = {(b, a): a if mean else 2 * a + b for x in parts.values() for b, a in x}
    xi = np.array([[float(k > j) if k <= j or t - k <= f - j else 0.5 for j in js] for k in ks])
    free = np.nonzero([[k > j and t - k > f - j for j in js] for k in ks])
    mu, lam, whole = np.zeros(max(term.values()) + 1), np.ones(len(js)) / len(js), orbit[0] * orbit[1]
    mu[list(term.values())] = 1 / len(set(term.values()))

    def value(xi):
        total, slope, each, diagonal = 0, np.zeros_like(xi), np.zeros(len(mu)), np.zeros(len(js))
        share = lambda b, a: xi[a] if b == 0 else 1 - xi[a]
        for key, x in parts.items():
            d = np.sqrt(dim[key] * lam / whole)
            w, v = np.linalg.eigh(np.outer(d, d) * sum(mu[term[s]] * p * np.outer(share(*s), share(*s)) for s, p in x.items()))
            w = np.clip(w, 0, None)
            root = np.sqrt(w + 1e-14 * w.max() + 1e-300)
            inverse = np.outer(d, d) * ((v / root) @ v.T)
            for (b, a), p in x.items():
                y = (inverse * p) @ share(b, a)
                slope[a] += mu[term[b, a]] * (y if b == 0 else -y)
                each[term[b, a]] += share(b, a) @ y
            total, diagonal = total + np.sqrt(w).sum(), diagonal + np.diag((v * root) @ v.T) / lam
        return total, slope, each, diagonal

    low, high = 0, np.inf
    for _ in range(turns):
        if len(free[0]):
            def cost(y):
                z = xi.copy()
                z[free] = y
                total, slope, _, _ = value(z)
                return total, slope[free]
            xi[free] = minimize(cost, xi[free], jac=True, method="L-BFGS-B", options=dict(maxiter=200, gtol=1e-10, ftol=1e-14)).x
        total, _, each, diagonal = value(xi)
        low, high = total ** 2 if len(free[0]) else max(low, total ** 2), min(high, each.max() * diagonal.max())
        if high < low * (1 + tol):
            break
        mu, lam = (np.where(x > 0, np.maximum(x * (y / y.max()) ** damp, 1e-9), 0) for x, y in ((mu, each), (lam, diagonal)))
        mu, lam = mu / mu.sum(), lam / lam.sum()
    return low, high


def parts(n, t):
    """The parts of a party in each block."""
    ks = [k for k in range(n[0] + 1) if 0 <= t - k <= n[1]]
    return [sum(comb(n[b] - 1, x - 1) for x in (k if b == 0 else t - k for k in ks) if x) for b in (0, 1)]


# ---- The keys from seeds.
class Key:
    """Each line of text gives a family: block, p, alpha | its weights from the level with k_b = p + 1 upward | nu for groups of 1, 2, 3 (0: none)."""

    def __init__(self, n, t, text):
        self.n, self.t, self.levels = n, t, list(range(t - n[1], n[0] + 1))
        self.family, self.alpha, self.nu, self.weight = [], [], [], np.zeros((len(self.levels), 2 * len(self.levels)), np.int64)
        for i, line in enumerate(text.strip().split("\n")):
            (b, p, alpha), weights, nu = ([float(x) for x in part.split()] for part in line.split("|"))
            self.family.append((int(b), int(p)))
            self.alpha.append(alpha)
            self.nu.append({g: x for g, x in enumerate(nu, start=1) if x})
            for up, w in enumerate(weights):
                self.weight[self.place(int(b), int(p) + 1 + up), i] = w
            assert weights[0] == 256 and len(weights) == n[int(b)] - p and all(g < n[int(b)] - p for g in self.nu[-1])
        self.types = list(range(t - 1 - n[1], n[0] + 1))

    def size(self, b, k):
        return k if b == 0 else self.t - k

    def place(self, b, size):
        return self.levels.index(self.size(b, size))

    def corrupt(self, b, j):
        return j if b == 0 else self.t - 1 - j

    def scaled(self, pieces=1.0, noises=1.0):
        other = Key.__new__(Key)
        other.__dict__ = dict(self.__dict__, alpha=[a * pieces for a in self.alpha], nu=[{g: x * noises for g, x in v.items()} for v in self.nu])
        return other

    def unseen(self, j):
        """The hidden pieces of each family, and the hidden level noises of each level, for a coalition of type j."""
        count = np.array([comb(self.n[b] - self.corrupt(b, j), p - self.corrupt(b, j)) if p >= self.corrupt(b, j) else 0 for b, p in self.family])
        return count, np.array([sum(c for c, (b, p) in zip(count, self.family) if p + 1 == self.size(b, k)) for k in self.levels])

    def hidden(self, j, rho, noise=NOISE):
        """sigma_*^2 / rho^2 of Lemma 2, by the symmetry among the honest parties of a block."""
        count, m = self.unseen(j)
        total = [0 if not c else 1 / (1 / (a * c) + sum(comb(self.n[b] - p, g) ** 2 / comb(self.n[b] - self.corrupt(b, j), g) / x for g, x in nu.items()))
                 for c, a, nu, (b, p) in zip(count, self.alpha, self.nu, self.family)]
        c = self.weight / 256
        xi = (c * total) @ c.T + np.diag(m) * (noise * STEP / rho) ** 2
        return 1 / np.linalg.solve(xi, np.ones(len(m))).sum()

    def explicit(self, j, rho, noise=NOISE):
        """The same from matrices over single pieces and groups: pieces, group noises, sigma_*^2 / rho^2 and the largest eigenvalue of Pi', in steps."""
        honest = [self.n[b] - self.corrupt(b, j) for b in (0, 1)]
        pieces = [(i, set(u)) for i, (b, p) in enumerate(self.family) if p >= self.corrupt(b, j) for u in combinations(range(honest[b]), p - self.corrupt(b, j))]
        unit = (rho / STEP) ** 2
        pi, groups = np.diag([1 / (self.alpha[i] * unit) for i, _ in pieces]), 0
        for i, (b, _) in enumerate(self.family):
            for g, x in self.nu[i].items():
                for group in combinations(range(honest[b]), g):
                    row = np.array([i == other and not u & set(group) for other, u in pieces], float)
                    pi, groups = pi + np.outer(row, row) / (x * unit), groups + row.any()
        c, m = self.weight[:, [i for i, _ in pieces]] / 256, self.unseen(j)[1] * noise ** 2
        xi = c @ np.linalg.solve(pi, c.T) + np.diag(m)
        return len(pieces), groups, 1 / np.linalg.solve(xi, np.ones(len(m))).sum() / unit, np.linalg.eigvalsh(pi + c.T @ (c / m[:, None])).max()

    def rest(self, b, k, rho, signers=None, bits=None):
        """The variance over rho^2 of a rest in block b at level k, among this many signers of the block, and the weights of its estimates by
        family, size of the group and further signers in it. With bits, the weights are rounded to multiples of 2^-bits."""
        s, n, a = signers or self.size(b, k), self.n[b], self.levels.index(k)
        total, weights = 0, {}
        for i, (block, p) in enumerate(self.family):
            if block != b or p >= self.size(b, k):
                continue
            us = [u for u in range(min(p, s - 1) + 1) if p - u <= n - s]
            count, share = np.array([comb(s - 1, u) * comb(n - s, p - u) for u in us], float), np.array([1 / (s - u) for u in us])
            kinds = [(g, x) for g in self.nu[i] for x in range(g) if comb(s - 1, x) * comb(n - s, g - 1 - x)]
            left = share * self.weight[a, i] / 256
            if kinds:
                holds = np.array([[comb(s - 1 - u, x) * comb(n - s - p + u, g - 1 - x) for u in us] for g, x in kinds], float)
                noise = np.array([comb(s - 1, x) * comb(n - s, g - 1 - x) * self.nu[i][g] for g, x in kinds])
                beta = np.linalg.solve((holds * count * self.alpha[i]) @ holds.T + np.diag(noise), (holds * count * self.alpha[i]) @ left)
                beta = np.rint(beta * 2.0 ** bits) / 2.0 ** bits if bits else beta
                left, total = left - beta @ holds, total + beta ** 2 @ noise
                weights.update({(i, *kind): w for kind, w in zip(kinds, beta)})
            total += self.alpha[i] * count @ left ** 2 + (p + 1 == self.size(b, k)) * (NOISE * STEP / rho) ** 2 * count @ share ** 2
        return total, weights

    def kinds(self, rho):
        """The kinds of rest for sets of T: (variance, rests of this kind in the whole key)."""
        return [(self.rest(b, k, rho, bits=30)[0], self.n[b] * comb(self.n[b] - 1, self.size(b, k) - 1)) for k in self.levels for b in (0, 1)]

    def all_sign(self, rho):
        """When all parties sign: the level with the shortest longest rest, and the variance in each block."""
        return min(((k, [self.rest(b, k, rho, self.n[b], 30)[0] for b in (0, 1)]) for k in self.levels), key=lambda x: max(x[1]))

    def held(self, b):
        """Seeds of pieces and noise keys at a party of block b."""
        mine = [(p, nu) for (block, p), nu in zip(self.family, self.nu) if block == b]
        return sum(comb(self.n[b] - 1, p) for p, _ in mine), sum(comb(self.n[b] - 1, g - 1) for _, nu in mine for g in nu)

    def spread(self):
        """The covariance over rho^2 of the level values."""
        c = self.weight / 256
        return (c * [a * comb(self.n[b], p) for a, (b, p) in zip(self.alpha, self.family)]) @ c.T


# The variances and weights are parameters of these keys. The scripts test each figure that the proof reads of them.
KEYS = {(7, 10): Key((5, 5), 7, """
0 1 7.323 | 256 0 0 0 | 0 0 8.065
0 2 7.891 | 256 82 69 | 0 8.51 0
0 3 4.058 | 256 163 | 8.815 0 0
0 4 2.496 | 256 | 0 0 0
1 1 7.325 | 256 0 0 0 | 0 0 8.075
1 2 7.891 | 256 82 69 | 0 8.51 0
1 3 4.058 | 256 163 | 8.815 0 0
1 4 2.496 | 256 | 0 0 0"""), (13, 19): Key((9, 10), 13, """
0 2 7.649 | 256 0 0 0 0 0 0 | 0 0 94.5
0 3 11.54 | 256 52 21 17 16 16 | 0 0 61.23
0 4 11.18 | 256 86 59 53 53 | 0 61.85 56.77
0 5 11.03 | 256 119 97 94 | 0 21.74 55.92
0 6 8.684 | 256 149 140 | 19.99 17.62 0
0 7 5.323 | 256 185 | 8.92 0 0
0 8 2.891 | 256 | 0 0 0
1 3 7.646 | 256 0 0 0 0 0 0 | 0 0 93.17
1 4 11.1 | 256 57 27 20 19 19 | 0 0 58.04
1 5 10.23 | 256 95 66 60 59 | 0 50.31 67.53
1 6 11.25 | 256 125 106 104 | 49.07 31.24 45.14
1 7 8.465 | 256 155 149 | 18.49 18.15 0
1 8 5.196 | 256 193 | 8.551 0 0
1 9 2.724 | 256 | 0 0 0"""), (17, 25): Key((12, 13), 17, """
0 3 6.789 | 256 0 0 0 0 0 0 0 0 | 0 0 242.5
0 4 8.742 | 256 52 21 13 11 10 10 10 | 0 0 184.7
0 5 9.204 | 256 80 46 35 31 30 30 | 0 0 114.3
0 6 8.928 | 256 103 72 61 57 57 | 0 123.9 102.7
0 7 10.03 | 256 120 93 85 84 | 133.7 59.43 80.02
0 8 12.52 | 256 135 116 114 | 36.73 42.34 45.63
0 9 9.323 | 256 156 148 | 19.37 21.1 0
0 10 5.973 | 256 188 | 9.508 0 0
0 11 3.17 | 256 | 0 0 0
1 4 6.256 | 256 0 0 0 0 0 0 0 0 | 0 0 237.0
1 5 7.987 | 256 53 24 16 14 13 13 13 | 0 0 178.3
1 6 7.862 | 256 85 53 42 38 37 37 | 0 0 110.0
1 7 7.943 | 256 111 81 72 69 69 | 0 99.52 113.8
1 8 9.135 | 256 127 103 98 97 | 71.98 71.69 77.76
1 9 11.97 | 256 142 127 125 | 33.99 43.65 43.25
1 10 9.043 | 256 164 157 | 18.23 20.63 0
1 11 5.694 | 256 193 | 8.922 0 0
1 12 2.998 | 256 | 0 0 0""")}
