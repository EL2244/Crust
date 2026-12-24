"""Shamir's sharing at complex points off the unit circle (proofs/lower-bounds/short-shares.md, section 5).

Run: python3 shamir-points.py   (about a minute on four cores)
The polynomial has independent coefficients of one variance and the secret is its value at 0. For a set J of T - 1 parties and a further party h,
the factor is the variance of the weighted share of h over the variance that the secret keeps against J. With c(x) the product of x - z_j over J, it is
|c|^2 (1 + |z_h|^2 + .. + |z_h|^(2T - 2)) / |c(z_h)|^2. A local search from fixed random starts lowers the largest factor over all J and h. POINTS
holds what it found, rounded, and the factor there is computed again from the definition. These values bound the best points from above and are not shown
to be least. Checks: the formula against projections on the rows of the Vandermonde matrix, at these points and at the roots of unity, and the bound
T(N - T + 1)/N of Theorem 8.
"""
from itertools import combinations
from math import log2
from multiprocessing import Pool

import numpy as np
from scipy.optimize import minimize

A = 3 ** -0.5
SPHERE = np.array([[2 ** 0.5 * A, 0, -A], [-2 ** 0.5 * A, 0, -A], [0, 2 ** 0.5 * A, A], [0, -2 ** 0.5 * A, A]])  # a regular tetrahedron on the Riemann sphere
POINTS = {(2, 4): (SPHERE[:, 0] + 1j * SPHERE[:, 1]) / (1 - SPHERE[:, 2]),
          (3, 5): np.array([0.1934, -0.8977 - 0.6759j, -0.8977 + 0.6759j, 0.8199 - 1.1883j, 0.8199 + 1.1883j]),
          (7, 10): np.array([0.3684, -0.1238 - 0.5983j, -0.5528 + 0.4475j, -0.7168 - 0.1238j, 0.009 + 0.9204j, 0.824 + 0.7081j, 0.6939 - 1.1868j,
                             1.3807 - 0.2658j, -1.012 - 1.2863j, -1.7489 + 2.0759j])}


class Cell:
    def __init__(self, T, N):
        self.T, self.N, self.J = T, N, np.array(list(combinations(range(N), T - 1)))
        self.out = np.array([[h for h in range(N) if h not in j] for j in self.J])

    def product(self, z, J):
        c = np.ones((len(J), 1), complex)
        for x in z[J].T:
            c = np.pad(c, ((0, 0), (1, 0))) - x[:, None] * np.pad(c, ((0, 0), (0, 1)))
        return c

    def logs(self, z, circle=False):
        """The logarithm of the factor, with a row for each J and a column for each h."""
        c, v = self.product(z, self.J), (abs(z[:, None]) ** (2 * np.arange(self.T))).sum(1)
        gap = z[self.out][:, :, None] - z[self.J][:, None, :]
        return np.log((abs(c) ** 2).sum(1))[:, None] + np.log(self.T if circle else v[self.out]) - np.log(abs(gap) ** 2).sum(2), c, v, gap

    def soft(self, y, beta):
        """A smooth maximum of the logarithms, and its gradient."""
        z = y[:self.N] + 1j * y[self.N:]
        f, c, v, gap = self.logs(z)
        w = np.exp(beta * (f - f.max()))
        value, w, g = f.max() + np.log(w.sum()) / beta, w / w.sum(), np.zeros(self.N, complex)
        for a in range(self.T - 1):
            rest = self.product(z, np.delete(self.J, a, 1))
            np.add.at(g, self.J[:, a], -w.sum(1) * (rest.conj() * c[:, :-1]).sum(1) / (abs(c) ** 2).sum(1) + (w / gap[:, :, a].conj()).sum(1))
        slope = z * (np.arange(1, self.T) * abs(z[:, None]) ** (2 * np.arange(self.T - 1))).sum(1) / v
        np.add.at(g, self.out, w * (slope[self.out] - (1 / gap.conj()).sum(2)))
        return value, 2 * np.concatenate([g.real, g.imag])

    def search(self, seed):
        y = np.random.default_rng(seed).normal(size=2 * self.N)
        for beta in (3, 10, 30, 100, 1000, 10000)[seed % 2 * 2:]:  # odd seeds start on a sharper maximum, which leaves them more local optima
            y = minimize(self.soft, y, beta, jac=True, method="L-BFGS-B", options=dict(maxiter=400, maxcor=30, ftol=1e-14)).x
        return float(np.exp(self.logs(y[:self.N] + 1j * y[self.N:])[0].max()))

    def direct(self, z):
        """The largest factor from the definition: weights by a linear solve, and the distance of the secret from the span of the shares of J."""
        rows, key, worst = np.vander(z, self.T, increasing=True), np.eye(self.T)[0], 0
        for J, out in zip(self.J, self.out):
            left = key - np.linalg.lstsq(rows[J].T, key, rcond=None)[0] @ rows[J]
            for h in out:
                weight = np.linalg.solve(rows[[h, *J]].T, key)[0]
                worst = max(worst, abs(weight) ** 2 * (abs(rows[h]) ** 2).sum() / (abs(left) ** 2).sum())
        return worst


if __name__ == "__main__":
    ok = True
    print("T of N | bound | roots of unity | the search from 40 starts: best value, whether all end within 1% of it | the stored points, by the definition")
    for (T, N), z in POINTS.items():
        cell = Cell(T, N)
        with Pool(4) as pool:
            found = pool.map(cell.search, range(40))
        best, roots, bound = min(found), np.exp(2j * np.pi * np.arange(N) / N), T * (N - T + 1) / N
        circle, stored = cell.direct(roots), cell.direct(z)
        print("%d of %d | %.2f | %.3g, 2^%.1f | %.3g, %s | %.3g, 2^%.2f" % (T, N, bound, circle, log2(circle), best, max(found) < 1.01 * best, stored, log2(stored)))
        same = all(abs(np.exp(cell.logs(x)[0].max()) / cell.direct(x) - 1) < 1e-9 for x in (z, roots))
        control = abs(np.exp(cell.logs(z, True)[0].max()) / stored - 1) > 0.1
        ok = ok and same and control and bound * (1 - 1e-9) <= min(best, stored) and stored < min(1.002 * best, circle)
        print("   the formula equals the definition: %s; control, the variance of a share on the circle in place of its own, differs: %s" % (same, control))
    ok = ok and abs(Cell(2, 4).direct(POINTS[2, 4]) - 1.5) < 1e-12
    print("all checks and controls hold" if ok else "FAILED")
