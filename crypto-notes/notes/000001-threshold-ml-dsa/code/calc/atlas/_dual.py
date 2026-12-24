"""The least rejection constant of one party whose accepted piece is seen through extra Gaussian noise.

This is the dual of proofs/lower-bounds/reject-gap.md, section 6. For any polynomial q, a party whose shift is nu deviations of
its piece passes with chance at most E q(Z - nu)^2 / (E q(Z)^2 - sqrt(D) S), where D is the error in chi squared that the
proof allows and S^2 sums rho^(-j) times the squared Hermite coefficient j >= 1 of q^2. Any q gives a valid bound, and a local
search looks for the best one.
"""
import numpy as np
from scipy.optimize import minimize
from scipy.special import gammaln

_tables = {}


def product_table(degree):
    """c[j, a, b]: coefficient j of h_a h_b in the orthonormal Hermite basis."""
    if degree not in _tables:
        c = np.zeros((2 * degree + 1, degree + 1, degree + 1))
        for j in range(2 * degree + 1):
            for a in range(degree + 1):
                for b in range(degree + 1):
                    s, odd = divmod(a + b + j, 2)
                    if not odd and s >= max(a, b, j):
                        c[j, a, b] = np.exp(0.5 * (gammaln(a + 1) + gammaln(b + 1) + gammaln(j + 1))
                                            - gammaln(s - a + 1) - gammaln(s - b + 1) - gammaln(s - j + 1))
        _tables[degree] = c
    return _tables[degree]


def ln_constant(nu, rho, log2_error):
    """A lower bound on ln M = ln(1 / pass chance) of one party."""
    degree = 36 if rho > 0.45 else 22
    c, j, k = product_table(degree), np.arange(2 * degree + 1), np.arange(degree + 1)
    shifted = (-1.0)**j * np.exp(j * np.log(nu) - 0.5 * gammaln(j + 1))  # E h_j(Z - nu)
    weight = np.exp(-j * np.log(rho))
    weight[0] = 0
    root = 2.0**(log2_error / 2)

    def value(a):
        a = np.clip(a, -300, 30)
        q = np.exp(a - a.max())
        half = c @ q
        square, slope = half @ q, 2 * half * q[None, :]
        top, norm = shifted @ square, np.sqrt(weight @ (square * square))
        bottom = square[0] - root * norm
        if bottom <= 1e-12 * square[0] or top <= 0:  # outside the range where the bound says anything: move back
            return 10 + np.log(root * norm / square[0]), ((weight * square) @ slope) / norm**2 - slope[0] / square[0]
        return np.log(top / bottom), (shifted @ slope) / top - (slope[0] - root * ((weight * square) @ slope) / norm) / bottom

    starts = [k * np.log(theta / 2) - 0.5 * gammaln(k + 1) - damp * k * k for theta in (0.3, 1, 2, 4, 6) for damp in (0.0, 0.05, 0.2)]
    rough = sorted((minimize(value, a, jac=True, method="L-BFGS-B", options=dict(maxiter=400)) for a in starts), key=lambda r: r.fun)
    fine = [minimize(value, r.x, jac=True, method="L-BFGS-B", options=dict(maxiter=6000, maxfun=12000, ftol=1e-15, gtol=1e-11)) for r in rough[:3]]
    return -min(0.0, *(r.fun for r in fine))
