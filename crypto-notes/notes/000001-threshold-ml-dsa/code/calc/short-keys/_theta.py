"""A bound on the mean over uniform A of the sum over v != 0 of exp(-2 pi^2 (s1^2 |A^T v/q|^2 + s2^2 |v/q|^2)), with
distances mod Z. For v that is nonzero at exactly s of the 256 roots mod q the images are uniform on an ideal. Theta sums
on ideal lattices are bounded by Banaszczyk's lemma, by monotonicity in the width and by Poisson summation."""
from math import e, exp, inf, lgamma, log, log1p, pi, sqrt

q, n = 8380417, 256


def log_beta(c):
    return n * (log(c * sqrt(2 * pi * e)) - pi * c * c)


def log_rho(lam, r):
    """ln of bounds on rho_r(L) and on rho_r(L without 0), for a lattice of minimum at least lam."""
    best, here = inf, lam / (r * sqrt(n))
    for i in range(3000):
        c = max(here, 0.40) + i / 1000
        if log_beta(c) < -1e-9:
            best = min(best, n * log(r * c * sqrt(n) / lam) - log1p(-exp(log_beta(c))))
    tail = log_beta(here) - log1p(-exp(log_beta(here))) if here > 0.3990 and log_beta(here) < 0 else inf
    return best, tail


def log_theta(s, sigma):
    r = q / (sigma * sqrt(2 * pi))
    direct, tail = log_rho(q ** ((n - s) / n), r)
    dual, _ = log_rho(q ** (s / n) / q, 1 / r)
    return min(direct, n * log(r) - (n - s) * log(q) + dual), tail


def dual_sum(s1, s2, rows=6, cols=5):
    """log2 of the bound."""
    terms = []
    for s in range(1, n + 1):
        (g, _), (f, tail) = log_theta(s, s1), log_theta(s, s2)
        full = min(rows * f, log(rows) + tail + (rows - 1) * f)
        terms.append(lgamma(n + 1) - lgamma(s + 1) - lgamma(n - s + 1) - cols * s * log(q) + cols * g + full)
    m = max(terms)
    return (m + log(sum(exp(t - m) for t in terms))) / log(2)
