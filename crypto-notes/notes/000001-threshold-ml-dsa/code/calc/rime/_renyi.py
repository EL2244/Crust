"""The cost of rejection in Renyi divergence, and the smoothing bound."""
from dataclasses import dataclass
from math import exp, lgamma, log, pi, sqrt

import numpy as np
from scipy.special import erfcx

from _keycheck import E0_CAP, denominator
from _mldsa import Q
from _steer import FILTER

# The smoothing width of block 2, by parameter set and ratio of the nonce's variances.
WIDTH = {(44, 4): 930, (65, 32): 1183, (65, 16): 1390, (87, 32): 941, (87, 16): 1110}
D0 = 2.0**-58  # the accept test's error
EPS = 2.0**-110  # the smoothing error


@dataclass
class Row:
    ps: object
    t: int
    n: int
    dist: object  # None, or the two variances of a Gaussian piece
    k: int
    v: int
    hidden: int
    ell: int  # Z ln M
    nom: int
    nu: int
    off: int  # minus the key check's bound, in units of 2^-30
    nb: int
    ratio: int = 32
    size: int = None  # parties in a signer set, where a variant lets more than T sign

    @property
    def signers(self): return self.size or self.t
    @property
    def d(self): return denominator(self.t, self.n, self.size)
    @property
    def z(self): return 2 * self.ratio * self.d**2 * self.v
    @property
    def ln_m(self): return self.ell / self.z
    @property
    def b0(self): return sqrt(2 * self.nom / self.z)
    @property
    def o(self): return -self.off / 2**30

    def line(self):
        dist = (0, 0) if self.dist is None else [round(256 * x) for x in self.dist]
        return " ".join(map(str, (self.t, self.n, *dist, self.k, self.v, self.hidden, self.ell, self.nom,
                                  self.nu, self.off, self.nb)))


def mills(x): return sqrt(pi / 2) * erfcx(x / sqrt(2))


def tails(b, ln_m, a, theta):
    """ln of E[S+] and of M g(b) for S = b G / sqrt(1 - theta) + b^2/2 - ln M."""
    chi, bp = (ln_m - b * b / 2) / b * sqrt(1 - theta), b / sqrt(1 - theta)
    ln_phi, psi = -chi * chi / 2 - log(2 * pi) / 2, 1 - chi * mills(chi)
    return ln_phi + np.log(bp * psi), ln_phi + np.log(mills(chi + a * bp) - mills(chi) + a * bp * psi)


def x_max(row):
    e0, cap = E0_CAP[row.ps.name]
    m0, r = row.o / row.nu, sqrt(2 * FILTER[row.ps.name] / e0)
    return m0 + r * (cap - m0) + (1 - r) * 0.01 / row.nu + 2.0**-20


def cost(row, a=4096, log_qs=64, picks=8, cells=1 << 14, width=None):
    """Lambda and its parts. The supremum in the mean cost is bounded above on a grid of cells."""
    theta, m, xm = (width or WIDTH[row.ps.name, row.ratio]) ** 2 / row.v, exp(row.ln_m), x_max(row)
    b_max = row.b0 * sqrt(xm)
    x = xm * np.arange(cells + 1) / cells
    with np.errstate(all="ignore"):
        ln_g = tails(row.b0 * np.sqrt(x[1:]), row.ln_m, a, theta)[1] - row.ln_m
    g_bar = picks * exp(row.o + 0.01 + np.nanmax(ln_g - row.nu * x[:-1]))
    ln_plus, ln_mg = tails(b_max, row.ln_m, a, theta)
    clip = exp(ln_plus) + m * D0
    flag = 3 * EPS + clip
    f_flag = a * a * flag * flag / (2 * (m - 1)) * exp(min(a * flag * max(1, 1 / (m - 1)), 700))
    f_rel = exp(min(2 * a * clip, 700)) * (exp(ln_mg) + a * a * D0 * D0 * m * m * exp(b_max**2) / 2)
    psi = max(h * m ** (1 - h) for h in range(1, row.signers + 1))
    rel = psi * exp(min(256 * row.signers * f_rel + 2 * a * clip, 700)) * (g_bar + 3 * a * a * D0 * D0)
    lam = 2.0**log_qs * row.k * (rel + row.signers * (f_flag + 2 * a * EPS))
    return dict(lam=lam, m=m, b_max=b_max, f_flag=f_flag, f_rel=f_rel, g_bar=g_bar, clip=clip,
                cond=m * exp(b_max**2), theta=theta)


def p0(ps):
    """A lower bound on the chance that one of eight uniform challenges passes the filter."""
    return 1 - (254 * ps.tau * (ps.tau - 1) / (510 * FILTER[ps.name])) ** 8


def ln_theta(s):
    """ln of the sum over the integers x of exp(-pi x^2 / s^2)."""
    if s > 1:
        return log(s) + np.log1p(2 * sum(exp(-pi * s * s * j * j) for j in range(1, 6)))
    return np.log1p(2 * sum(exp(-pi * j * j / (s * s)) for j in range(1, 6)))


def ln_tail(c):
    """ln(1 + T(c)) for Banaszczyk's tail bound in dimension 256."""
    x = 256 * (log(c * sqrt(2 * pi * np.e)) - pi * c * c)
    return -np.log1p(-exp(x)) if x < 0 else np.inf


def ln_ideal(s, j):
    """An upper bound on ln of the Gaussian mass, at width s, of an ideal lattice of norm q^j."""
    r, grid = Q ** (j / 256), np.linspace(0.4, 3, 261)
    best = (256 - j) * ln_theta(s) + j * ln_theta(s / Q)
    for c in grid:
        s1, s2 = r / (16 * c), 16 * c * r  # widths at which the two tail bounds take the value T(c)
        best = min(best, ln_tail(c) + 256 * max(log(s / s1), 0), ln_tail(c) + 256 * log(max(s, s2) / r))
    if r / (16 * s) > 0.4:
        best = min(best, ln_tail(r / (16 * s)))
    if s / (16 * r) > 0.4:
        best = min(best, ln_tail(s / (16 * r)) + 256 * log(s / r))
    return best


def log2_dual_mean(ps, width, ratio=32):
    """log2 of a bound on the mean, over uniform A, of the dual sum at deviations (sqrt(ratio) width, width)."""
    s1, s2, terms = Q / (sqrt(2 * pi * ratio) * width), Q / (sqrt(2 * pi) * width), []
    for j in range(256):
        r2 = ps.k * ln_ideal(s2, j)
        ln_r2 = r2 + log(-np.expm1(-r2)) if r2 > 0 else -np.inf
        choose = lgamma(257) - lgamma(j + 1) - lgamma(257 - j)
        terms.append(choose + ps.l * (ln_ideal(s1, j) - (256 - j) * log(Q)) + ln_r2)
    top = max(terms)
    return (top + log(sum(exp(x - top) for x in terms))) / log(2)
