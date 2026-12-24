"""The caps of the ranked pick (proofs/ranked-pick.md): the bounds on the lost mass, and the fit of the caps."""
import numpy as np
from scipy.special import gammaln, logsumexp
from scipy.stats import norm

CAP0, CAP1, CAPC = 181888, 3184000000, 1250          # key test and challenge filter of specs/moulin-signing.md
VAR = 472433829120                                   # variance of a nonce coordinate
WORST = 49 * CAP0 + 2 * (CAPC * CAP1) ** 0.5         # bound on |c s|^2 for a challenge that passes the filter
RATIO = (49 * CAP0 / WORST) ** 0.5                   # mean shift over challenges, in units of B
PEAK = 1 + (254 * CAP1) ** 0.5 / CAP0                # the largest value of Gamma' at a root, in units of cap_0
FILTER = 0.694                                       # share of challenges that pass the filter
_x = np.linspace(1e-3, 14, 140000)
KAPPA = float((np.log1p(49 / 256 * (np.cosh(_x) - 1)) / (49 / 512 * _x * _x)).max())
bound = lambda g1: 2 * g1 * (WORST / VAR) ** 0.5     # B at the scales (g1, 4 g1)
GRID = np.arange(0, 2601) * 0.005                    # caps, in units of B
log_choose = lambda n, k: gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)


def log_moment(s, peak=PEAK):
    """ln E exp(s Q) for Q = |u|^2 over its mean at cap_0, with one conjugate pair of roots at peak and 127 pairs level."""
    return -np.log1p(-s * peak / 128) - 127 * np.log1p(-s * (128 - peak) / (127 * 128))


def one_score(tau, b):
    """E (e^theta - e^tau)_+ for a normal score of deviation b and mean -b^2/2."""
    return norm.sf(tau / b - b / 2) - np.exp(tau) * norm.sf(tau / b + b / 2)


def lost(b, J, form="tilt", ratio=RATIO, centre=0.0, peak=PEAK, tau=None):
    """ln of a bound on E (e^theta_(i) - e^tau)_+, one row for each rank i and one column for each cap tau.

    tilt: the whole mass e^theta above the cap, by a shift of the nonce that raises each score by at most b^2.
    tail: Chernoff's bound on the tail, integrated above the cap; centre is a bound on the mean of a score."""
    tau = GRID * b if tau is None else np.asarray(tau, dtype=float)
    out = np.empty((J, len(tau)))
    out[0] = np.log(J) + np.log(np.maximum(one_score(tau, b), 1e-300))
    for i in range(2, J + 1):
        s = np.linspace(0, 128 / peak, 802)[1:-1]
        lam = np.sqrt(2 * s / (i * KAPPA)) / (ratio * b)
        sets = log_choose(J, i) - i * np.log(FILTER)
        if form == "tilt":
            out[i - 1] = sets + np.minimum((log_moment(s, peak) - i * lam * (tau[:, None] - b * b)).min(1), 0)
        else:
            s, lam = s[i * lam > 1.01], lam[i * lam > 1.01]
            out[i - 1] = sets + tau + (log_moment(s, peak) - i * lam * (tau[:, None] - centre) - np.log(i * lam - 1)).min(1)
    return out


def fit(b, J, bits=70, over="J", table=None, **how):
    """The caps of least sum whose lost masses add up to 2^-bits, after division by J or by Z. Gives M and the caps."""
    table, tau = lost(b, J, **how) if table is None else table, GRID * b
    pick = lambda weight: np.argmin(np.exp(tau) + np.exp(np.minimum(table + weight, 50)), axis=1)
    lo, hi = 0.0, 140.0
    for _ in range(50):
        mid = (lo + hi) / 2
        k = pick(mid)
        total = logsumexp(table[np.arange(J), k]) - np.log(J if over == "J" else np.exp(tau[k]).sum())
        lo, hi = (mid, hi) if total > -bits * np.log(2) else (lo, mid)
    return float(np.exp(tau[pick(hi)]).mean()), tau[pick(hi)]


def delta(b, caps, **how):
    """log2 of the bound on delta_0 at given caps, and of its part from ranks 2 and up."""
    table = np.diag(lost(b, len(caps), tau=caps, **how)) - np.log(np.exp(caps).sum())
    return logsumexp(table) / np.log(2), (logsumexp(table[1:]) / np.log(2) if len(caps) > 1 else -np.inf)
