"""The variances of Glaze's key for N > T (proofs/glaze.md, Table 3a), in units of rho^2: alpha for a piece and alpha_g
for the noise of a group of g parties. From T = 13 on the key is recentred, with a public noise of variance ALPHA_0."""
from fractions import Fraction
from math import comb

import numpy as np

ALPHA_0 = Fraction(100)
ROWS = {
    (5, 7): "3.703; 11.53, 6.393",
    (6, 9): "4.836; 38.7, 11.95, 21.37",
    (7, 10): "5.026; 20.09, 15.13, 19.52",
    (8, 12): "6.701; 48.3, 23.83, 69.04, 27.44",
    (9, 13): "6.746; 30.42, 28.65, 60.75, 28.86",
    (11, 15): "6.828; 22.73, 34.7, 56.03, 30.06",
    (13, 19): "10.17; 56.25, 73.44, 300.4, 244, 184.3, 65.51",
    (14, 20): "10.21; 47.94, 80.72, 276.5, 253.5, 183.3, 65.95",
    (17, 25): "13.63; 87.2, 144.8, 927.6, 986.8, 1347, 917.8, 433.2, 115.5",
}


def read(text):
    alpha, noise = text.split(";")
    return Fraction(alpha), [Fraction(v) for v in noise.split(",")]


def recentred(t, n):
    return n > t >= 13


def budget(t, n, alpha, noise, with_u0):
    assert len(noise) == n - t
    return 1 / alpha + sum(comb(n - t + 1, g + 1) / v for g, v in enumerate(noise)) + (1 / ALPHA_0 if with_u0 else 0)


def fit(t, n, alpha, noise, with_u0=False, signers=None):
    """Least-squares weights of a share on the sums of a party's own estimates, by the size g of a group and the number of
    further signers in it, for a set of that many signers (T by default). Returns the variance that is left, in units of
    rho^2, the list of (g, further signers) and the weights; u_0 comes last, as (0, 0). To a party, u_0 is the sum of its
    own pieces under the public noise and the C(N - 1, T - 2) pieces that it lacks."""
    s = signers or t
    f, alpha = t - 1, float(alpha)
    a_s = [a for a in range(min(f, s - 1) + 1) if 0 <= f - a <= n - s]
    cnt = np.array([comb(s - 1, a) * comb(n - s, f - a) for a in a_s], float)
    share = np.array([1 / (s - a) for a in a_s])
    kinds, feats, var = [], [], []
    for g, v in enumerate(noise, start=1):
        for inside in range(g):
            out = g - 1 - inside
            if inside <= s - 1 and out <= n - s:
                kinds.append((g, inside))
                feats.append([comb(s - 1 - a, inside) * comb(n - s - (f - a), out) for a in a_s])
                var.append(comb(s - 1, inside) * comb(n - s, out) * float(v))
    if with_u0:
        kinds.append((0, 0))
        feats.append([1] * len(a_s))
        var.append(float(ALPHA_0) + alpha * comb(n - 1, t - 2))
    sq = np.sqrt(alpha * cnt)
    m = np.vstack([(np.array(feats, float) * sq).T, np.diag(np.sqrt(var))])
    y = np.concatenate([share * sq, np.zeros(len(var))])
    sc = np.linalg.norm(m, axis=0)
    w = np.linalg.lstsq(m / sc, y, rcond=None)[0]
    return float(((m / sc @ w - y) ** 2).sum()), kinds, w / sc


def rest(t, n, alpha, noise, with_u0=False, signers=None):
    """The least variance of share less estimates, in units of rho^2."""
    return fit(t, n, alpha, noise, with_u0, signers)[0]
