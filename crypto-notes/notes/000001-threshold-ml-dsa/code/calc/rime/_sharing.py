"""Squared lengths of shares, in units of the variance that the hidden piece keeps."""
import itertools
import math
from fractions import Fraction
import numpy as np


def whole(t, n):
    return math.comb(n - 1, t - 1)


def even(t, n, signers=None):
    s = signers or t
    return sum(math.comb(n - s, j) * math.comb(s - 1, t - 1 - j) / (s - (t - 1 - j))**2 for j in range(t) if j <= n - s)


def best(t, n, power=1):
    """The squared factorization norm of W[(S, i), U] = [i not in U] / |S - U|, by the eigenspaces of the Johnson scheme."""
    f, C = t - 1, math.comb

    def gram(d):  # the entry of W^T W for two sets that differ in d places
        total = 0
        for a, b, c in itertools.product(range(f - d + 1), range(d + 1), range(d + 1)):
            h = t - a - b - c
            if 1 <= h <= n - f - d:
                total += Fraction(C(f - d, a) * C(d, b) * C(d, c) * C(n - f - d, h) * h, ((h + c) * (h + b))**power)
        return total

    g, trace = [gram(d) for d in range(min(f, n - f) + 1)], 0
    for j in range(min(f, n - f) + 1):
        value = sum(g[d] * (-1)**h * C(j, h) * C(f - j, d - h) * C(n - f - j, d - h) for d in range(len(g)) for h in range(min(d, j) + 1))
        trace += (C(n, j) - (C(n, j - 1) if j else 0)) * math.sqrt(max(value, 0))
    return trace**2 / (C(n, t) * t * C(n, f))


def best_by_matrix(t, n):
    sets = list(itertools.combinations(range(n), t - 1))
    W = np.array([[(i not in U) / len(set(S) - set(U)) for U in sets] for S in itertools.combinations(range(n), t) for i in S])
    return np.linalg.svd(W, compute_uv=False).sum()**2 / W.size


class Pieces:
    """Party 0 signs with parties 1 to signers - 1. prior is a piece's variance, and pair and own are those of noises (None: no such estimate)."""

    def __init__(self, t, n, signers=None):
        self.t, self.n, self.s = t, n, signers or t
        self.sets = list(itertools.combinations(range(n), t - 1))
        S = set(range(self.s))
        self.w = np.array([(0 not in U) / len(S - set(U)) for U in self.sets])

    def sums(self, group):
        return np.array([float(not set(group) & set(U)) for U in self.sets])

    def kept(self, prior, pair, own):
        m = self.n - self.t + 1
        return 1 / (1 / prior + (math.comb(m, 2) / pair if pair else 0) + (m / own if own else 0))

    def rest(self, prior, pair, own, public=False, weights=None):
        """The variance of the share less its estimate, from the signer's own estimates or from those of all parties."""
        groups = [(g, pair) for g in itertools.combinations(range(self.n), 2) if pair and (public or 0 in g)]
        groups += [((i,), own) for i in range(self.n) if own and (public or i == 0)]
        B, noise = np.array([self.sums(g) for g, v in groups]), np.array([v for g, v in groups])
        if weights is None:
            a = np.linalg.solve(prior * B @ B.T + np.diag(noise), prior * B @ self.w)
        else:
            a = np.array([weights[2] if len(g) == 1 else weights[g[1] < self.s] for g, v in groups])
        return prior * ((self.w - a @ B)**2).sum() + (a * a * noise).sum()


def with_estimates(r, signers=None, printed=True):
    """e for a row with estimates: the energy of the rest over that of a piece at the width that it keeps."""
    P, x, top, bottom = Pieces(r.t, r.n, signers), r.more, 0, 0
    k, l = (6, 5) if r.level == 65 else (8, 7)
    for block, scale, weight in ((0, 1, l / 32), (1, 16, k)):
        pair, own = x[block] / scale or None, x[4 + block] / scale or None
        w = [x[2] / 2**16 / r.L, x[3] / 2**16 / r.L, x[6] / 2**16 / r.L] if printed else None
        top += weight * P.rest(r.var[block], pair, own, weights=w)
        bottom += weight * P.kept(r.var[block], pair, own)
    return top / bottom
