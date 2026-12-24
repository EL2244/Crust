"""A reader's weights on the first eigenspaces only: the share of the bound G that they reach, and the releases that they take (proofs/lower-bounds/epochs.md, section 4).

Run: python3 renewal_cut_weights.py   (a few seconds)
The weights are the sum over 1 <= k <= K of (d_k / o_k) P_k a_r, on the projections of renewal_bound.py. For parts of mean square v the estimate of an epoch errs by a
mean square of at most v / G_K, with G_K = (o_1 + .. + o_K)^2, and the errors have mean zero over the read set. Part 2 tests both on whole matrices.
Releases are counted as in part 4 of renewal_bound.py, until the noise of the estimate is down to rho^2, on the second part of row 143. The count is rough: noise is
normal, each challenge has its mean size, and the reader knows the nonces of read signers and spreads its releases over all sets at the best rates, or at random.
"""
import sys
from itertools import combinations
from math import log2, sqrt

import numpy as np

from _glaze_groups import ROWS
from renewal_bound import C, G, check, checks, o_, parts, weights


def cut(T, N, r, K):
    """The weights mu(t) on the differences of the sets with t unread signers, scaled to the sum one over all sets, and the counts of these sets."""
    o, proj, _ = parts(T, N, r)
    mu = {T - a: sum(float(p[0, a]) * d / o[k] for k, (d, p) in enumerate(proj) if 1 <= k <= K and o[k]) for e, a in proj[0][1] if not e}
    sets = {t: C(N - r, t) * C(r, T - t) for t in mu}
    total = sum(mu[t] * sets[t] for t in mu)
    return {t: mu[t] / total for t in mu}, sets


picked = lambda mu, sets: sum(abs(mu[t]) * sets[t] * sqrt(t) for t in mu) ** 2
at_random = lambda mu, sets: sum(sets.values()) * sum(mu[t] ** 2 * sets[t] * t for t in mu)
reach = lambda T, N, r, K: o_(T, N, r)[1:K + 1].sum() ** 2


def whole(T, N, r, K, scaled=True):
    """On whole matrices, with a row for each set and signer and a column for each read set: one over the largest mean square error for parts of mean square one,
    the units of releases on picked sets, and the largest miss in three identities (weight one on the key, one weight for a set, mean zero over the read sets)."""
    Us = [set(u) for u in combinations(range(N), r)]
    places = [(set(s), i) for s in combinations(range(N), T) for i in s]
    a = np.array([[0 if i in u else 1 / len(s - u) for u in Us] for s, i in places])
    w, v = np.linalg.eigh(np.array([[len(x & y) == r - 1 for y in Us] for x in Us], float))
    spaces = [v[:, np.round(w, 6) == y] for y in sorted(set(np.round(w, 6)), reverse=True)][1:K + 1]
    factor = lambda b: sqrt(b.shape[1] * len(Us)) / np.linalg.norm(a[0] @ b) if scaled else 1  # d_k / o_k
    x = sum(factor(b) * (a @ b) @ b.T for b in spaces)
    on_key = (x * a).sum(0)
    x = x / on_key.mean()
    mine = [x[T * y:T * y + T, 0][a[T * y:T * y + T, 0] > 0] for y in range(len(places) // T)]  # the weights on the unread signers of each set
    miss = max(np.ptp(on_key) / on_key.mean(), max(np.ptp(y) for y in mine) / abs(x).max(), abs(x.mean(1)).max() / abs(x).max())
    return len(Us) / (len(places) * np.linalg.norm(x, 2) ** 2), sum(abs(y[0]) * sqrt(len(y)) for y in mine) ** 2, miss


if __name__ == "__main__":
    row = next(r for r in ROWS if r.no == 143)
    T, N = row.t, row.n
    unit = log2(row.dev2 ** 2 / (row.fmt.tau * T * (row.rho[1] / 1000) ** 2))
    print("1. %d of %d, with the unit 2^%.1f. Reads | for K = 1, 2, ..: share of G; log2 of the releases on picked sets; on random sets" % (T, N, unit))
    for r in (16, 15, 12, 8, 4):
        print("   %d | %s" % (r, " | ".join("%d: %.4f; %.1f; %.1f" % (K, reach(T, N, r, K) / G(T, N, r), unit + log2(picked(*cut(T, N, r, K))), unit + log2(at_random(*cut(T, N, r, K))))
                                           for K in range(1, N) if o_(T, N, r)[K] > 0)))
    print("   signs of the weights on all spaces, from the fewest unread signers up: %s" % "; ".join("%d: %s" % (r, "".join("+-0"[(x < 0) + 2 * (x == 0)] for _, x in sorted(cut(T, N, r, N)[0].items()))) for r in (16, 15, 12, 8, 4)))
    check("with all spaces the weights are those of renewal_bound.py", all(abs(cut(T, N, r, N)[0][t] - x) <= 1e-12 * abs(x) for r in (16, 15, 12, 8, 4) for t, x in weights(T, N, r)[0].items()))
    print("2. Whole matrices: T of N, reads, K | one over the largest error; G_K | units of releases; by the counts of sets | control, projections with no factor d_k / o_k")
    good, spoilt = True, True
    for T, N, r, K in ((4, 7, 3, 1), (4, 7, 3, 2), (4, 7, 3, 3), (5, 9, 3, 2), (5, 9, 4, 2), (5, 9, 4, 3), (7, 10, 4, 2), (7, 10, 5, 3), (7, 11, 5, 3), (7, 11, 5, 4)):
        (a, b, miss), c = whole(T, N, r, K), whole(T, N, r, K, False)[0]
        good &= abs(a / reach(T, N, r, K) - 1) < 1e-9 and abs(b / picked(*cut(T, N, r, K)) - 1) < 1e-9 and miss < 1e-9
        spoilt &= K == 1 or c < 0.9 * a
        print("   %d of %d, %d, %d | %.4f; %.4f | %.3f; %.3f | %.4f" % (T, N, r, K, a, reach(T, N, r, K), b, picked(*cut(T, N, r, K)), c))
    check("the weights reach G_K, take these releases and meet the three identities", good)
    check("control: from two spaces on, weights with no factor fall short by a tenth or more", spoilt)
    print("%d of %d checks hold" % (sum(checks), len(checks)))
    sys.exit(0 if all(checks) else 1)
