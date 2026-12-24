"""Helped Gyre: a number of passes that gives the key, if the coordinator may flip the sign of the test that gives wrap.

Run: python3 attacks-gyre-helped-signs.py
The play experiments/attacks-gyre-helped/tests/named_signs.rs shows on the crate that each pass then tells, at each of
the 1,536 places, whether 16 c s2 lies below the public gap D - psi'. This script counts what such sides give. It
plays no protocol. D is uniform modulo q, so a gap lies within 16 r of zero with chance 32 r / q. The script draws the
places with r = 64, each with a row of a challenge of its own, since few passes hold two such places of one
polynomial. A linear program looks for the polynomial that meets all sides with the most room. Five polynomials of
s2 give s1 from t, and the gain is a forgery. An attempt passes with chance 0.181. The count is an upper bound, since
the script only rounds, and never uses the sixth row of t to mend an error.
Controls: fewer passes, at which this plain rounding leaves errors, and sides drawn at random, as when nothing shows.
"""
import scipy.sparse as sparse
from scipy.optimize import linprog

from _mldsa65 import *

REACH, RATE = 64, 0.181


def polynomial(s, passes, rng, shown):
    """The program's guess of one polynomial s from the sides of so many passes."""
    n = rng.poisson(passes * N * 32 * REACH / Q)
    columns, signs = np.argsort(rng.random((n, N)), axis=1)[:, :TAU], rng.choice([-1, 1], (n, TAU))
    gap = rng.integers(-16 * REACH, 16 * REACH, n)
    below = 16 * (signs * s[columns]).sum(1) < gap if shown else rng.random(n) < 0.5
    # c s is an integer: it is at most ceil(gap / 16) - 1 if it lies below, and at least ceil(gap / 16) if not.
    side, edge = np.where(below, 1, -1), -(-gap // 16) - 0.5
    rows = sparse.csr_matrix(((signs * side[:, None]).ravel().astype(float), (np.repeat(np.arange(n), TAU), columns.ravel())), shape=(n, N))
    found = linprog(np.r_[np.zeros(N), -1], A_ub=sparse.hstack([rows, np.ones((n, 1))]).tocsr(), b_ub=side * edge,
                    bounds=[(-4.4, 4.4)] * N + [(None, None)], method="highs-ipm")
    return np.rint(found.x[:N]).astype(np.int64)


def play(log_passes, seed, shown=True):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    s2 = np.array([polynomial(key.s2[r], 2 ** log_passes, rng, shown) for r in range(L)])
    right = ntt((key.t[:L] - s2) % Q)
    s1 = centre(intt(np.array([solve(key.A[:L, :, p], right[:, p])[0] for p in range(N)]).T))
    return int((s2 != key.s2[:L]).sum()), forges(key.pk, s1, rng)


for kind, log_passes, seed, shown in [("event", 19, 1, True), ("event", 19, 2, True), ("control", 18, 1, True),
                                      ("control", 17, 1, True), ("control", 19, 1, False)]:
    wrong, got = play(log_passes, seed, shown)
    text = f"2^{log_passes} passes, 2^{log_passes - np.log2(RATE):.1f} attempts, seed {seed}" + ("" if shown else ", random sides")
    report(kind, f"{text}: {wrong} of 1,280 values of s2 wrong", got, ("forgery", "no forgery"))
