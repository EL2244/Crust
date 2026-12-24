"""Two ways from t = A s1 + s2 and a noisy real guess of s2 to s1, by linear algebra modulo q alone. A is in the transformed domain."""
import numpy as np

from _mldsa65 import K, L, N, Q, centre, intt, ntt, solve


def _from_rows(A, y, rows):
    return centre(intt(np.array([solve(A[rows, :, p], y[rows, p])[0] for p in range(N)]).T))


def by_rounding(A, t, guess):
    """Rounds the guess and leaves out one of the six polynomials. The first short s1, or None."""
    y = ntt(t - np.rint(guess).astype(np.int64))
    tries = (_from_rows(A, y, [r for r in range(K) if r != out]) for out in range(K))
    return next((s1 for s1 in tries if abs(s1).max() < 1000), None)


def by_erasures(A, t, guess, lost=250):
    """Takes the coefficients that lie farthest from an integer as unknowns of the 256 equations that s1 does not enter. None if these have no solution."""
    s2 = np.rint(guess).astype(np.int64)
    h = np.array([np.append(solve(A[:L, :, p].T, -A[L, :, p])[0], 1) for p in range(N)]).T  # h A = 0 at each root
    places, monomials = np.argsort(-abs(guess - s2).ravel())[:lost], ntt(np.eye(N, dtype=np.int64))
    d, fits = solve(np.array([h[i // N] * monomials[i % N] % Q for i in places]).T, (h * ntt(t - s2) % Q).sum(0))
    if not fits:
        return None
    s2.ravel()[places] += centre(d)
    return _from_rows(A, ntt(t - s2), list(range(L)))
