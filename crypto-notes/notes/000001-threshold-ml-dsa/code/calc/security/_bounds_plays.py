"""Shared steps of the scripts attacks-bounds-*.py: challenges in batches, sums in the ring over the reals, and the way from a block to the key."""
import numba
import numpy as np
from scipy import fft

from _stock65 import *

_TWIST = np.exp(1j * np.pi * np.arange(N // 2) / N)


def values(a):
    """The values at 128 complex roots of X^256 + 1, one of each conjugate pair. At each of them X^128 is i."""
    return fft.ifft((a[..., :N // 2] + 1j * a[..., N // 2:]) * _TWIST, norm="forward", overwrite_x=True)


def coefficients(v):
    a = fft.fft(v, norm="forward") / _TWIST
    return np.concatenate([a.real, a.imag], axis=-1)


_ZETA = np.array([pow(1753, int(format(i, "08b")[::-1], 2), Q) for i in range(N)], np.int64)


@numba.njit
def _apply(A, y):
    out = np.zeros((len(y), len(A), N), np.int64)
    for n in range(len(y)):
        for x in y[n]:  # the transform of FIPS 204, Algorithm 41
            m, size = 0, 128
            while size:
                for start in range(0, N, 2 * size):
                    m += 1
                    for j in range(start, start + size):
                        t = _ZETA[m] * x[j + size] % Q
                        x[j + size], x[j] = (x[j] - t) % Q, (x[j] + t) % Q
                size //= 2
        for r in range(len(A)):
            x = out[n, r]
            for j in range(y.shape[1]):
                x += A[r, j] * y[n, j]
            x %= Q
            m, size = N, 1
            while size < N:  # its inverse, Algorithm 42
                for start in range(0, N, 2 * size):
                    m -= 1
                    for j in range(start, start + size):
                        t = x[j]
                        x[j], x[j + size] = (t + x[j + size]) % Q, (Q - _ZETA[m]) * ((t - x[j + size]) % Q) % Q
                size *= 2
            x[:] = x * 8347681 % Q
    return out


def apply_many(A, y):
    """A y for a batch of vectors y."""
    return _apply(A, np.ascontiguousarray(y % Q, np.int64))


def stock_tests(key, messages, y):
    """The tests of FIPS 204's signing loop on a batch of given nonces. Gives the places that pass, with hash, challenge, response and hint."""
    w = apply_many(key.A, y)
    hashed = [challenge(message_hash(key.pk, m), x) for m, x in zip(messages, high(w))]
    c = np.array([x[1] for x in hashed])
    top = lambda a: np.abs(a).max((1, 2))
    z = y + times(c, key.s1)
    at = np.flatnonzero(top(z) < GAMMA1 - BETA)
    r = w[at] - times(c[at], key.s2)
    r1, r0 = decompose(r)
    low = top(r0) < GAMMA2 - BETA
    at, r, r1 = at[low], r[low], r1[low]
    ct0 = times(c[at], key.t0)
    h = (high(r + ct0) != r1).astype(np.int64)
    good = (top(ct0) < GAMMA2) & (h.sum((1, 2)) <= OMEGA)
    return at[good], [hashed[i][0] for i in at[good]], c[at[good]], z[at[good]], h[good]


@numba.njit
def _in_ball(draws, signs):
    c = np.zeros((len(draws), N), np.int64)
    for j in range(len(draws)):
        for e in range(draws.shape[1]):
            i = N - draws.shape[1] + e
            k = int(draws[j, e] * (i + 1))
            c[j, i], c[j, k] = c[j, k], signs[j, e]
    return c


def challenges(rng, count, tau=TAU):
    """Uniform challenges of weight tau, by the shuffle of SampleInBall. A seeded generator stands for the hash."""
    return _in_ball(rng.random((count, tau)), rng.integers(0, 2, (count, tau)) * 2 - 1)


def times(c, s):
    """c s over the integers, for a batch of challenges (count, 256) and a block (rows, 256) of short polynomials."""
    return np.rint(coefficients(values(c)[:, None, :] * values(s)[None])).astype(np.int64)


class Sums:
    """The sums of c* x and of c* c over looks x = noise + c s, at the complex roots."""

    def __init__(a, rows):
        a.top, a.bottom, a.count = np.zeros((rows, N // 2), complex), np.zeros(N // 2), 0

    def add(a, c, x):
        v = values(c)
        a.top += np.einsum("jn,jrn->rn", v.conj(), values(x))
        a.bottom += (np.abs(v) ** 2).sum(0)
        a.count += len(c)

    def mean(a, tau=TAU):
        return coefficients(a.top) / (tau * a.count)

    def least_squares(a):
        return coefficients(a.top / a.bottom)


def preimage(A, b, rows):
    """The x with A x = b on five rows, at each root modulo q. A zero pivot gives a wrong result."""
    M = np.concatenate([A[rows], ntt(b[rows])[:, None]], axis=1)
    for i in range(L):
        M[i] = M[i] * inverse(M[i, i]) % Q
        for j in range(L):
            if j != i:
                M[j] = (M[j] - M[j, i] * M[i]) % Q
    return centre(intt(M[:, L]))


def key_from(pk, v):
    """s1 from an estimate of v = s2 - t0, by A s1 = t1 2^d - v. It tries each choice of five rows and keeps a short result."""
    A, b = expand_a(pk[:32]), (unpack(pk[32:], 10).reshape(K, N) << D) - np.asarray(v, dtype=np.int64)
    for out in range(K):
        s1 = preimage(A, b, [r for r in range(K) if r != out])
        if np.abs(s1).max() <= 1000:
            return s1
    return None


def share(estimate, truth):
    """The part of the truth in an estimate, and the deviation of the rest."""
    a = (estimate * truth).sum() / (truth * truth).sum()
    return a, (estimate - a * truth).std()


failed = []


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text, flush=True)
    if not holds:
        failed.append(text)


def done():
    print("all checks hold" if not failed else "a check failed")
    sys.exit(1 if failed else 0)
