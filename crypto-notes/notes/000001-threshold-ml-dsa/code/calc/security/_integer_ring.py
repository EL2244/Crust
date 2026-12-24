"""Congruences in Z[X]/(X^256 + 1): inverses modulo a polynomial, the Chinese remainder theorem and rounding.

Inverses use Python integers and the tower of norms. All other polynomials are numpy arrays of integers.
Floats only choose which multiple of the modulus is taken off, so a congruence stays exact.
"""
import math

import numpy as np

N = 256
TWIST = np.exp(1j * np.pi * np.arange(N) / N)


def values(a):
    """The values at the complex roots of X^256 + 1."""
    return np.fft.fft(np.asarray(a, dtype=float) * TWIST, axis=-1)


def coefficients(v):
    return (np.fft.ifft(v, axis=-1) / TWIST).real


def times(a, b):
    """The exact product of two polynomials."""
    if np.linalg.norm(a.astype(float)) * np.linalg.norm(b.astype(float)) > 2.0**60:
        return np.array(_mul([int(x) for x in a], [int(x) for x in b]), dtype=object)
    f = np.append(np.convolve(a.astype(np.int64), b.astype(np.int64)), 0)
    return f[:N] - f[N:]


def round_off(a, d):
    """a - d round(a / d): the member of a's class modulo d whose quotient by d has all coefficients within 1/2."""
    for _ in range(3):
        a = a - times(d, np.rint(coefficients(values(a) / values(d))).astype(np.int64))
    return a


# Lists of Python integers. A product is one long multiplication.
def _mul(a, b):
    n = len(a)
    width = (max(map(abs, a)).bit_length() + max(map(abs, b)).bit_length() + n.bit_length() + 9) // 8
    shift = 1 << (8 * width - 1)
    join = lambda p: int.from_bytes(b"".join((x + shift).to_bytes(width, "little") for x in p), "little")
    ones = lambda k: int.from_bytes(shift.to_bytes(width, "little") * k, "little")
    f = ((join(a) - ones(n)) * (join(b) - ones(n)) + ones(2 * n)).to_bytes(2 * n * width, "little")
    c = [int.from_bytes(f[i * width:(i + 1) * width], "little") - shift for i in range(2 * n)]
    return [c[i] - c[i + n] for i in range(n)]


def _adjugate(d):
    """(norm, d') with d d' = norm, an integer. d(X) d(-X) lies in the subring in X^2."""
    if len(d) == 1:
        return d[0], [1]
    flipped = [-x if i % 2 else x for i, x in enumerate(d)]
    norm, x = _adjugate(_mul(d, flipped)[0::2])
    return norm, _mul([y for v in x for y in (v, 0)], flipped)


def inverse_modulo(f, d):
    """A short u with u f = 1 modulo d, or None if the norms of f and d share a factor."""
    (nf, af), (nd, ad) = _adjugate([int(x) for x in f]), _adjugate([int(x) for x in d])
    if math.gcd(nf, nd) != 1:
        return None
    k = pow(nf, -1, nd)
    u = [k * x % nd for x in af]
    quotient = [(2 * v + nd) // (2 * nd) for v in _mul(u, ad)]
    return np.array([x - y for x, y in zip(u, _mul([int(x) for x in d], quotient))], dtype=np.int64)


def odd_part(d):
    """d without its factors above 2. (1 - X)(1 + X + ... + X^255) = 2, and 1 - X^m is (1 - X)^m up to a unit for m a power of 2."""
    v, x, m = 0, d % 2, 1
    assert x.any()
    while x.sum() % 2 == 0:  # how often 1 + X divides d modulo 2
        x, v = np.cumsum(x) % 2, v + 1
    while v:
        if v & 1:
            d = times(d, (np.arange(N) % m == 0).astype(np.int64)) // 2
        v, m = v >> 1, 2 * m
    return d


class Congruences:
    """Joins facts a s = b modulo d on a vector s of polynomials. guess is the shortest solution that rounding finds."""

    def __init__(self):
        self.guess, self.modulus = None, None

    def add(self, a, b, d):
        """False if the fact is not used, since two norms share a factor."""
        d = odd_part(d)
        u = inverse_modulo(a, d)
        if u is None:
            return False
        new = np.array([round_off(times(u, round_off(p, d)), d) for p in b])
        if self.guess is None:
            self.guess, self.modulus = new, d
            return True
        v = inverse_modulo(round_off(self.modulus, d), d)
        if v is None:
            return False
        lifted = [x + times(self.modulus, round_off(times(v, round_off(y - x, d)), d)) for x, y in zip(self.guess, new)]
        self.modulus = times(self.modulus, d)
        self.guess = np.array([round_off(x, self.modulus) for x in lifted])
        return True
