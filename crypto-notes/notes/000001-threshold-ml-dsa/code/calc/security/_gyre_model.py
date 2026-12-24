"""A model of the Gyre signing circuit on ideal values, at ML-DSA-65's parameters, for the scripts on Gyre in this folder.

The wide nonce xi is uniform mod q and made of 23 secret bits a coefficient. A secret bit comes from a shared value a
whose square is opened: the bit says which root a is. The short masks lie in [-256, 256) and [-8, 8), a variant
choice of widths on which no play depends.
"""
import itertools

import numpy as np

from _mldsa65 import *

BITS = 23 * 1294  # enough 23-bit slots that 1,280 of them lie below q


def root(a):
    """The square root in [1, (q-1)/2] (Tonelli and Shanks; q - 1 = 2^13 * 1023)."""
    z, x, b = pow(10, 1023, Q), power(a, 512), power(a, 1023)
    for k in range(12, 0, -1):
        odd, g = power(b, 1 << (k - 1)) != 1, pow(z, 1 << (12 - k), Q)
        x, b = np.where(odd, x * g % Q, x), np.where(odd, b * (g * g % Q) % Q, b)
    return np.minimum(x, Q - x)


def nonce_from_bits(bits):
    """The first 1,280 slots below q, or None if there are too few."""
    v = (bits[:len(bits) // 23 * 23].reshape(-1, 23) << np.arange(23)).sum(1)
    v = v[v < Q][:L * N]
    return v.reshape(L, N) if len(v) == L * N else None


def extract(values, dealers, outputs):
    """Randomness extraction: output g of a row is the sum over dealers k of k^g times k's value."""
    return np.stack([sum(pow(k, g, Q) * values[k] % Q for k in dealers) % Q for g in range(outputs)], 1).reshape(-1)


def all_signs(count):
    return np.array(list(itertools.product([1, -1], repeat=count)), dtype=np.int64)


class Attempt:
    def __init__(self, key, rng, xi=None):
        self.key = key
        self.xi = rng.integers(0, Q, (L, N)) if xi is None else xi
        self.m, m2 = rng.integers(-256, 256, (L, N)), rng.integers(-8, 8, (K, N))
        u = rng.integers(0, 16, (K, N))
        self.x = (16 * (apply(key.A, self.xi // 8 - 523776 - self.m) + m2 + 261881) + u) % Q
        self.w1 = (u - self.x) % 16

    def run(self, message):
        """Opens psi and psi' in every attempt. On a pass it gives a signature that the verifier accepts."""
        key = self.key
        ct, c = challenge(message_hash(key.pk, message), self.w1)
        psi, psi2 = (self.xi + 8 * zmul(c, key.s1)) % Q, (self.x - 16 * zmul(c, key.s2)) % Q
        v, ct0 = (psi2 + self.w1) // 16 - 261881, centre(mul(c, key.t0))
        hints = ((v + 8 + ct0 > 261888) | (v - 7 + ct0 <= -261888)).sum()
        passed = 8 * BETA <= psi.min() and psi.max() < Q - 8 * BETA and -261684 <= v.min() and v.max() <= 261682 and hints <= OMEGA
        sig = finish(key.A, key.t1, self.w1, ct, c, psi // 8 - 523776 - self.m) if passed else None
        assert not passed or verify(key.pk, message, sig)
        return c, psi, psi2, sig


def fits(xi, psi):
    """A public test of a guess of xi: psi - xi must be 8 times a short vector."""
    if xi is None:
        return False
    u = centre(psi - xi)
    return bool(np.abs(u).max() <= 8 * BETA and not (u % 8).any())


def key_from_nonce(key, xi, psi, c, rng):
    """psi = xi + 8 c s1. True if the guess gives s1 and a forgery."""
    if not fits(xi, psi):
        return False
    s1 = divide(psi - xi, 8 * c)
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)
