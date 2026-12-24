"""ML-DSA-65 and ML-DSA-87 on chosen values, Gaussian rejection and small tools, for the scripts attacks-token-*.py.

The verifier is that of the package cryptography. wire copies a message on its way between parties.
"""
import copy
import hashlib

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa65 import _BACKWARD, _FORWARD, D, GAMMA1, N, Q, centre, high, message_hash, pack, power2round, shake256, unpack, use_hint


def _times_table(a, low, top):
    """a @ (low + 2^12 top) modulo q, by two exact products in floating point."""
    a = (np.asarray(a) % Q).astype(np.float64)
    return ((a @ low).astype(np.int64) + ((a @ top).astype(np.int64) % Q << 12)) % Q


_THERE, _BACK = (((t & 4095).astype(np.float64), (t >> 12).astype(np.float64)) for t in (_FORWARD, _BACKWARD))
ntt = lambda a: _times_table(a, *_THERE)
intt = lambda a: _times_table(a, *_BACK)
mul = lambda a, b: intt(ntt(a) * ntt(b) % Q)
small = lambda a, b: centre(mul(a, b))  # the product over the integers, if it is below q/2
stream = lambda n, *parts: shake256(repr(parts).encode(), n)
digest = lambda *arrays: hashlib.sha3_256(b"".join(np.ascontiguousarray(a, dtype=np.int64).tobytes() for a in arrays)).digest()


def monomial(i):
    """X^i for i below 512: one of the signed monomials."""
    m = np.zeros(N, dtype=np.int64)
    m[i % N] = 1 if i < N else -1
    return m


class Format:
    def __init__(f, name):
        f.name = name
        f.k, f.l, f.tau, f.beta, f.omega, f.hash, f.stock = {
            65: (6, 5, 49, 196, 55, 48, mldsa.MLDSA65PublicKey), 87: (8, 7, 60, 120, 75, 64, mldsa.MLDSA87PublicKey)}[name]

    def matrix(f, rho):
        A = np.zeros((f.k, f.l, N), dtype=np.int64)
        for r in range(f.k):
            for s in range(f.l):
                b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1008), dtype=np.uint8).astype(np.int64)
                v = b[0::3] | b[1::3] << 8 | (b[2::3] & 127) << 16
                A[r, s] = v[v < Q][:N]
        return A

    def apply(f, A, y):
        return intt((A * ntt(y)[..., None, :, :] % Q).sum(-2) % Q)

    def image(f, A, y):
        """[A | I] y, for y with both blocks."""
        return (f.apply(A, y[..., :f.l, :]) + y[..., f.l:, :]) % Q

    def challenge(f, mu, w1):
        ct = shake256(mu + pack(w1, 4), f.hash)
        s = shake256(ct, 700)
        signs, at, c = int.from_bytes(s[:8], "little"), 8, np.zeros(N, dtype=np.int64)
        for i in range(N - f.tau, N):
            while s[at] > i:
                at += 1
            c[i], c[s[at]] = c[s[at]], 1 - 2 * (signs & 1)
            at, signs = at + 1, signs >> 1
        return ct, c

    def finish(f, key, mu, w1, z):
        """The signature from public values, or None if no hint fits."""
        ct, c = f.challenge(mu, w1)
        v = (f.apply(key.A, z) - mul(c, key.t1 << D)) % Q
        h = (high(v) != w1).astype(np.int64)
        if np.abs(z).max() >= GAMMA1 - f.beta or h.sum() > f.omega or (use_hint(h, v) != w1).any():
            return None
        y, at = bytearray(f.omega + f.k), 0
        for i in range(f.k):
            for j in np.flatnonzero(h[i]):
                y[at], at = j, at + 1
            y[f.omega + i] = at
        return ct + pack(GAMMA1 - z, 20) + bytes(y)


class PublicKey:
    """What everyone knows: the bytes of the key and what follows from them."""

    def __init__(key, f, pk):
        key.f, key.pk, key.A, key.t1 = f, pk, f.matrix(pk[:32]), unpack(pk[32:], 10).reshape(f.k, N)

    @staticmethod
    def of(f, rho, s):
        return PublicKey(f, rho + pack(power2round(f.image(f.matrix(rho), s))[0], 10))

    def verify(key, message, sig):
        try:
            key.f.stock.from_public_bytes(key.pk).verify(sig, message)
            return True
        except InvalidSignature:
            return False

    def fits(key, s1):
        """The public test of a guess: t1 2^13 - A s1 is short."""
        return np.abs(centre((key.t1 << D) - key.f.apply(key.A, s1))).max() < 2**13

    def forges(key, s1, rng, message=b"never approved"):
        """Signs a new message from s1 and the public key. True if the stock verifier accepts."""
        mu = message_hash(key.pk, message)
        for _ in range(100):
            y = rng.integers(-GAMMA1 // 2, GAMMA1 // 2, (key.f.l, N))
            w1 = high(key.f.apply(key.A, y))
            sig = key.f.finish(key, mu, w1, centre(y + mul(key.f.challenge(mu, w1)[1], s1)))
            if sig:
                return key.verify(message, sig)
        return False


def gauss(rng, key, widths, count=()):
    """Rounded Gaussians, with one deviation for each block."""
    w = np.array([widths[0]] * key.f.l + [widths[1]] * key.f.k)[:, None]
    return np.rint(rng.normal(size=(*count, key.f.l + key.f.k, N)) * w).astype(np.int64)


class Test:
    """Gaussian rejection: x = y + v passes with chance exp((|v|^2 - 2 <x, v>) / 2 sigma^2) / M, block by block in the sum.
    M is set for the longest shift that passes the first check, and for a tail of 2^-bits."""

    def __init__(t, key, widths, longest, bits=128):
        t.w = np.array([widths[0]] * key.f.l + [widths[1]] * key.f.k)[:, None]
        t.longest, t.log_m = longest, longest * np.sqrt(2 * bits * np.log(2)) + longest**2 / 2

    def passes(t, y, v, rng):
        v, x = v / t.w, (y + v) / t.w
        return (v * v).sum() <= t.longest**2 and np.log(rng.random()) < (v * v).sum() / 2 - (x * v).sum() - t.log_m


class Refused(Exception):
    pass


def wire(x):
    return copy.deepcopy(x)
