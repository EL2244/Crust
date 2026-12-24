"""An ideal joint signer for ML-DSA-65: one pass of FIPS 204's signing loop on a given nonce, compiled for long runs.

attempt() stands for a computation among the signers that holds the key and the nonce, runs the standard's tests in
secret, and shows a signature if they pass and nothing else. Hashes, ring and encodings are the standard's.
openssl_accepts() and signs() judge signatures and found keys with the verifier of the package cryptography.
"""
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from numba import njit

from _mldsa65 import *

_ZETAS = np.array([pow(1753, int(format(i, "08b")[::-1], 2), Q) for i in range(N)], dtype=np.int64)
_INV_N = pow(N, -1, Q)
_ROUND = np.array([
    0x0000000000000001, 0x0000000000008082, 0x800000000000808A, 0x8000000080008000, 0x000000000000808B, 0x0000000080000001,
    0x8000000080008081, 0x8000000000008009, 0x000000000000008A, 0x0000000000000088, 0x0000000080008009, 0x000000008000000A,
    0x000000008000808B, 0x800000000000008B, 0x8000000000008089, 0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
    0x000000000000800A, 0x800000008000000A, 0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008], dtype=np.uint64)
_RHO = np.array([0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14], dtype=np.uint64)


@njit(cache=True)
def _keccak(s):
    """Keccak-f[1600], FIPS 202 sections 3.2 to 3.4. Lane (x, y) is s[x + 5 y]."""
    b, c, d = np.empty(25, np.uint64), np.empty(5, np.uint64), np.empty(5, np.uint64)
    for i in range(24):
        for x in range(5):
            c[x] = s[x] ^ s[x + 5] ^ s[x + 10] ^ s[x + 15] ^ s[x + 20]
        for x in range(5):
            d[x] = c[(x + 4) % 5] ^ (c[(x + 1) % 5] << np.uint64(1) | c[(x + 1) % 5] >> np.uint64(63))
        for y in range(5):
            for x in range(5):  # theta, rho, pi
                u = (x + 3 * y) % 5
                v, n = s[u + 5 * x] ^ d[u], _RHO[u + 5 * x]
                b[x + 5 * y] = v << n | v >> ((np.uint64(64) - n) & np.uint64(63))
        for y in range(0, 25, 5):
            for x in range(5):  # chi
                s[x + y] = b[x + y] ^ (~b[(x + 1) % 5 + y] & b[(x + 2) % 5 + y])
        s[0] ^= _ROUND[i]  # iota


@njit(cache=True)
def _shake256(data, length):
    s = np.zeros(25, np.uint64)
    b = s.view(np.uint8)
    at = 0
    for x in data:
        b[at] ^= x
        at += 1
        if at == 136:
            _keccak(s)
            at = 0
    b[at] ^= np.uint8(0x1F)
    b[135] ^= np.uint8(0x80)
    out = np.empty(length, np.uint8)
    for i in range(length):
        if i % 136 == 0:
            _keccak(s)
        out[i] = b[i % 136]
    return out


@njit(cache=True)
def ball(ct):
    """SampleInBall."""
    stream, c, at = _shake256(ct, 408), np.zeros(N, np.int64), 8
    for i in range(N - TAU, N):
        while stream[at] > i:
            at += 1
        j = stream[at]
        at += 1
        bit = i - (N - TAU)
        c[i] = c[j]
        c[j] = 1 - 2 * (stream[bit >> 3] >> (bit & 7) & 1)
    return c


@njit(cache=True)
def _forward(a):
    m, step = 0, 128
    while step >= 1:
        for start in range(0, N, 2 * step):
            m += 1
            for j in range(start, start + step):
                t = _ZETAS[m] * a[j + step] % Q
                a[j + step] = a[j] - t
                a[j] += t
        step >>= 1
    for j in range(N):
        a[j] %= Q


@njit(cache=True)
def _backward(a):
    m, step = N, 1
    while step < N:
        for start in range(0, N, 2 * step):
            m -= 1
            for j in range(start, start + step):
                t = a[j]
                a[j] = t + a[j + step]
                a[j + step] = (a[j + step] - t) * _ZETAS[m] % Q
        step <<= 1
    for j in range(N):
        a[j] = a[j] * _INV_N % Q


@njit(cache=True)
def times(c, v):
    """The product over the integers of a challenge c with each polynomial of v."""
    out, both = np.zeros(v.shape, np.int64), np.empty(2 * N, np.int64)
    for p in range(v.shape[0]):
        both[:N], both[N:] = -v[p], v[p]
        for e in range(N):
            if c[e]:
                for j in range(N):
                    out[p, j] += c[e] * both[N - e + j]
    return out


@njit(cache=True)
def _split(r):
    r0 = r % (2 * GAMMA2)
    if r0 > GAMMA2:
        r0 -= 2 * GAMMA2
    if r - r0 == Q - 1:
        return 0, r0 - 1
    return (r - r0) // (2 * GAMMA2), r0


@njit(cache=True)
def attempt(A, s1, s2, t0, mu, y, bound):
    """One pass on the nonce y, with 'bound' as the bound on z. Gives (passed, commitment hash, c, z, h)."""
    yh = y % Q
    for p in range(L):
        _forward(yh[p])
    w, data = np.zeros((K, N), np.int64), np.empty(64 + 128 * K, np.uint8)
    data[:64] = mu
    for r in range(K):
        for p in range(L):
            for j in range(N):
                w[r, j] += A[r, p, j] * yh[p, j]
        for j in range(N):
            w[r, j] %= Q
        _backward(w[r])
        for j in range(0, N, 2):
            data[64 + 128 * r + j // 2] = _split(w[r, j])[0] | _split(w[r, j + 1])[0] << 4
    ct = _shake256(data, 48)
    c, h = ball(ct), np.zeros((K, N), np.int64)
    z = y + times(c, s1)
    if np.abs(z).max() >= bound:
        return False, ct, c, z, h
    r = (w - times(c, s2)) % Q
    for p in range(K):
        for j in range(N):
            if abs(_split(r[p, j])[1]) >= GAMMA2 - BETA:
                return False, ct, c, z, h
    low = times(c, t0)
    for p in range(K):
        for j in range(N):
            h[p, j] = _split((r[p, j] + low[p, j]) % Q)[0] != _split(r[p, j])[0]
    return np.abs(low).max() < GAMMA2 and h.sum() <= OMEGA, ct, c, z, h


class Joint:
    """The key inside the joint computation."""

    def __init__(self, rng, key=None):
        self.key = key or Key(rng)
        self.pk = self.key.pk

    def sign(self, message, y, bound=GAMMA1 - BETA, test=None):
        """A signature on the nonce y, or None. 'test' is a further secret test on c s1 and z."""
        k, mu = self.key, np.frombuffer(message_hash(self.pk, message), dtype=np.uint8)
        passed, ct, c, z, h = attempt(k.A, k.s1, k.s2, k.t0, mu, y, bound)
        if passed and (test is None or test(z - y, z)):
            return sig_encode(ct.tobytes(), z, h)


def opened(sig):
    """The challenge and the response that a signature shows."""
    ct, z, _ = sig_decode(sig)
    return sample_in_ball(ct), z


def slots(a):
    """Values of real polynomials at 128 complex roots of X^256 + 1, one of each conjugate pair."""
    return np.fft.fft(a * np.exp(-1j * np.pi * np.arange(N) / N), axis=-1)[..., :N // 2]


def unslots(v):
    return 2 * (np.fft.ifft(np.concatenate([v, np.zeros_like(v)], axis=-1), axis=-1) * np.exp(1j * np.pi * np.arange(N) / N)).real


def openssl_accepts(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except InvalidSignature:
        return False


def signs(pk, s1, rng, message=b"never approved"):
    """Signs a fresh message from s1 and the public key alone. True if the package's verifier accepts."""
    if s1 is None or np.abs(s1).max() > 5000:
        return False
    A, t1, mu = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), message_hash(pk, message)
    for _ in range(100):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        sig = finish(A, t1, w1, ct, c, y + zmul(c, s1))
        if sig:
            return openssl_accepts(pk, message, sig)
    return False


def found(joint, s1, rng):
    """The judge: the guess equals s1, and it signs a message that nobody approved."""
    return s1 is not None and bool((s1 == joint.key.s1).all()) and signs(joint.pk, s1, rng)
