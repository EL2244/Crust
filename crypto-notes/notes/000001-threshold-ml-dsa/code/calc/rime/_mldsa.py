"""The parts of FIPS 204 that the parameter tool needs, on numpy vectors."""
import hashlib
from dataclasses import dataclass

import numpy as np
from numba import njit

Q = 8380417
D = 13


@dataclass(frozen=True)
class ParamSet:
    name: int
    k: int
    l: int
    eta: int
    tau: int
    gamma1: int
    buckets: int  # (q - 1) / (2 gamma2)
    omega: int
    ctilde: int  # bytes of the commitment hash

    @property
    def beta(self): return self.tau * self.eta
    @property
    def gamma2(self): return (Q - 1) // (2 * self.buckets)
    @property
    def n1(self): return 256 * self.l
    @property
    def n2(self): return 256 * self.k


SETS = {44: ParamSet(44, 4, 4, 2, 39, 2**17, 44, 80, 32),
        65: ParamSet(65, 6, 5, 4, 49, 2**19, 16, 55, 48),
        87: ParamSet(87, 8, 7, 2, 60, 2**19, 16, 75, 64)}

ZETAS = np.array([pow(1753, int(format(i, "08b")[::-1], 2), Q) for i in range(256)], dtype=np.int64)


@njit(cache=False)
def ntt(w, zetas):
    w = w.copy()
    m, ln = 0, 128
    while ln >= 1:
        for start in range(0, 256, 2 * ln):
            m += 1
            z = zetas[m]
            for j in range(start, start + ln):
                t = z * w[j + ln] % 8380417
                w[j + ln] = (w[j] - t) % 8380417
                w[j] = (w[j] + t) % 8380417
        ln //= 2
    return w


@njit(cache=False)
def intt(w, zetas):
    w = w.copy()
    m, ln = 256, 1
    while ln < 256:
        for start in range(0, 256, 2 * ln):
            m -= 1
            z = 8380417 - zetas[m]
            for j in range(start, start + ln):
                t = w[j]
                w[j] = (t + w[j + ln]) % 8380417
                w[j + ln] = z * ((t - w[j + ln]) % 8380417) % 8380417
        ln *= 2
    return w * 8347681 % 8380417


@njit(cache=False)
def mat_vec(ahat, x, zetas):
    """A x mod q, for A in NTT form (k, l, 256) and x in coefficient form (l * 256)."""
    k, l = ahat.shape[0], ahat.shape[1]
    xh = np.empty((l, 256), np.int64)
    for s in range(l):
        xh[s] = ntt(x[256 * s:256 * (s + 1)] % 8380417, zetas)
    out = np.empty(256 * k, np.int64)
    for r in range(k):
        acc = np.zeros(256, np.int64)
        for s in range(l):
            acc = (acc + ahat[r, s] * xh[s]) % 8380417
        out[256 * r:256 * (r + 1)] = intt(acc, zetas)
    return out


@njit(cache=False)
def times(c, x):
    """The product of the sparse polynomial c with each polynomial of x, over the integers."""
    out = np.zeros_like(x)
    for e in range(256):
        if c[e] != 0:
            for p in range(0, len(x), 256):
                for j in range(e):
                    out[p + j] -= c[e] * x[p + 256 - e + j]
                for j in range(e, 256):
                    out[p + j] += c[e] * x[p + j - e]
    return out


def expand_a(ps, rho):
    ahat = np.empty((ps.k, ps.l, 256), np.int64)
    for r in range(ps.k):
        for s in range(ps.l):
            b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1344), np.uint8).astype(np.int64)
            v = b[0::3] + (b[1::3] << 8) + ((b[2::3] & 127) << 16)
            ahat[r, s] = v[v < Q][:256]
    return ahat


def columns(ahat):
    """The first two columns of A in coefficient form."""
    return [np.concatenate([intt(ahat[r, s], ZETAS) for r in range(ahat.shape[0])]) for s in (0, 1)]


@njit(cache=False)
def ball(stream, tau):
    c = np.zeros(256, np.int64)
    at = 8
    for i in range(256 - tau, 256):
        while stream[at] > i:
            at += 1
        j = stream[at]
        at += 1
        c[i] = c[j]
        n = i + tau - 256
        c[j] = 1 - 2 * ((stream[n // 8] >> (n % 8)) & 1)
    return c


def sample_in_ball(ps, ctilde):
    return ball(np.frombuffer(hashlib.shake_256(ctilde).digest(408), np.uint8).astype(np.int64), ps.tau)


def pack(v, bits):
    b = ((v[:, None] >> np.arange(bits)) & 1).astype(np.uint8).ravel()
    return np.packbits(b, bitorder="little").tobytes()


def centred(x): return (x + (Q - 1) // 2) % Q - (Q - 1) // 2


def power2round(t):
    t0 = (t + (1 << D - 1) - 1) % (1 << D) - (1 << D - 1) + 1
    return (t - t0) >> D, t0


def decompose(ps, r):
    g = ps.gamma2
    r0 = (r + g - 1) % (2 * g) - g + 1
    top = r - r0 == Q - 1
    return np.where(top, 0, (r - r0) // (2 * g)), np.where(top, r0 - 1, r0)


def use_hint(ps, h, r):
    r1, r0 = decompose(ps, r)
    return np.where(h, np.where(r0 > 0, r1 + 1, r1 - 1) % ps.buckets, r1)


def w1_encode(ps, w1): return pack(w1, (ps.buckets - 1).bit_length())
def pk_encode(rho, t1): return rho + pack(t1, 10)


def sig_encode(ps, ctilde, z, h):
    y, at = bytearray(ps.omega + ps.k), 0
    for r in range(ps.k):
        for j in np.flatnonzero(h[256 * r:256 * (r + 1)]):
            y[at] = j
            at += 1
        y[ps.omega + r] = at
    return ctilde + pack(ps.gamma1 - z, 1 + (ps.gamma1 - 1).bit_length()) + bytes(y)


def message_hash(pk, ctx, msg):
    tr = hashlib.shake_256(pk).digest(64)
    return hashlib.shake_256(tr + bytes([0, len(ctx)]) + ctx + msg).digest(64)


def stock_verify(ps, pk, ctx, msg, sig):
    """Verification by the cryptography package, an unmodified FIPS 204 verifier."""
    from cryptography.exceptions import InvalidSignature
    from cryptography.hazmat.primitives.asymmetric import mldsa
    key = getattr(mldsa, "MLDSA%dPublicKey" % ps.name).from_public_bytes(pk)
    try:
        key.verify(sig, msg, ctx)
        return True
    except InvalidSignature:
        return False
