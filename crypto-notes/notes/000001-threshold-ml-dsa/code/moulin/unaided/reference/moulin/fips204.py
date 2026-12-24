"""The parts of FIPS 204 that the protocol calls, at ML-DSA-65."""
import hashlib
import numpy as np
from .encoding import pack_bits, unpack_bits
from .field import q, centred

K, L, D, TAU, OMEGA = 6, 5, 13, 49, 55
GAMMA1, GAMMA2, BETA, CT_LEN = 2**19, (q - 1) // 32, 196, 48
_zetas = np.array([pow(1753, int(format(i, "08b")[::-1], 2), q) for i in range(256)], dtype=np.int64)


def H(x, n):
    return hashlib.shake_256(x).digest(n)


def NTT(a):
    a = np.array(a, dtype=np.int64) % q
    lead, n = a.shape[:-1], 1
    while n < 256:
        a = a.reshape(lead + (n, 2, 128 // n))
        t = a[..., 1, :] * _zetas[n:2 * n, None] % q
        a = np.stack([(a[..., 0, :] + t) % q, (a[..., 0, :] - t) % q], axis=-2)
        n *= 2
    return a.reshape(lead + (256,))


def INTT(a):
    a = np.array(a, dtype=np.int64)
    lead, n = a.shape[:-1], 128
    while n >= 1:
        a = a.reshape(lead + (n, 2, 128 // n))
        u, v = a[..., 0, :], a[..., 1, :]
        a = np.stack([(u + v) % q, (v - u) * _zetas[n:2 * n][::-1, None] % q], axis=-2)
        n //= 2
    return a.reshape(lead + (256,)) * 8347681 % q


def ExpandA(rho):
    """The matrix in the NTT domain, as the standard returns it."""
    A = np.empty((K, L, 256), dtype=np.int64)
    for r in range(K):
        for s in range(L):
            n = 840
            while True:
                b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(n), np.uint8).reshape(-1, 3).astype(np.int64)
                z = b[:, 0] + 256 * b[:, 1] + 65536 * (b[:, 2] & 127)
                z = z[z < q]
                if len(z) >= 256:
                    break
                n *= 2
            A[r, s] = z[:256]
    return A


def matvec(Ahat, v):
    """A v modulo q, by coefficient."""
    return INTT((Ahat * NTT(v)[None] % q).sum(axis=1) % q)


def polymul(c, v):
    return INTT(NTT(c) * NTT(v) % q)


def SampleInBall(ct):
    s = H(ct, 8 + 1024)
    signs, pos, c = int.from_bytes(s[:8], "little"), 8, np.zeros(256, dtype=np.int64)
    for i in range(256 - TAU, 256):
        while s[pos] > i:
            pos += 1
        j = s[pos]
        pos += 1
        c[i] = c[j]
        c[j] = 1 - 2 * ((signs >> (i + TAU - 256)) & 1)
    return c


def Power2Round(r):
    r = r % q
    r0 = centred(r, 2**D)
    return (r - r0) >> D, r0


def Decompose(r):
    r = r % q
    r0 = centred(r, 2 * GAMMA2)
    top = r - r0 == q - 1
    return np.where(top, 0, (r - r0) // (2 * GAMMA2)), np.where(top, r0 - 1, r0)


def HighBits(r):
    return Decompose(r)[0]


def UseHint(h, r):
    r1, r0 = Decompose(r)
    return np.where(h == 1, (r1 + np.where(r0 > 0, 1, -1)) % 16, r1)


def pkEncode(rho, t1):
    return rho + pack_bits(t1, 10)


def w1Encode(w1):
    return pack_bits(w1, 4)


def sigEncode(ct, z, h):
    y, n = bytearray(OMEGA + K), 0
    for i in range(K):
        for j in np.flatnonzero(h[i]):
            y[n] = j
            n += 1
        y[OMEGA + i] = n
    return ct + pack_bits(GAMMA1 - z, 20) + bytes(y)


def _hint_unpack(y):
    h, n = np.zeros((K, 256), dtype=np.int64), 0
    for i in range(K):
        end = y[OMEGA + i]
        if end < n or end > OMEGA:
            return None
        first = n
        while n < end:
            if n > first and y[n - 1] >= y[n]:
                return None
            h[i, y[n]] = 1
            n += 1
    return None if any(y[n:OMEGA]) else h


def mu_of(pk, Mp):
    return H(H(pk, 64) + Mp, 64)


def format_message(M, ctx=b""):
    """M' of ML-DSA.Sign without prehash."""
    return bytes([0, len(ctx)]) + ctx + M


def Verify_internal(pk, Mp, sig):
    if len(pk) != 1952 or len(sig) != 3309:
        return False
    rho, t1 = pk[:32], unpack_bits(pk[32:], K * 256, 10)[0].reshape(K, 256)
    ct = sig[:CT_LEN]
    z = GAMMA1 - unpack_bits(sig[CT_LEN:CT_LEN + 3200], L * 256, 20)[0].reshape(L, 256)
    h = _hint_unpack(sig[CT_LEN + 3200:])
    if h is None:
        return False
    w = matvec(ExpandA(rho), z) - polymul(SampleInBall(ct), t1 << D)
    w1 = UseHint(h, w)
    return bool(np.abs(z).max() < GAMMA1 - BETA) and ct == H(mu_of(pk, Mp) + w1Encode(w1), CT_LEN)
