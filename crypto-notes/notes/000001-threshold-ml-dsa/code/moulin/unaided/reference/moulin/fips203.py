"""ML-KEM-1024. Encaps_internal is written here so that its seed comes from the coins.
Key generation and decapsulation come from the cryptography package."""
import hashlib
import numpy as np
from cryptography.hazmat.primitives.asymmetric import mlkem
from .encoding import pack_bits, unpack_bits

Q, KK, DU, DV = 3329, 4, 11, 5
EK_LEN, CT_LEN = 1568, 1568
_brv = [int(format(i, "07b")[::-1], 2) for i in range(128)]
_z = np.array([pow(17, b, Q) for b in _brv], dtype=np.int64)
_g = np.array([pow(17, 2 * b + 1, Q) for b in _brv], dtype=np.int64)


def _ntt(a):
    lead, n = a.shape[:-1], 1
    while n < 128:
        a = a.reshape(lead + (n, 2, 128 // n))
        t = a[..., 1, :] * _z[n:2 * n, None] % Q
        a = np.stack([(a[..., 0, :] + t) % Q, (a[..., 0, :] - t) % Q], axis=-2)
        n *= 2
    return a.reshape(lead + (256,))


def _intt(a):
    lead, n = a.shape[:-1], 64
    while n >= 1:
        a = a.reshape(lead + (n, 2, 128 // n))
        u, v = a[..., 0, :], a[..., 1, :]
        a = np.stack([(u + v) % Q, (v - u) * _z[n:2 * n][::-1, None] % Q], axis=-2)
        n //= 2
    return a.reshape(lead + (256,)) * 3303 % Q


def _mul(a, b):
    a0, a1, b0, b1 = a[..., 0::2], a[..., 1::2], b[..., 0::2], b[..., 1::2]
    c = np.stack([(a0 * b0 + a1 * b1 % Q * _g) % Q, (a0 * b1 + a1 * b0) % Q], axis=-1)
    return c.reshape(c.shape[:-2] + (256,))


def _sample_ntt(seed):
    b = np.frombuffer(hashlib.shake_128(seed).digest(1008), np.uint8).reshape(-1, 3).astype(np.int64)
    d = np.stack([b[:, 0] + 256 * (b[:, 1] % 16), b[:, 1] // 16 + 16 * b[:, 2]], axis=1).ravel()
    d = d[d < Q]
    assert len(d) >= 256
    return d[:256]


def _cbd2(seed, n):
    b = np.unpackbits(np.frombuffer(hashlib.shake_256(seed + bytes([n])).digest(128), np.uint8), bitorder="little")
    b = b.reshape(256, 4).astype(np.int64)
    return (b[:, 0] + b[:, 1] - b[:, 2] - b[:, 3]) % Q


def _compress(x, d):
    return ((x << (d + 1)) + Q) // (2 * Q) % (1 << d)


def check_ek(ek):
    """The encapsulation key check of FIPS 203, section 7.2, and the test for blank keys: no aligned block of 32 coefficients is zero."""
    return len(ek) == EK_LEN and bool((unpack_bits(ek[:1536], 1024, 12)[0] < Q).all()) and all(any(ek[o:o + 48]) for o in range(0, 1536, 48))


def check_ct(ct):
    return len(ct) == CT_LEN


def Encaps_internal(ek, m):
    g = hashlib.sha3_512(m + hashlib.sha3_256(ek).digest()).digest()
    key, r = g[:32], g[32:]
    t = unpack_bits(ek[:1536], 1024, 12)[0].reshape(KK, 256) % Q
    A = np.array([[_sample_ntt(ek[1536:] + bytes([j, i])) for j in range(KK)] for i in range(KK)])
    y = _ntt(np.array([_cbd2(r, n) for n in range(KK)]))
    e1, e2 = np.array([_cbd2(r, KK + n) for n in range(KK)]), _cbd2(r, 2 * KK)
    u = (_intt(_mul(A, y[:, None]).sum(axis=0) % Q) + e1) % Q
    mu = np.unpackbits(np.frombuffer(m, np.uint8), bitorder="little").astype(np.int64) * 1665
    v = (_intt(_mul(t, y).sum(axis=0) % Q) + e2 + mu) % Q
    return key, pack_bits(_compress(u, DU), DU) + pack_bits(_compress(v, DV), DV)


def keygen(seed64):
    dk = mlkem.MLKEM1024PrivateKey.from_seed_bytes(seed64)
    return dk.public_key().public_bytes_raw(), dk


def decaps(dk, ct):
    return dk.decapsulate(ct)
