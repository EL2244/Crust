"""The parts of FIPS 204 (ML-DSA-65) that the simulations need, on numpy arrays."""
import hashlib

import numpy as np

from _moulin import GAMMA2, Q

REVERSED = [int(format(i, "08b")[::-1], 2) for i in range(256)]
INVERSE_NTT = np.array([[pow(1753, -(2 * REVERSED[k] + 1) * j % 512, Q) * pow(256, -1, Q) % Q for k in range(256)]
                        for j in range(256)], dtype=np.int64)
INDEX = np.arange(256)[:, None] - np.arange(256)[None, :]


def centre(x, m):
    return (x + m // 2) % m - m // 2


def rotations(a):
    """The matrix of multiplication by a in Z[X]/(X^256 + 1): column j is X^j a."""
    return np.where(INDEX >= 0, a[INDEX % 256], -a[INDEX % 256])


def expand_a(rho):
    """A by coefficient, as an array of shape (6, 5, 256)."""
    out = np.zeros((6, 5, 256), dtype=np.int64)
    for r in range(6):
        for s in range(5):
            b = np.frombuffer(hashlib.shake_128(rho + bytes([s, r])).digest(1200), dtype=np.uint8).astype(np.int64).reshape(-1, 3)
            v = b[:, 0] | b[:, 1] << 8 | (b[:, 2] & 127) << 16
            v = v[v < Q][:256]
            out[r, s] = (INVERSE_NTT @ (v & 4095) % Q + (INVERSE_NTT @ (v >> 12) % Q << 12)) % Q
    return out


class Matrix:
    """A as a 1536 x 1280 integer matrix. Products are exact: both halves stay under 2^53 in floating point."""

    def __init__(self, a):
        m = np.block([[rotations(centre(a[r, s], Q)) for s in range(5)] for r in range(6)])
        self.low, self.high = (m & 2047).astype(np.float64), (m >> 11).astype(np.float64)

    def times(self, y):
        y = centre(y, Q).astype(np.float64)
        return ((self.low @ y).astype(np.int64) % Q + ((self.high @ y).astype(np.int64) % Q << 11)) % Q


def sample_in_ball(seed):
    stream = hashlib.shake_256(seed).digest(400)
    signs, c, k = int.from_bytes(stream[:8], "little"), [0] * 256, 8
    for i in range(256 - 49, 256):
        while stream[k] > i:
            k += 1
        j = stream[k]
        k += 1
        c[i], c[j] = c[j], 1 - 2 * (signs >> (i + 49 - 256) & 1)
    return np.array(c, dtype=np.int64)


def pack(values, bits):
    v = np.asarray(values, dtype=np.int64)
    return np.packbits((v[:, None] >> np.arange(bits) & 1).astype(np.uint8).reshape(-1), bitorder="little").tobytes()


def decompose(r):
    low = r % (2 * GAMMA2)
    low = np.where(low > GAMMA2, low - 2 * GAMMA2, low)
    edge = r - low == Q - 1
    return np.where(edge, 0, (r - low) // (2 * GAMMA2)), np.where(edge, low - 1, low)


def power2round(t):
    low = t % 8192
    low = np.where(low > 4096, low - 8192, low)
    return (t - low) // 8192, low


def encode_signature(c_tilde, z, hints):
    tail, n = [0] * 61, 0
    for i in range(6):
        for j in np.flatnonzero(hints[256 * i:256 * i + 256]):
            tail[n] = int(j)
            n += 1
        tail[55 + i] = n
    return c_tilde + pack(2**19 - z, 20) + bytes(tail)


def message_representative(pk, message):
    return hashlib.shake_256(hashlib.shake_256(pk).digest(64) + b"\0\0" + message).digest(64)
