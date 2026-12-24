"""Section 6.1 of moulin-unaided-engine.md: the three tosses of the final check, and lift of section 1."""
import functools
import numpy as np
from . import ring as r
from .encoding import G
from .field import P


def stream(sid, iota, total, k, k2):
    return G("toss", sid, iota, total, k, k2)


# The four entries bit_2i (1 - 2 bit_2i+1) that each byte gives.
_ENTRIES = np.array([[(b >> 2 * i & 1) * (1 - 2 * (b >> 2 * i + 1 & 1)) for i in range(4)] for b in range(256)], dtype=np.float64)


@functools.lru_cache(maxsize=3)
class Pi:
    """Pi_k of toss 1, kept as the bytes of its 256 rows."""

    def __init__(self, sid, total, k, length):
        self.length, self.raw = length, np.empty((256, length // 4), dtype=np.uint8)
        for row in range(256):
            self.raw[row] = np.frombuffer(stream(sid, 1, total, k, row).read(length // 4), dtype=np.uint8)

    def blocks(self):
        """Each run of 1,024 columns, with its place."""
        for at in range(0, self.length, 1024):
            yield slice(at, at + 1024), _ENTRIES[self.raw[:, at // 4:at // 4 + 256]].reshape(256, -1)


def bw(sid, total, c):
    """Toss 2: the weights bw_c modulo Q_iota, iota = 1 + c // 4, as residues (primes, 256)."""
    iota = 1 + c // 4
    return r.R(iota, np.stack([stream(sid, 2, total, c, k).uniform(256, r.PRIMES[k]).astype(np.uint64) for k in r.MODULI[iota]]))


def lane_weights(sid, total, l, n):
    """Toss 2: one uniform weight modulo P for each of n values opened from round 3 on."""
    return stream(sid, 2, total, 12 + l, 0).uniform(n, P)


def challenge(sid, total):
    """Toss 3: ch in O_0, 32 coefficients +-1 and 96 zeros."""
    s = stream(sid, 3, total, 0, 0)
    signs = int.from_bytes(s.read(4), "little")
    ch = [0] * 128
    for i in range(96, 128):
        while True:
            k = s.read(1)[0] % 128
            if k <= i:
                break
        ch[i] = ch[k]
        ch[k] = -1 if (signs >> (i - 96)) & 1 else 1
    return np.array(ch, dtype=np.int64)


# ---- lift

def parts_O(x):
    """The 128 parts of elements of O (..., n): (..., 128 parts, 128 coefficients)."""
    x = np.asarray(x)
    return x.reshape(x.shape[:-1] + (128, 128)).swapaxes(-1, -2)


def parts_Oe(x):
    """The 8 parts of elements of O_e (..., 1024): part 16 r has coefficient i at r + 8 m, i = r + 8 m."""
    x = np.asarray(x)
    return x.reshape(x.shape[:-1] + (128, 8)).swapaxes(-1, -2)


def wbar_res(wres, p):
    """w_0 - sum_(0<k<128) w_k Y^(128-k), on residues modulo p."""
    out = np.empty_like(wres)
    out[..., 0] = wres[..., 0]
    out[..., 1:] = (np.uint64(p) - wres[..., :0:-1]) % np.uint64(p)
    return out
