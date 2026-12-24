"""Pick, Admitted and the noise E of specs/moulin-signing.md. The score runs in C if cc is there, with equal results."""
import ctypes
import hashlib
import shutil
import subprocess
import tempfile
from pathlib import Path

import numpy as np

from _mldsa import pack, rotations, sample_in_ball
from _moulin import CELL, FILTER, NEAR, P, Q, THRESHOLDS


def compiled():
    if shutil.which("cc") is None:
        return None
    with tempfile.TemporaryDirectory() as folder:
        done = subprocess.run(["cc", "-O3", "-march=native", "-shared", "-fPIC", "-o", folder + "/score.so",
                               str(Path(__file__).with_name("_score.c"))], capture_output=True)
        return ctypes.CDLL(folder + "/score.so") if done.returncode == 0 else None


LIBRARY = compiled()
PENALTY = np.maximum(0, np.abs(np.arange(1024) - 512) - NEAR).astype(np.uint32) ** 2


def rd(w):
    return ((w << 15) + Q) // (2 * Q) % 2**14


class Offsets:
    """The products of the first two columns of A with monomials, exact and rounded to 14 bits."""

    def __init__(self, a):
        turn = lambda column: np.concatenate([rotations(a[r, column]) for r in range(6)]).T
        first = turn(0)
        self.first, self.second = np.concatenate([first, -first]) % Q, turn(1)[:16] % Q
        self.first14, self.second14 = (np.ascontiguousarray(rd(x).astype(np.uint16)) for x in (self.first, self.second))

    def scores(self, w14, native=True):
        w14 = np.ascontiguousarray(w14.astype(np.uint16))
        if native and LIBRARY:
            out = np.zeros(8192, dtype=np.uint32)
            LIBRARY.score(*[x.ctypes.data_as(ctypes.c_void_p) for x in (w14, self.first14, self.second14, out)])
            return out
        return np.concatenate([PENALTY[(self.first14 + (w14 + row + 512)) & 1023].sum(1) for row in self.second14]).astype(np.uint32)

    def moved(self, w14, k):
        return (w14 + self.first14[k % 512] + self.second14[k // 512].astype(np.int64)) % 2**14

    def product(self, k):
        return self.first[k % 512] + self.second[k // 512]

    @staticmethod
    def vector(k):
        o = np.zeros(1280, dtype=np.int64)
        o[k % 256] = 1 if k % 512 < 256 else -1
        o[256 + k // 512] = 1
        return o


def challenge(mu, w14):
    w1 = (w14 + 512) % 2**14 // 1024
    c_tilde = hashlib.shake_256(mu + (w1[0::2] | w1[1::2] << 4).astype(np.uint8).tobytes()).digest(48)
    c = sample_in_ball(c_tilde)
    full = np.correlate(c, c, "full")[255:]
    auto = full[:128].copy()
    auto[1:] -= full[:128:-1]
    return w1, c_tilde, c, auto


def pick(mu, w14, offsets):
    """The first of the 16 best offsets whose challenge passes the filter, or None."""
    order = np.argsort(offsets.scores(w14), kind="stable")[:16]
    for k in order.tolist():
        w1, c_tilde, c, auto = challenge(mu, offsets.moved(w14, k))
        if (auto[1:] ** 2).sum() <= FILTER:
            return k, w1, c_tilde, c, auto
    return None


def noise(bits):
    """E from a function that gives uniform numbers of a stated bit length."""
    u = [bits(46) for _ in range(12)]
    return (sum(int(u[i] < THRESHOLDS[i]) << (31 + i) for i in range(11))
            + (int(u[11] < THRESHOLDS[11]) + int(u[11] < THRESHOLDS[12]) << 42) + sum(bits(31) for _ in range(4)))


def admits(v, cell, window):
    low, high = cell * CELL, min((cell + 1) * CELL, P)
    return window[0] <= (v - high + 1) % P <= (v - low) % P < window[1]
