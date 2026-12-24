"""Moulin's Pick (specs/moulin-signing.md, section 6) for any parameter set.

A commitment is held modulo cells * cell, where cell is a power of two: 16 * 1024 on ML-DSA-65 and -87, and 44 * 256 on ML-DSA-44.
"""
import ctypes
import shutil
import subprocess
import tempfile
from pathlib import Path

import numpy as np

from _sets import Q, intt


def _compiled():
    if shutil.which("cc") is None:
        return None
    with tempfile.TemporaryDirectory() as folder:
        done = subprocess.run(["cc", "-O3", "-march=native", "-shared", "-fPIC", "-o", folder + "/s.so", str(Path(__file__).with_name("_sets_score.c"))], capture_output=True)
        return ctypes.CDLL(folder + "/s.so") if done.returncode == 0 else None


LIBRARY = _compiled()
_I = np.arange(256)[:, None] - np.arange(256)[None, :]
rotations = lambda a: np.where(_I >= 0, a[_I % 256], -a[_I % 256])      # column j is X^j a


def auto(c):
    """The coefficients 0 to 127 of c c^*."""
    full = np.correlate(c, c, "full")[255:]
    out = full[:128].copy()
    out[1:] -= full[:128:-1]
    return out


class Pick:
    def __init__(p, S, Ahat, near, cap, rows=16):
        p.S, p.near, p.cap, p.rows, p.cell = S, near, cap, rows, 256 if S.CELLS == 44 else 1024
        p.m, a = S.CELLS * p.cell, intt(Ahat[:, :2])
        turn = lambda col: np.concatenate([rotations(a[r, col]) for r in range(S.K)]).T
        first = turn(0)
        p.first, p.second = np.concatenate([first, -first]) % Q, turn(1)[:rows] % Q
        p.f, p.s = (np.ascontiguousarray(p.rd(x).astype(np.uint16)) for x in (p.first, p.second))

    def rd(p, w): return (2 * p.m * (w % Q) + Q) // (2 * Q) % p.m

    def scores(p, w, native=True):
        w = np.ascontiguousarray(w.astype(np.uint16))
        if native and LIBRARY:
            out = np.zeros(512 * p.rows, dtype=np.uint32)
            LIBRARY.score(*[x.ctypes.data_as(ctypes.c_void_p) for x in (w, p.f, p.s, out)], len(w), p.rows, p.cell, p.near)
            return out
        fine = np.maximum(0, np.abs(np.arange(p.cell) - p.cell // 2) - p.near).astype(np.uint32) ** 2
        return np.concatenate([fine[(p.f + (w + row + p.cell // 2)) & (p.cell - 1)].sum(1) for row in p.s]).astype(np.uint32)

    def moved(p, w, k): return (w + p.f[k % 512].astype(np.int64) + p.s[k // 512]) % p.m
    def product(p, k): return p.first[k % 512] + p.second[k // 512]

    def vector(p, k):
        o = np.zeros(256 * p.S.L, dtype=np.int64)
        o[k % 256], o[256 + k // 512] = 1 if k % 512 < 256 else -1, 1
        return o

    def challenge(p, mu, w):
        w1 = (w + p.cell // 2) % p.m // p.cell
        ct = p.S.challenge(mu, w1)
        c = p.S.sample_in_ball(ct)
        return w1, ct, c, auto(c)

    def pick(p, mu, w):
        """The first of the 16 best offsets whose challenge passes the filter, or None."""
        for k in np.argsort(p.scores(w), kind="stable")[:16].tolist():
            w1, ct, c, cc = p.challenge(mu, p.moved(w, k))
            if (cc[1:] ** 2).sum() <= p.cap:
                return k, w1, ct, c, cc
        return None
