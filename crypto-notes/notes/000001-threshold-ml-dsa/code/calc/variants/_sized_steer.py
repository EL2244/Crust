"""SteerJ of specs/glaze-joined.md, section 4, at speed, on the file that the specification ships for the seed 01 ... 01 of the matrix."""
import hashlib
import importlib
import sys
from math import isqrt
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from numba import njit

from _few import rime

ML = rime("_mldsa")
Q, RHO, ball = ML.Q, bytes([1]) * 32, ML.ball
REFERENCE = Path(__file__).absolute().parents[3] / "specs" / "reference"
RAW = np.frombuffer((REFERENCE / "glaze-centred-reduced.bin").read_bytes(), np.uint8).astype(np.int64)
SPREAD = {65: 4476, 87: 5490}
sgn = lambda x, n: (x + 2 ** (n - 1)) % 2 ** n - 2 ** (n - 1)
phase = lambda v: ((v << 16) + Q // 2) // Q % 2 ** 16
DU = np.stack([RAW[:65536] & 15, RAW[:65536] >> 4], 1).reshape(512, 256)
MU, at = np.zeros((192, 512), np.int64), 65536
for j in range(192):
    MU[j, j + 1:] = sgn(RAW[at:at + 2 * (511 - j):2] + 256 * RAW[at + 1:at + 2 * (511 - j):2], 16)
    at += 2 * (511 - j)
ROWS = sgn(RAW[at::3] + 256 * RAW[at + 1::3] + 65536 * RAW[at + 2::3], 24).reshape(513, 256)


@njit(cache=False)
def centre(f, du, mu, y):
    g = np.empty(512, np.int64)
    for j in range(512):
        g[j] = (np.sum(du[j] * f) + 8) % 16 - 8
    for j in range(191, -1, -1):
        a = (512 * g[j] + np.sum(mu[j, j + 1:] * g[j + 1:]) + 4096 + 2 ** 31) % 2 ** 32 - 2 ** 31
        g[j] = (g[j] - 16 * (a >> 13) + 2 ** 15) % 2 ** 16 - 2 ** 15
    out = np.zeros(256, np.int64)
    for j in range(512):
        out += g[j] * y[j]
    return ((out + 2 ** 23) % 2 ** 24 - 2 ** 23) >> 4


@njit(cache=False)
def least(c0, c1, r0):
    best, at = np.int64(1) << 62, 0
    for e in range(512):
        s, a = np.int32(0), c0[e]
        for p in range(c1.shape[0]):
            u = np.int32((a[p] + c1[p]) & 255)
            d = r0 - min(u, 256 - u)
            s += d * d * (d > 0)
        if s < best:
            best, at = s, e
    return best, at


@njit(cache=False)
def rated(c, tau, spread, lo, m, tp, r1):
    """The score of a choice, or -1 if its challenge is not admissible."""
    at, u = np.flatnonzero(c), np.zeros(256, np.int64)
    for i in at:
        for j in at:
            u[(i - j) % 256] += c[i] * c[j] * (1 if i >= j else -1)
    if 10 ** 4 * (np.sum(u * u) - tau * tau) > spread * spread:
        return -1
    y = (lo >> 6) - 8184 * m
    for e in at:
        for p in range(0, len(y), 256):
            for j in range(e):
                y[p + j] -= c[e] * tp[p + 256 - e + j]
            for j in range(e, 256):
                y[p + j] += c[e] * tp[p + j - e]
    g = 4092 - np.abs(y)
    a = np.maximum(r1 - np.abs(g), 0)
    return np.sum(np.where(g >= 0, a * a, 2 * r1 * r1 - a * a))


@njit(cache=False)
def choose(streams, tau, spread, lo, near, moves, tp, r1, first):
    best, at, m = -1, -1, np.zeros(len(lo), np.int64)
    for n in range(len(streams)):
        m[near] = moves[n]
        score = rated(ball(streams[n], tau), tau, spread, lo, m, tp, r1)
        if score >= 0 and (at < 0 or score < best):
            best, at = score, n
            if first:
                break
    return best, at


def admissible(ps, c): return rated(c, ps.tau, SPREAD[ps.name], c[:0], c[:0], c[:0], 0) >= 0


class Rule:
    """The public values that the rule reads for one key and row."""

    def __init__(s, ps, t0, dev2, size):
        s.ps, s.size, s.dev2, s.t0, s.ahat = ps, size, dev2, t0, ML.expand_a(ps, RHO)
        s.a1, s.tp, s.r1 = ML.columns(s.ahat)[1].reshape(-1, 256), (t0 + 32) >> 6, (dev2 * 24 // 10) >> 6
        s.r0 = np.int32((((isqrt(dev2 ** 2 + ps.tau * 2 ** 26 // 12) * 24 // 10) << 16) // Q) >> 4)
        p = phase(s.first(ROWS[512])).reshape(-1, 256)
        p = np.concatenate([p, -p, p], 1)
        s.c0 = np.array([(((p[:, 512 - e:768 - e] % 2 ** 16) + 8) >> 4).ravel() % 256 for e in range(512)]).astype(np.uint8)

    def first(s, y): return ML.mat_vec(s.ahat[:, :1].copy(), y % Q, ML.ZETAS)

    def steer(s, mu, x):
        """Score, c~, offset and w1 of the pick on the sum x of cells, or None."""
        ps, w, best = s.ps, (4092 * x + 2046 * s.size) % Q, None
        turn = lambda v, e: np.concatenate([v, -v], -1)[..., (np.arange(256) - e) % 512]
        for b in range(32):
            v = (w + turn(s.a1, b).ravel()) % Q
            y = centre(((phase(v[:256]) + 128) >> 8) % 16, DU, MU, ROWS[:512])
            cost, e = least(s.c0, (((phase((v + s.first(y)) % Q) + 2048 + 8) >> 4) % 256).astype(np.uint8), s.r0)
            if best is None or cost < best[0]:
                best = cost, b, e, y
        _, b, e, y = best
        u = np.zeros(ps.n1, np.int64)
        u[256 + b], u[:256] = 1, ML.centred(y + turn(ROWS[512], e))
        hi, lo = ML.decompose(ps, (w + ML.mat_vec(s.ahat, u % Q, ML.ZETAS)) % Q)
        near = np.argsort(-abs(lo), kind="stable")[:10]
        moves = (np.arange(1024)[:, None] >> np.arange(10) & 1) * np.where(lo[near] >= 0, 1, -1)
        w1 = np.tile(hi.astype(np.uint8), (1024, 1))
        w1[:, near] = (hi[near] + moves) % 16
        cts = [hashlib.shake_256(mu + v.tobytes()).digest(ps.ctilde) for v in w1[:, ::2] + 16 * w1[:, 1::2]]
        streams = np.frombuffer(b"".join(hashlib.shake_256(ct).digest(408) for ct in cts), np.uint8).astype(np.int64).reshape(1024, 408)
        score, at = choose(streams, ps.tau, SPREAD[ps.name], lo, near, moves, s.tp, s.r1, x[0] % 256 == 0)
        return (score, cts[at], u, w1[at].astype(np.int64)) if at >= 0 else None

    def reference(s, mu, x):
        """The same pick by the program beside the specification."""
        sys.path.insert(0, str(REFERENCE))
        j, ps = importlib.import_module("glaze_joined"), s.ps
        r = SimpleNamespace(size=s.size, dev2=s.dev2, tau=ps.tau, k=ps.k, l=ps.l, hb=ps.ctilde, spread=SPREAD[ps.name])
        a = j.matrix(r, RHO)
        return j.steer(r, j.File(RAW.astype(np.uint8).tobytes(), a), a, s.t0.reshape(-1, 256), mu, x.reshape(-1, 256))
