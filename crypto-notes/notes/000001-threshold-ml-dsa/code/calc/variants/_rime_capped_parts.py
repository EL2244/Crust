"""Kernels of the capped signer for a fixed set: rounding to grids, steering on indices, the test."""
import importlib
import sys
from math import erfc, exp, sqrt
from pathlib import Path

import numpy as np
from numba import njit
from scipy.special import ndtr

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
ML = importlib.import_module("_mldsa")
mat_vec, times, Q, CELL, S0 = ML.mat_vec, ML.times, ML.Q, 523776, sqrt(49 * 2**26 / 12)


@njit
def weigh(x, var, step, w):
    """Weights of the grid points near the real x (index k has the value k step modulo q); the first index, and their sum."""
    h = len(w) // 2
    k0, top, s = int(np.floor(x / step + 0.5)) - h, (Q - 1) // step, 0.0
    if k0 >= 0 and k0 + len(w) <= top:
        d, g = (k0 + h) * step - x, exp(-step * step / var)
        w[h] = s = exp(-d * d / (2 * var))
        up, down = exp(-(step + 2 * d) * step / (2 * var)), exp(-(step - 2 * d) * step / (2 * var))
        for i in range(1, h + 1):
            w[h + i], w[h - i] = w[h + i - 1] * up, w[h - i + 1] * down
            s += w[h + i] + w[h - i]
            up, down = up * g, down * g
        return k0, s
    for i in range(len(w)):
        k = k0 + i
        d = k * step + (k >= top) - (k < 0) - x
        w[i] = exp(-d * d / (2 * var))
        s += w[i]
    return k0, s


@njit
def pick(k0, s, w, step):
    r, i = np.random.random() * s, 0
    while i < len(w) - 1 and r >= w[i]:
        r -= w[i]
        i += 1
    k, top = k0 + i, (Q - 1) // step
    return k, k * step + (k >= top) - (k < 0)


@njit
def round_all(u, var, step, most, correct, k, e):
    """Keeps u with chance prod N(u_i) / N_max. If kept, rounds each place and returns True."""
    w, keep, coin = np.empty(13), 1.0, np.random.random()
    if correct:
        for i in range(len(u)):
            keep *= weigh(u[i], var, step, w)[1] / most
            if keep < coin:
                return False
    for i in range(len(u)):
        k0, s = weigh(u[i], var, step, w)
        k[i], g = pick(k0, s, w, step)
        e[i] = g - u[i]
    return True


@njit
def nonces(seed, count, ahat, zetas, v1, va, step, most):
    np.random.seed(seed)
    y, u = np.empty((count, 1280), np.int64), np.empty((count, 1536), np.int64)
    k, e, draws = np.empty_like(u), np.empty_like(u), 0
    for j in range(count):
        while True:
            draws += 1
            for i in range(1280):
                y[j, i] = int(np.rint(np.random.normal() * sqrt(v1)))
            u[j] = mat_vec(ahat, y[j], zetas)
            if round_all(u[j], va, step, most, True, k[j], e[j]):
                break
    return y, u, k, e, draws


@njit
def refine(seed, u, k, e, places, va, vb, fine, ratio, most):
    """Rounds the chosen places to the fine grid. Returns the keep bit and the differences of indices; e becomes the fine noise."""
    np.random.seed(seed)
    w, keep, d = np.empty(17), 0.0, np.empty(len(places), np.int64)
    for n, i in enumerate(places):
        k0, s = weigh(u[i] + e[i] * vb / va, vb * (va - vb) / va, fine, w)
        keep += np.log(s / most)
        f, g = pick(k0, s, w, fine)
        d[n], e[i] = f - ratio * k[i], g - u[i]
    return np.log(np.random.random()) <= keep, d


@njit
def best_offset(x, table, score, cut):
    """The offset of least score among those whose first two rows score at most cut."""
    best, at = 1 << 60, 0
    for e in range(len(table)):
        s, t = 0, table[e]
        for i in range(512):
            s += score[x[i] + t[i]]
        if s > cut:
            continue
        for i in range(512, 1536):
            s += score[x[i] + t[i]]
        if s < best:
            best, at = s, e
    return at


@njit
def fits(u, dev):
    """The chance that at most 55 hints serve, for places u inside their cells and noise of these deviations."""
    f, far = np.zeros(56), 1.0
    f[0] = 1.0
    for i in range(1536):
        s = dev[i] * sqrt(2.0)
        x = (erfc((CELL / 2 - u[i]) / s) + erfc((CELL / 2 + u[i]) / s)) / 2
        far *= 1 - (erfc((CELL - u[i]) / s) + erfc((CELL + u[i]) / s)) / 2
        if x > 1e-12:
            for j in range(55, 0, -1):
                f[j] = f[j] * (1 - x) + f[j - 1] * x
            f[0] *= 1 - x
    return f.sum() * far


def turn(x, e):
    y = x.reshape(-1, 256)
    return np.concatenate([y, -y], axis=1)[:, (np.arange(256) - e) % 512].ravel()


def scores(sa, sb, count, n):
    """The score of an index modulo n: expected hints if the place stays, or if it is refined at a price. Also the distance to the edge."""
    g = 64 * n
    d = (np.arange(g) + 0.5) / g * CELL - CELL / 2
    hint = lambda s: ndtr((d - CELL / 2) / np.hypot(s, S0)) + ndtr((-d - CELL / 2) / np.hypot(s, S0))
    v = hint(sa)
    if count:
        m = np.fft.rfftfreq(g, 1 / g)
        b = np.fft.irfft(np.fft.rfft(hint(sb)) * np.exp(-2 * (np.pi * m / CELL) ** 2 * (sa * sa - sb * sb)), g)
        v = np.minimum(v, b + (v - b)[int(g - 1 - 0.4 * g * count / 1536)])
    t = np.roll(v, 32 - g // 2).reshape(n, 64).mean(1)
    return np.rint(255 * (t - t.min()) / (t.max() - t.min())).astype(np.int64), np.abs(2 * np.arange(n) - n)


def level(score, chance):
    """The least s_0 with P(sum of 1,536 scores of uniform indices <= s_0) >= chance, by a tilted convolution."""
    size, th = 1 << 19, 0.0015
    p = np.bincount(score) * np.exp(-th * np.arange(score.max() + 1)) / len(score)
    z = p.sum()
    f = np.maximum(np.fft.irfft(np.fft.rfft(p / z, size) ** 1536, size), 0)
    f[f < 1e-13] = 0
    top = int(1536 * score.mean())
    return int(np.searchsorted(np.cumsum(f[:top] * np.exp(th * np.arange(top) + 1536 * np.log(z))), chance))


class Public:
    """The matrix, the table of offsets on the coarse grid and the rule for the refined places."""

    def __init__(self, ahat, sa, sb, count, n, outer=8):
        self.ahat, self.n, self.count, self.step = ahat, n, count, CELL // n
        self.a0, self.a1 = ML.columns(ahat)
        r0, r1 = np.stack([turn(self.a0, e) for e in range(512)]), [turn(self.a1, e) for e in range(outer)]
        self.table = np.concatenate([(((r0 + r) % Q + self.step // 2) // self.step % n).astype(np.uint8) for r in r1])
        score, self.far = scores(sa, sb, count, n)
        self.J = len(self.table)
        self.score, self.s0 = np.tile(score, 2).astype(np.int32), level(score, 4 / self.J)
        self.cut = int(512 * score.mean() - 0.5 * sqrt(512) * score.std())

    def steer(self, low): return best_offset(low, self.table, self.score, self.cut)

    def offset(self, e):
        u = np.zeros(1280, np.int64)
        u[:256], u[256:512] = turn(np.eye(1, 256, dtype=np.int64)[0], e % 512), turn(np.eye(1, 256, dtype=np.int64)[0], e // 512)
        return u, (turn(self.a0, e % 512) + turn(self.a1, e // 512)) % Q

    def places(self, low, e, ties):
        """None if the named offset scores above s_0; else the places nearest an edge, count / 6 in each row."""
        x = low + self.table[e]
        if self.score[x].sum() > self.s0:
            return None
        order = np.argsort((self.far[x % self.n] * 2**32 + ties).reshape(6, 256), axis=1)[:, :self.count // 6]
        return np.sort(order + 256 * np.arange(6)[:, None], axis=None)
