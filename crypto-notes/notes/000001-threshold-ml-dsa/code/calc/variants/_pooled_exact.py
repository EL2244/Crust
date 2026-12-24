"""The line for exact weights, in the two models of _pooled_pick.py with the constants of _pooled_levers.py.
An interval has the length over * exp(xi - w/2 + z - vd/2), where z is normal of variance vd and stands for the uniform steps of the low part. There is no cap and no margin."""
import numpy as np
from math import log
from scipy.special import logsumexp
import _pooled_pick as pp
import _pooled_levers as levers

STEP = log(2) / 32
VD, OVER = 101 * STEP ** 2 / 12, 1.012      # 6T - 1 uniform steps at T = 17; one more step at its upper end, and the fine parts


def power(pm, over, K, n):
    out = None
    while K:
        if K & 1:
            if out is None:
                out = pm, over
            else:
                c = np.convolve(out[0], pm); out = c[:n], out[1] + over + c[n:].sum()
        K >>= 1
        if K:
            c = np.convolve(pm, pm); over = 2 * over + c[n:].sum(); pm = c[:n]
    return out


def cells(v, tail, top=5.4, share=3.0):
    """For each model: the grid of scores, the variances that the weights subtract, and a generator of (log weight, masses)."""
    s = np.sqrt(v); w = v * (1 + pp.DELTA); x = np.linspace(-1, 1, 641) * (24 if tail else 15) * np.sqrt(v + 0.004)

    def first():
        rho = np.linspace(0.8, 3.8, 16) if tail else np.linspace(0.8, 2.1, 9); lr = 99 * np.log(rho) - 100 * rho; lr -= logsumexp(lr)
        g0 = np.array([0., 4, 8, 12]) if tail else np.array([-2., 0, 2, 4, 6, 8, 10]); lg = -np.maximum(g0 - 4, 0) ** 2 / 2 if tail else -g0 * g0 / 2 - logsumexp(-g0 * g0 / 2)
        for r, a in zip(rho, lr):
            for g, b in zip(g0, lg):
                if tail or a + b > -62:
                    u2 = (x[None] - pp.MU / 16 * s * g) ** 2 / (pp.ROOM * w[:, None] * r * 256); lw = np.where(u2 < 1, 126.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
                    yield a + b, np.exp(lw - logsumexp(lw, axis=1)[:, None] + pp.LMASS[:, None])
    rest = (128 - top) / 127; A = (np.arange(16) + .5) * pp.CUT / 16; la = -A / pp.DIP; la -= logsumexp(la)
    ph, vb = np.cos(np.pi * (np.arange(12) + .5) / 12), v * rest * (128 - A) / 128

    def second():
        E = np.arange(8., 260, 8) if tail else np.arange(1., 60, 2); lE = 8 - E if tail else -E - logsumexp(-E)
        rho = np.linspace(1, 3, 9) if tail else np.linspace(.76, 1.9, 11); lr = 126 * np.log(rho) - 127 * rho; lr -= logsumexp(lr)
        g0 = np.array([-2., 0, 2, 4, 6, 8]); lg = -g0 * g0 / 2; lg -= logsumexp(lg)
        for e, l0 in zip(E, lE):
            for r, l1 in zip(rho, lr):
                for g, l2 in zip(g0, lg):
                    if l0 + l1 + l2 > (-150 if tail else -60):
                        sh = np.sqrt(pp.ROOM * v * top * e / 64 * A)[:, None] * ph[None] + pp.COMMON / 16 * s * g * np.sqrt(rest * r + top * e * share / 128)
                        u2 = (x[None, None] - sh[:, :, None]) ** 2 / (pp.ROOM * vb[:, None, None] * r * 254)
                        lw = np.where(u2 < 1, 125.5 * np.log1p(-np.minimum(u2, 1 - 1e-12)), -1e9)
                        yield l0 + l1 + l2, np.exp(lw - logsumexp(lw, axis=2)[:, :, None]).mean(axis=1) * np.exp(la)[:, None]
    return x, ((w, first), (vb + v * top * A / 128, second))


def sums(v, K, G, vd, over, eps=0.0, tail=False, n=400):
    """For each model the masses of S_K on a grid of n cells up to G, the mass past G, and a bound on the mean of S_K past G."""
    x, models = cells(v, tail); k = np.arange(len(x)); dx = x[1] - x[0]
    blur = np.exp(-((k[:, None] - k[None]) * dx) ** 2 / (2 * vd)) / np.exp(-(np.arange(-len(x), len(x)) * dx) ** 2 / (2 * vd)).sum() if vd else np.eye(len(x))
    for w, draw in models:
        L = np.array([over * np.exp(x - y / 2 - vd / 2) + eps for y in w]); big = L > G - 2 * G / n
        j = np.minimum(L / (G / n), n - 1.001); lo = np.floor(j).astype(int); f = j - lo; tot, past, mean = np.zeros(n), 0, 0
        for l, m in draw():
            m = m @ blur
            pm, o = power(np.bincount(lo[~big], (m * (1 - f))[~big], n) + np.bincount(lo[~big] + 1, (m * f)[~big], n), m[big].sum(), K, n)
            tot += np.exp(l) * pm; past += np.exp(l) * o; mean += np.exp(l) * (2 * G * o + K * (m * L)[big].sum())
        yield np.arange(n) * G / n, tot, past, mean


def excess(y, tot):
    return np.cumsum((tot * y)[::-1])[::-1] - y * np.cumsum(tot[::-1])[::-1]


def line(v, K, rank, vd=VD, over=OVER, eps=0.0, loss=73):
    """The least R0 in each model at which the mean of (S_K - R0)_+ / R0 is under 2^-loss."""
    levers.setting(6, 5.4, True, rank)
    G = 1.6 * K + 2.2 * np.exp(10 * np.sqrt(v + vd))
    return [float(y[np.flatnonzero((excess(y, tot) + mean) / np.maximum(y, 1e-9) < 2.0 ** -loss)[0]]) for y, tot, _, mean in sums(v, K, G, vd, over, eps, n=600)]


def wrap(v, K, rank, R, at, vd=VD, over=OVER):
    """log2 of the mean of min(1, (S_K - at R)_+ / R) in the worse model."""
    levers.setting(6, 5.4, True, rank)
    return max(float(np.log2(excess(y, tot)[np.searchsorted(y, at * R) - 1] / R + past + 1e-300)) for y, tot, past, _ in sums(v, K, (at + 0.4) * R, vd, over, tail=True))
