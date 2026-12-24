"""Rings for tables_few_toy.py: GR(2^n, w) for n up to 128 on two limbs, and the field K over GF(2^w) on bytes."""
import numpy as np
from numba import njit

from _moulin_large import EXT, TAPS

U, LOW = np.uint64, np.uint64(0xFFFFFFFF)


@njit(cache=False)
def high(a, b):
    a0, a1, b0, b1 = a & LOW, a >> U(32), b & LOW, b >> U(32)
    mid = a1 * b0 + (a0 * b0 >> U(32))
    return a1 * b1 + (mid >> U(32)) + ((mid & LOW) + a0 * b1 >> U(32))


@njit(cache=False)
def gather(o, a, b):
    for i in range(len(a)):
        for j in range(len(a)):
            lo = a[i, 0] * b[j, 0]
            t = o[i + j, 0] + lo
            o[i + j, 1] += high(a[i, 0], b[j, 0]) + a[i, 0] * b[j, 1] + a[i, 1] * b[j, 0] + U(t < lo)
            o[i + j, 0] = t


@njit(cache=False)
def fold(o, w, taps):
    for i in range(2 * w - 2, w - 1, -1):
        for t in taps:
            k = i - w + t
            o[k, 1] -= o[i, 1] + U(o[k, 0] < o[i, 0])
            o[k, 0] -= o[i, 0]
    return o[:w]


@njit(cache=False)
def wmul(a, b, taps):
    o = np.zeros((2 * len(a) - 1, 2), U)
    gather(o, a, b)
    return fold(o, len(a), taps).copy()


@njit(cache=False)
def wsum(x, sign):
    """sum_j sign[j] x[j] on pairs of limbs."""
    o = np.zeros(x.shape[1:], U)
    for j in range(len(x)):
        for i in range(x.shape[1]):
            if sign[j] > 0:
                t = o[i, 0] + x[j, i, 0]
                o[i, 1] += x[j, i, 1] + U(t < o[i, 0])
                o[i, 0] = t
            else:
                o[i, 1] -= x[j, i, 1] + U(o[i, 0] < x[j, i, 0])
                o[i, 0] -= x[j, i, 0]
    return o


@njit(cache=False)
def wsub(a, b):
    x = np.empty((2, len(a), 2), U)
    x[0], x[1] = a, b
    return wsum(x, np.array([1, -1]))


@njit(cache=False)
def winv(a, taps):
    w = len(a)
    o, x, two = np.zeros((w, 2), U), a.copy(), np.zeros((w, 2), U)
    o[0, 0], two[0, 0] = 1, 2
    for _ in range(w - 1):
        x = wmul(x, x, taps)
        o = wmul(o, x, taps)
    for _ in range(7):
        o = wmul(o, wsub(two, wmul(a, o, taps)), taps)
    return o


@njit(cache=False)
def wweights(nodes, at, taps):
    n, w = nodes.shape[:2]
    out = np.zeros((len(at), n, w, 2), U)
    for j in range(n):
        low = np.zeros((w, 2), U)
        low[0, 0] = 1
        for l in range(n):
            if l != j:
                low = wmul(low, wsub(nodes[j], nodes[l]), taps)
        low = winv(low, taps)
        for t in range(len(at)):
            top = low.copy()
            for l in range(n):
                if l != j:
                    top = wmul(top, wsub(at[t], nodes[l]), taps)
            out[t, j] = top
    return out


@njit(cache=False)
def wapply(wt, x, taps):
    """out[t, i] = sum_j wt[t, j] x[j, i]."""
    w = wt.shape[2]
    out = np.zeros((len(wt), x.shape[1], w, 2), U)
    for t in range(len(wt)):
        for i in range(x.shape[1]):
            o = np.zeros((2 * w - 1, 2), U)
            for j in range(len(x)):
                gather(o, wt[t, j], x[j, i])
            out[t, i] = fold(o, w, taps)
    return out


@njit(cache=False)
def wscale(c, x, taps):
    out = np.zeros_like(x)
    for i in range(len(x)):
        out[i] = wmul(c[i], x[i], taps)
    return out


@njit(cache=False)
def kmul(a, b, k, tab):
    n = len(a)
    o = np.zeros(2 * n - 1, np.uint8)
    for i in range(n):
        for j in range(n):
            o[i + j] ^= tab[a[i], b[j]]
    for i in range(2 * n - 2, n - 1, -1):
        o[i - n + k] ^= o[i]
        o[i - n] ^= o[i]
    return o[:n].copy()


@njit(cache=False)
def kapply(wt, x, tab):
    out = np.zeros((len(wt), x.shape[1]), np.uint8)
    for t in range(len(wt)):
        for j in range(len(x)):
            for i in range(x.shape[1]):
                out[t, i] ^= tab[wt[t, j], x[j, i]]
    return out


def limbs(x):
    """Integers as pairs of limbs."""
    x = np.asarray(x, object) % 2 ** 128
    return np.stack([(x % 2 ** 64).astype(U), (x >> 64).astype(U)], -1)


def ints(x): return x[..., 0].astype(object) + (x[..., 1].astype(object) << 64)
def cut(x, n): return x & np.array([2 ** min(n, 64) - 1, 2 ** max(n - 64, 0) - 1], U)
def add(*xs): return wsum(np.array([np.broadcast_to(x, xs[0].shape).reshape(-1, 2) for x in xs]), np.ones(len(xs), np.int64)).reshape(xs[0].shape)
def sub(a, b): return wsub(np.ascontiguousarray(a).reshape(-1, 2), np.ascontiguousarray(np.broadcast_to(b, a.shape)).reshape(-1, 2)).reshape(a.shape)
def val(x, n): return min([n] + [(v & -v).bit_length() - 1 for v in ints(cut(x, n)).ravel() if v])


class Wide:
    """theta_b = z^b, so coordinate b of y is Tr(z^b y), and dual[b] has coordinate b one and the others zero."""

    def __init__(s, w):
        s.w, s.taps, (s.n, s.k) = w, np.array(TAPS[w]), EXT[w]
        e = limbs(np.eye(w, dtype=int))
        T = [[ints(wmul(e[i], e[j], s.taps)) for j in range(w)] for i in range(w)]
        s.tr = np.array([sum(T[i][j][j] for j in range(w)) % 2 ** 128 for i in range(w)], object)
        m = [[int(T[i][j] @ s.tr) % 2 ** 128 for j in range(w)] + [int(i == j) for j in range(w)] for i in range(w)]
        for i in range(w):
            p = next(r for r in range(i, w) if m[r][i] & 1)
            m[i], m[p] = m[p], m[i]
            v = pow(m[i][i], -1, 2 ** 128)
            m[i] = [x * v % 2 ** 128 for x in m[i]]
            for r in range(w):
                if r != i:
                    m[r] = [(x - m[r][i] * y) % 2 ** 128 for x, y in zip(m[r], m[i])]
        s.dual, s.form = np.array([x[w:] for x in m], object), np.array([[int(T[i][j] @ s.tr) for j in range(w)] for i in range(w)], object)
        num = lambda z: int(sum(int(v & 1) << i for i, v in enumerate(z)))
        pts = s.at(range(2 ** w))
        s.tab = np.array([[num(wmul(a, b, s.taps)[:, 0]) for b in pts] for a in pts], np.uint8)

    def at(s, x): return limbs([[v >> i & 1 for i in range(s.w)] for v in x])
    def embed(s, v): return limbs(np.asarray(v, object) @ s.dual)
    def coords(s, y): return ints(y) @ s.form % 2 ** 128
    def trace(s, y, n=64): return int(ints(y) @ s.tr) % 2 ** n
    def byte(s, wt): return ((wt[..., 0] & U(1)) << np.arange(s.w, dtype=U)).sum(-1).astype(np.uint8)
    def mul(s, a, b): return wmul(a, b, s.taps)
    def by(s, c, x): return wscale(np.ascontiguousarray(np.broadcast_to(c, x.shape)).reshape(-1, s.w, 2), np.ascontiguousarray(x).reshape(-1, s.w, 2), s.taps).reshape(x.shape)
    def dot(s, c, x): return wapply(np.ascontiguousarray(c)[None], np.ascontiguousarray(x)[:, None], s.taps)[0, 0]
    def kmul(s, a, b): return kmul(a, b, s.k, s.tab)
