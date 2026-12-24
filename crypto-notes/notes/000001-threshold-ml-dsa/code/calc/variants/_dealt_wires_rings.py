"""Rings with a check ring of degree 7 or 52, and the wedge dealing as each party computes it, for seed_dealt_wires.py."""
import functools
from itertools import combinations

import numpy as np

from _seed_dealt import Ring, solve

LOW = {7: 1, 52: 3}      # the check ring is P[y]/(y^d + y^k + 1)


class Wide(Ring):
    """P with four domains, L = P[y] of degree d, and W = L (x) P. An element of L has the shape (5, d), one of W (5, 5, d), with P in front."""

    def __init__(s, mod, d):
        s.d = d
        super().__init__(mod)
        e = np.eye(5, dtype=np.int64)
        s.name, s.eps = "E" if mod == 2 else "R", np.zeros((5, 5, d), np.int64)
        s.eps[:, :, 0] = s.dual.T
        s.off["plain"], s.ann["plain"] = np.diag([0, 1, 1, 1, 1]), s.dual[1:]
        s.kind = {"wire": (s.IN, s.OUT, s.theta), "plain": (e[:1], e[:, :1], s.dual[:1]), "all": (e, e, s.dual)}

    def cut(s, w, axis):
        w = np.moveaxis(w, axis, 0).copy()
        n, k = (5, 2) if len(w) <= 9 else (s.d, LOW[s.d])
        for i in range(len(w) - 1, n - 1, -1):
            w[i - n + k] -= w[i]
            w[i - n] -= w[i]
        return np.moveaxis(w[:n] % s.mod, 0, axis)

    def big(s, a, b, k, add=None):
        size, ax = (9,) * (k - 1) + (2 * s.d,), tuple(range(-k, 0))
        p = np.fft.rfftn(a, size, ax) * np.fft.rfftn(b, size, ax)
        o = np.rint(np.fft.irfftn(p if add is None else p.sum(add), size, ax)).astype(np.int64)[..., :2 * s.d - 1]
        for i in ax:
            o = s.cut(o, i)
        return o

    def up(s, p): return np.asarray(p)[..., None] * np.eye(1, s.d, dtype=np.int64)[0] % s.mod
    def linv(s, a): return s.power(a, (2 ** (5 * s.d) - 1) * (s.mod // 2) - 1, s.lm, s.up(s.one))
    def by(s, c, v): return v @ s.mat(c) % s.mod
    def two(s, a): return a.reshape(-1, s.d, 5).transpose(0, 2, 1)                                   # elements of P into L
    def three(s, a): return a.reshape(-1, 5 * s.d, 5).transpose(0, 2, 1).reshape(-1, 5, 5, s.d)      # elements of P into W
    def over(s, j, who, x=0): return s.weight(x, j + 1, [i + 1 for i in who])
    def at0(s, pts, scale, x=0): return sum(scale(s.over(j, list(pts), x), p) for j, p in pts.items()) % s.mod
    def node(s, z): return not (z[:, 1:] % 2).any() and int((z[:, 0] % 2) @ [1, 2, 4, 8, 16]) < 15

    def deg(s, pts, f, scale):
        """Do the points, a dict by party, lie on a polynomial of degree f? Gives the test and the value from the first f + 1."""
        who = sorted(pts)
        base = {j: pts[j] for j in who[:f + 1]}
        return all((s.at0(base, scale, j + 1) == pts[j]).all() for j in who[f + 1:]), s.at0(base, scale)

    def weights(s, dg, n, label):
        k = int(n ** .5) + 1
        return s.lm(s.rnd((k, 1, 5, s.d), dg, label, s.name, 0), s.rnd((k, 5, s.d), dg, label, s.name, 1)).reshape(-1, 5, s.d)[:n]

    def spread(s, V, b):
        V = V.reshape((b, -1) + V.shape[1:])
        return list(V) + [sum(s.sl(s.weight(m, i, range(b)), V[i]) for i in range(b)) % s.mod for m in range(b, 2 * b - 1)]

    def fold(s, V, b, w): return s.lm(w[:, None, None], V.reshape((b, -1) + V.shape[1:]), 0)


@functools.cache
def rings(d): return Wide(2, d), Wide(16, d)


def blocks(n):
    out = []
    while n > 8:
        out, n = [8] + out, -(-n // 8)
    return [max(n, 2)] + out


class Deal:
    """The public part of the dealings of one dealer: receivers, the parties U that subtract, and minors of columns."""

    def __init__(s, R, M, f, g, d, drawn):
        s.R, s.d, s.a, s.s = R, d, g - 1, M - f - 2
        s.rec = [j for j in range(M) if j != d]
        s.U = [s.s if u == d else u for u in range(s.s)] if drawn else [(d + 1 + i) % M for i in range(s.s)]
        s.base = [j for j in s.rec if j not in s.U]
        s.col = {p: [R.one * (i == k) for i in range(s.s)] for k, p in enumerate(s.U)}
        s.col.update({p: [-R.over(p, s.base, u + 1) % R.mod for u in s.U] for p in s.base})
        s.memo, s.polys, s.sets = {(): {(): R.one}}, list(combinations(range(s.s), s.a - 1)), list(combinations(s.rec, s.a))
        s.rows = list(combinations(range(s.s), s.a))

    def h(s, B):
        if B not in s.memo:
            s.memo[B] = o = {}
            for J, c in s.h(B[1:]).items():
                for i in set(range(s.s)) - set(J):
                    K = tuple(sorted(J + (i,)))
                    o[K] = (o.get(K, 0) + (-1) ** K.index(i) * s.R.mul(s.col[B[0]][i], c)) % s.R.mod
        return s.memo[B]

    def draft(s, p, m, w):
        """Points of receiver p before its slice, from the values w(B) of the sets that hold it. Five neighbours share a coordinate."""
        u = {J: np.zeros((m, 5), np.int64) for J in s.polys}
        for B in s.sets:
            if p in B:
                at = B.index(p)
                for J, c in s.h(B[:at] + B[at + 1:]).items():
                    u[J] = (u[J] + (-1) ** at * s.R.by(c, w(B))) % s.R.mod
        return np.concatenate([u[J] for J in s.polys])

    def listed(s, m, w):
        D = {K: np.zeros((m, 5), np.int64) for K in s.rows}
        for B in s.sets:
            for K, c in s.h(B).items():
                D[K] = (D[K] + s.R.by(c, w(B))) % s.R.mod
        return np.array([D[K] for K in s.rows], np.int64).reshape(len(s.rows), m, 5)

    def cutter(s, p, D):
        """What receiver p subtracts, from the list D."""
        m = D.shape[1]
        if p not in s.U:
            return np.zeros((m * len(s.polys), 5), np.int64)
        i = s.U.index(p)
        part = lambda K: (-1) ** K.index(i) * D[s.rows.index(K)] % s.R.mod
        return np.concatenate([np.zeros((m, 5), np.int64) if i in J else part(tuple(sorted(J + (i,)))) for J in s.polys])

    def whole(s, m, w):
        """The dealer's own points and the values at 0."""
        pts = {b: s.draft(b, m, w) for b in s.base}
        return s.R.at0(pts, s.R.by, s.d + 1), s.R.at0(pts, s.R.by)


deal = functools.cache(Deal)


def count(D, n, out=1): return 5 * -(-n // (5 * out * len(D.polys)))      # deals for n sharings, in fives


def extract(R, M, f, parts, n, groups):
    """M - f outputs from one dealing of each party, by a Vandermonde matrix. With groups, an entry acts on five sharings as a matrix over the base."""
    outs = []
    for o in range(M - f):
        tot = 0
        for p in range(M):
            m, x = R.mat(R.power(R.at(p + 1), o, R.mul, R.one)), parts[p]
            tot = tot + (np.einsum("ab,gbx->gax", m, x.reshape(-1, 5, 5)).reshape(-1, 5) if groups else x @ m)
        outs.append(tot % R.mod)
    return np.concatenate(outs)[:n]
