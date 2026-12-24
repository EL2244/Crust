"""Rings and the wedge dealing for seed_dealt_toy.py. P is GF(32) or GR(16, 5), L = P[y]/(y^52 + y^3 + 1), and W = L (x) P."""
import hashlib
from itertools import combinations

import numpy as np


def H(*parts, size=32):
    raw = (np.ascontiguousarray(p).tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


def solve(A, b=None, mod=2):
    """Row reduction with unit pivots. Gives the inverse, or a solution of x A = b over GF(2) with the list of coordinates that b fixes."""
    A = np.array(A, np.int64) % mod
    n, m = A.shape
    T, piv, r = np.eye(n, dtype=np.int64), [], 0
    for c in range(m):
        at = next((i for i in range(r, n) if A[i, c] & 1), None)
        if at is None:
            continue
        A[[r, at]], T[[r, at]] = A[[at, r]], T[[at, r]]
        u = pow(int(A[r, c]), -1, mod)
        A[r], T[r] = A[r] * u % mod, T[r] * u % mod
        k = A[:, c].copy()
        k[r] = 0
        A, T = (A - np.outer(k, A[r])) % mod, (T - np.outer(k, T[r])) % mod
        piv.append(c)
        r += 1
        if r == n:
            break
    if b is None:
        return T
    return np.array(b)[piv] @ T[:r] % mod, [i for i in range(n) if not T[r:, i].any()]


class Ring:
    def __init__(s, mod):
        s.mod, s.seen, e = mod, {}, np.eye(5, dtype=np.int64)
        s.one, s.tr = e[0], np.array([np.trace(s.mat(e[i])) % mod for i in range(5)])
        s.dual = solve([[s.mul(a, b) @ s.tr % mod for b in e] for a in e], mod=mod)          # Tr(dual[t] z) = z[t]
        raw, u = np.array([[1, -1, 0, 0, 0], [0, 1, 0, 0, 0], [0, -1, 1, 0, 0]]) % mod, np.array([1, -1, 1, 0, 0]) % mod
        s.IN = s.mul(raw, s.inv(u))
        s.OUT = s.mat(s.mul(u, u)) @ np.array([[1, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 0], [0, 1, 1]]) % mod
        s.theta = s.OUT.T @ s.dual % mod
        rest = next(np.array([e[a], e[b]]) for a, b in combinations(range(5), 2) if round(np.linalg.det(np.r_[s.IN, [e[a], e[b]]])) & 1)
        co = solve(np.r_[s.IN, rest], mod=mod)[:, 3:]
        s.off = {"wire": co @ rest % mod, "ker": np.outer(s.tr, s.one) * pow(5, -1, mod) % mod, "all": 0 * e}      # z -> its part off the domain
        s.ann, s.rest = {"wire": co.T @ s.dual % mod, "ker": s.one[None], "all": e[:0]}, rest
        s.eps = np.zeros((5, 5, 52), np.int64)
        s.eps[:, :, 0] = s.dual.T

    def cut(s, w, axis):
        w = np.moveaxis(w, axis, 0).copy()
        n, k = (5, 2) if len(w) <= 9 else (52, 3)
        for i in range(len(w) - 1, n - 1, -1):
            w[i - n + k] -= w[i]
            w[i - n] -= w[i]
        return np.moveaxis(w[:n] % s.mod, 0, axis)

    def mul(s, a, b):
        o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (9,), np.int64)
        for i in range(5):
            o[..., i:i + 5] += a[..., i:i + 1] * b
        return s.cut(o, -1)

    def mat(s, c): return s.mul(np.eye(5, dtype=np.int64), c)
    def at(s, j): return np.array([j >> i & 1 for i in range(5)])

    def power(s, a, e, mul, o):
        for bit in bin(e)[2:]:
            o = mul(o, o)
            o = mul(o, a) if bit == "1" else o
        return o

    def inv(s, a): return s.power(a, 31 * (s.mod // 2) - 1, s.mul, s.one)

    def weight(s, x, node, nodes):
        k = x, node, tuple(nodes)
        if k not in s.seen:
            top = low = s.one
            for m in nodes:
                if m != node:
                    top, low = s.mul(top, s.at(x) - s.at(m)), s.mul(low, s.at(node) - s.at(m))
            s.seen[k] = s.mul(top, s.inv(low % s.mod))
        return s.seen[k]

    def big(s, a, b, k, add=None):
        """Products on the last k axes (2 for L, 3 for W), summed over one axis if asked."""
        size, ax = (9,) * (k - 1) + (104,), tuple(range(-k, 0))
        p = np.fft.rfftn(a, size, ax) * np.fft.rfftn(b, size, ax)
        o = np.rint(np.fft.irfftn(p if add is None else p.sum(add), size, ax)).astype(np.int64)[..., :103]
        for i in ax:
            o = s.cut(o, i)
        return o

    def lm(s, a, b, add=None): return s.big(a, b, 2, add)
    def up(s, p): return np.asarray(p)[..., None] * np.eye(1, 52, dtype=np.int64)[0] % s.mod      # P into L
    def right(s, p): return np.asarray(p)[..., None, None] * s.up(s.one) % s.mod                    # P into W as 1 (x) p
    def sl(s, p, a): return np.einsum("...ij,...it->...jt", s.mul(np.eye(5, dtype=np.int64), p[..., None, :]), a) % s.mod      # p times L
    def sw(s, p, a): return np.einsum("...ij,...ixt->...jxt", s.mul(np.eye(5, dtype=np.int64), p[..., None, :]), a) % s.mod    # (1 (x) p) times W
    def T(s, a): return np.einsum("i,...ixt->...xt", s.tr, a) % s.mod
    def rnd(s, shape, *label): return (np.frombuffer(H(*label, size=int(np.prod(shape))), np.uint8).astype(np.int64) % s.mod).reshape(shape)
    def linv(s, a): return s.power(a, 2 ** 260 - 2, s.lm, s.up(s.one))

    def basis(s, n, z):
        d, out = [z - s.up(s.at(m)) for m in range(n)], []
        for m in range(n):
            top, low = s.up(s.one), s.one
            for i in range(n):
                if i != m:
                    top, low = s.lm(top, d[i] % s.mod), s.mul(low, s.at(m) - s.at(i))
            out.append(s.sl(s.inv(low % s.mod), top))
        return np.array(out)

    def value(s, pts, who, x, scale):
        return sum(scale(s.weight(x, j + 1, [i + 1 for i in who]), pts[j]) for j in who) % s.mod

    def fits(s, pts, f, scale):
        who = list(range(len(pts)))
        return all((s.value(pts, who[:f + 1], j + 1, scale) == pts[j]).all() for j in who[f + 1:])


def wedge(R, M, f, g, d, n, key, label):
    """n sharings from dealer d: the true points of all parties, the lists' part that each receiver reads, and U."""
    rec, s, a = [j for j in range(M) if j != d], M - f - 2, g - 1
    rec = rec[d % len(rec):] + rec[:d % len(rec)]
    U, base = rec[:s], rec[s:]
    col = {p: [R.one * (i == k) for i in range(s)] for k, p in enumerate(U)}
    col.update({p: [-R.weight(u + 1, p + 1, [b + 1 for b in base]) % R.mod for u in U] for p in base})
    memo = {(): {(): R.one}}

    def h(B):
        if B not in memo:
            memo[B] = o = {}
            for J, c in h(B[1:]).items():
                for i in set(range(s)) - set(J):
                    K = tuple(sorted(J + (i,)))
                    o[K] = (o.get(K, 0) + (-1) ** K.index(i) * R.mul(col[B[0]][i], c)) % R.mod
        return memo[B]
    polys = list(combinations(range(s), a - 1))
    m = -(-n // len(polys))
    u, D = {p: {J: np.zeros((m, 5), np.int64) for J in polys} for p in rec}, {}
    for B in combinations(sorted(rec), a):
        w = R.rnd((m, 5), key(B + (d,)), label, d)
        for at, p in enumerate(B):
            for J, c in h(B[:at] + B[at + 1:]).items():
                u[p][J] = (u[p][J] + (-1) ** at * w @ R.mat(c)) % R.mod
        for K, c in h(B).items():
            D[K] = (D.get(K, 0) + w @ R.mat(c)) % R.mod
    cut = {p: np.zeros((m * len(polys), 5), np.int64) for p in range(M)}
    for i, p in enumerate(U):
        cut[p] = np.concatenate([0 * u[p][J] if i in J else (-1) ** tuple(sorted(J + (i,))).index(i) * D[tuple(sorted(J + (i,)))] % R.mod for J in polys])
    pts = {p: (np.concatenate([u[p][J] for J in polys]) - cut[p]) % R.mod for p in rec}
    pts[d] = sum(pts[b] @ R.mat(R.weight(d + 1, b + 1, [c + 1 for c in base])) for b in base) % R.mod
    return np.array([pts[p][:n] for p in range(M)]), np.array([cut[p][:n] for p in range(M)]), U


B, Z = Ring(2), Ring(16)
