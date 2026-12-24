"""Rings for large_engine_toy.py and large_engine_costs.py. A = Z_mod, P = A[x]/m(x), L = P[y]/n(y), W = L (x) P with axes (right, y, left).

lanes(n) lifts four lanes in GF(256) to GR(2^n, 8) by Hensel's lemma, on Python integers.
"""
import hashlib
from itertools import combinations_with_replacement

import numpy as np

AES, START = [1, 1, 0, 1, 1, 0, 0, 0], (1, 2, 19, 228)      # x^8 = -(1 + x + x^3 + x^4); four elements of GF(256)
Q = 8380417


def H(*parts, size=32):
    raw = (np.ascontiguousarray(p).tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


def mul8(a, b, mod):
    o = [0] * 15
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            o[i + j] += u * v
    for i in range(14, 7, -1):
        for t, c in enumerate(AES):
            o[i - 8 + t] -= c * o[i]
    return [v % mod for v in o[:8]]


def solve2(rows, target):
    """A set of rows (integers) whose sum over GF(2) is the target, or None; and the rank."""
    base = {}
    for i, r in enumerate(rows):
        c = 1 << i
        while r and r.bit_length() in base:
            x, y = base[r.bit_length()]
            r, c = r ^ x, c ^ y
        if r:
            base[r.bit_length()] = r, c
    c = 0
    while target and target.bit_length() in base:
        x, y = base[target.bit_length()]
        target, c = target ^ x, c ^ y
    return (None if target else c), len(base)


def lanes(n, start=START):
    """v_1..v_4 and the map out with out(v_i v_j) = e_i if i = j and 0 if not, and v_1 + .. + v_4 = 1; the rank of the system modulo 2."""
    v, pairs, unit = [[x >> i & 1 for i in range(8)] for x in start], list(combinations_with_replacement(range(4), 2)), lambda i: [int(t == i) for t in range(8)]
    prod = lambda mod: [mul8(v[i], v[j], mod) for i, j in pairs]
    pack = lambda xs: sum((x & 1) << i for i, x in enumerate(xs))
    cols = [pack(p[t] for p in prod(2)) for t in range(8)]
    out = [[solve2(cols, pack(i == j == b for i, j in pairs))[0] >> t & 1 for t in range(8)] for b in range(4)]
    gap = lambda mod: [(sum(x * y for x, y in zip(out[b], p)) - (i == j == b)) % mod for (i, j), p in zip(pairs, prod(mod)) for b in range(4)]
    jac = [pack(sum(x * y for x, y in zip(out[b], mul8(unit(t), v[j if i == a else i], 2))) * ((i == a) + (j == a)) for i, j in pairs for b in range(4)) for a in range(4) for t in range(8)]
    jac += [pack(p[t] * (b == a) for p in prod(2) for b in range(4)) for a in range(4) for t in range(8)]
    for k in range(1, n):
        step = solve2(jac, pack(x >> k for x in gap(2 << k)))[0]
        if step is None:
            return None
        for i in range(64):
            (v if i < 32 else out)[i // 8 % 4][i % 8] += (step >> i & 1) << k
    mod, u = 1 << n, [sum(c) for c in zip(*v)]
    inv = unit(0)
    for bit in bin(255 * (1 << n - 1) - 1)[2:]:
        inv = mul8(inv, inv, mod)
        inv = mul8(inv, u, mod) if bit == "1" else inv
    uu = mul8(u, u, mod)
    return [mul8(x, inv, mod) for x in v], [[sum(x * y for x, y in zip(o, mul8(unit(t), uu, mod))) % mod for t in range(8)] for o in out], solve2(jac, 0)[1]


def echelon(G, mod, order):
    """Row operations with unit pivots, taken among the columns in 'order'. Gives the reduced matrix and the pivot columns."""
    G, piv, unit = G.copy() % mod, [], (lambda c: c & 1) if mod & 1 == 0 else (lambda c: c != 0)
    for c in order:
        r = len(piv)
        if r == len(G):
            break
        at = np.flatnonzero(unit(G[r:, c]))
        if len(at):
            G[[r, r + at[0]]] = G[[r + at[0], r]]
            G[r] = G[r] * pow(int(G[r, c]), -1, mod) % mod
            rows = np.flatnonzero(G[:, c])
            rows = rows[rows != r]
            G[rows] = G[rows] ^ G[r] if mod == 2 else (G[rows] - np.outer(G[rows, c], G[r])) % mod
            piv.append(c)
    return G, piv


def mm(a, b, mod):
    """A matrix product modulo mod, exact in double precision."""
    if mod == 2:
        return (a.astype(np.float32) @ b.astype(np.float32)).astype(np.int64) & 1
    lo, hi = (a & 4095).astype(float), (a >> 12).astype(float)
    part = lambda x: sum(((x @ (b >> s & 4095).astype(float)).astype(np.int64) % mod << s) % mod for s in (0, 12))
    return (part(lo) + (part(hi) % mod << 12)) % mod


class Ring:
    def __init__(s, name, mod):
        s.name, s.mod, prime = name, mod, mod & 1
        s.w, s.l, s.e = (1, 1, 3) if prime else (8, 4, 9)
        s.mx, s.my = ([0], [-10, 0, 0]) if prime else (AES, [1, 0, 0, 0, 1, 0, 0, 0, 0])      # 10 is no cube modulo q; y^9 + y^4 + 1
        e = np.eye(s.w, dtype=np.int64)
        s.one, s.tr = e[0], np.array([np.trace(s.mat(x)) % mod for x in e])
        s.gram = np.array([[s.mul(a, b) @ s.tr % mod for b in e] for a in e])
        s.dual = s.inverse(s.gram)                                   # Tr(dual[t] z) = z[t]
        s.IN, s.OUT = (e, e) if prime else (lambda x: (np.array(x[0]), np.array(x[1]).T))(lanes(mod.bit_length() - 1))
        rest = echelon(np.c_[s.IN.T, e], mod, range(s.l + s.w))[0][s.l:, s.l:]
        s.off = rest.T                                               # z @ off = 0 exactly on the image of in
        s.eps = np.zeros((s.w, s.e, s.w), np.int64)
        s.eps[:, 0, :] = s.dual.T

    def inverse(s, A):
        n = len(A)
        return echelon(np.c_[A, np.eye(n, dtype=np.int64)], s.mod, range(n))[0][:, n:]

    def cut(s, o, axis, m):
        o, n = np.moveaxis(o % s.mod, axis, 0), len(m)
        for i in range(len(o) - 1, n - 1, -1):
            for t, c in enumerate(m):
                if c:
                    o[i - n + t] -= c * o[i]
            o[i - 1] %= s.mod
        return np.moveaxis(o[:n] % s.mod, 0, axis)

    def mul(s, a, b):
        o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-1] + (2 * s.w - 1,), np.int64)
        for i in range(s.w):
            o[..., i:i + s.w] += a[..., i:i + 1] * b
        return s.cut(o, -1, s.mx)

    def mat(s, c): return s.mul(np.eye(s.w, dtype=np.int64), c[..., None, :])      # z @ mat(c) = z c
    def at(s, x): return np.array([x % s.mod]) if s.w == 1 else np.array([x >> i & 1 for i in range(8)])
    def inv(s, a): return s.inverse(s.mat(a))[0]

    def lagrange(s, nodes, xs):
        """Weights [x, node] in P."""
        out = np.zeros((len(xs), len(nodes), s.w), np.int64)
        d = (xs[:, None] - nodes[None]) % s.mod
        for i, n in enumerate(nodes):
            top, low = np.tile(s.one, (len(xs), 1)), s.one
            for t, m in enumerate(nodes):
                if t != i:
                    top, low = s.mul(top, d[:, t]), s.mul(low, (n - m) % s.mod)
            out[:, i] = s.mul(top, s.inv(low))
        return out

    def big(s, wt): return s.mat(wt).transpose(1, 2, 0, 3).reshape(wt.shape[1] * s.w, wt.shape[0] * s.w)      # points at nodes -> points at xs, over A

    def lm(s, a, b):
        o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-2] + (2 * s.e - 1, 2 * s.w - 1), np.int64)
        for i in range(s.e):
            for t in range(s.w):
                o[..., i:i + s.e, t:t + s.w] += a[..., i:i + 1, t:t + 1] * b
        return s.cut(s.cut(o, -1, s.mx), -2, s.my)

    def wm(s, a, b):
        o = np.zeros(np.broadcast_shapes(a.shape, b.shape)[:-3] + (2 * s.w - 1, s.e, s.w), np.int64)
        for i in range(s.w):
            o[..., i:i + s.w, :, :] += s.lm(a[..., i:i + 1, :, :], b)
        return s.cut(o, -3, s.mx)

    def up(s, p): return p[..., None, :] * np.eye(s.e, 1, dtype=np.int64)                          # P into L
    def right(s, p): return p[..., None, None] * s.up(s.one)                                        # P into W as 1 (x) p
    def sl(s, p, a): return np.einsum("...ti,...ij->...tj", a, s.mat(p)) % s.mod                    # p times an element of L
    def sw(s, p, a): return np.einsum("...ij,...ity->...jty", s.mat(p), a) % s.mod                  # (1 (x) p) times an element of W
    def txy(s, a, b): return s.lm(a, np.einsum("ik,...kty->...ity", s.gram, b) % s.mod).sum(-3) % s.mod      # T(a b)

    def rnd(s, shape, *label):
        n = int(np.prod(shape))
        if s.mod == 2:
            return np.unpackbits(np.frombuffer(H(*label, size=-(-n // 8)), np.uint8))[:n].astype(np.int64).reshape(shape)
        return (np.frombuffer(H(*label, size=8 * n), np.uint64) % np.uint64(s.mod)).astype(np.int64).reshape(shape)
