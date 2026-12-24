"""Rings for moulin_large_toy.py: GR(2^n, w) as quotients of GR(2^64, w), lanes, check rings, weights and dealing."""
from itertools import combinations

import numpy as np
from numba import njit

Q, U = 8380417, np.uint64
TAPS, EXT = {5: (0, 2), 8: (0, 1, 3, 4)}, {5: (52, 3), 8: (33, 13)}      # X^w = -sum X^t; y^n = -y^k - 1
ROOT = next(c for c in range(2, 99) if pow(c, (Q - 1) // 11, Q) != 1)      # F = F_q[X]/(X^11 - ROOT)


@njit(cache=False)
def mul(a, b, taps):
    w = len(a)
    o = np.zeros(2 * w - 1, np.uint64)
    for i in range(w):
        for j in range(w):
            o[i + j] += a[i] * b[j]
    for i in range(2 * w - 2, w - 1, -1):
        for t in taps:
            o[i - w + t] -= o[i]
    return o[:w]


@njit(cache=False)
def inv(a, taps):
    w = len(a)
    o, x = np.zeros(w, np.uint64), a.copy()
    o[0] = 1
    for _ in range(w - 1):      # a^(2^w - 2) inverts modulo 2, and Newton's steps double the digits
        x = mul(x, x, taps)
        o = mul(o, x, taps)
    for _ in range(6):
        t = -mul(a, o, taps)
        t[0] += np.uint64(2)
        o = mul(o, t, taps)
    return o


@njit(cache=False)
def weights(nodes, at, taps):
    """out[t, j]: the Lagrange weight of node j at the point at[t]."""
    n, w = nodes.shape
    out = np.zeros((len(at), n, w), np.uint64)
    for j in range(n):
        low = np.zeros(w, np.uint64)
        low[0] = 1
        for l in range(n):
            if l != j:
                low = mul(low, nodes[j] - nodes[l], taps)
        low = inv(low, taps)
        for t in range(len(at)):
            top = low.copy()
            for l in range(n):
                if l != j:
                    top = mul(top, at[t] - nodes[l], taps)
            out[t, j] = top
    return out


@njit(cache=False)
def apply(wt, x, taps):
    """out[t, i] = sum_j wt[t, j] x[j, i]."""
    m, n, w = wt.shape
    out, e, mat = np.zeros((m, x.shape[1], w), np.uint64), np.eye(w).astype(np.uint64), np.zeros((w, w), np.uint64)
    for t in range(m):
        for j in range(n):
            for a in range(w):
                mat[a] = mul(e[a], wt[t, j], taps)
            for i in range(x.shape[1]):
                for a in range(w):
                    v = x[j, i, a]
                    for c in range(w):
                        out[t, i, c] += v * mat[a, c]
    return out


@njit(cache=False)
def scale(c, x, taps):
    """c[i] x[i], row by row."""
    out = np.zeros_like(x)
    for i in range(len(x)):
        out[i] = mul(c[i], x[i], taps)
    return out


@njit(cache=False)
def dot(a, b, k, taps):
    """sum_g a[g] b[g] in R[y]/(y^n + y^k + 1)."""
    g, n, w = a.shape
    o = np.zeros((2 * n - 1, 2 * w - 1), np.uint64)
    for h in range(g):
        for i in range(n):
            for s in range(w):
                v = a[h, i, s]
                if v:
                    for j in range(n):
                        for t in range(w):
                            o[i + j, s + t] += v * b[h, j, t]
    for i in range(2 * n - 2, n - 1, -1):
        o[i - n + k] -= o[i]
        o[i - n] -= o[i]
    for s in range(2 * w - 2, w - 1, -1):
        for t in taps:
            o[:, s - w + t] -= o[:, s]
    return o[:n, :w].copy()


@njit(cache=False)
def fdot(a, b, root):
    """sum_g a[g] b[g] in F."""
    o = np.zeros(21, np.int64)
    for h in range(len(a)):
        for i in range(11):
            for j in range(11):
                o[i + j] = (o[i + j] + a[h, i] * b[h, j]) % 8380417
    o[:10] = (o[:10] + root * o[11:]) % 8380417
    return o[:11].copy()


def solve2(A, b):
    """One solution of A x = b over GF(2), for the columns of b, or None."""
    A, b, piv, r = A.copy() % 2, b.copy() % 2, [], 0
    for c in range(A.shape[1]):
        at = next((i for i in range(r, len(A)) if A[i, c]), None)
        if at is None:
            continue
        A[[r, at]], b[[r, at]] = A[[at, r]], b[[at, r]]
        for i in np.flatnonzero(A[:, c]):
            if i != r:
                A[i] ^= A[r]; b[i] ^= b[r]
        piv.append(c); r += 1
        if r == len(A):
            break
    if b[r:].any():
        return None
    x = np.zeros((A.shape[1], b.shape[1]), np.uint8)
    x[piv] = b[:r]
    return x


def irreducible(n):
    """The first polynomial x^n + ... + 1 over GF(2), as an integer, with x^(2^i) - x prime to it for i <= n / 2."""
    def red(a, p):
        while a.bit_length() >= p.bit_length():
            a ^= p << a.bit_length() - p.bit_length()
        return a
    def good(p):
        x = 2
        for _ in range(n // 2):
            x = red(int("0".join(bin(x)[2:]), 2), p)
            a, b = p, x ^ 2
            while b:
                a, b = b, red(a, b)
            if a != 1:
                return False
        return True
    return next(p for p in range(2 ** n + 1, 2 ** (n + 1), 2) if good(p)), good


class Ring:
    def __init__(s, w, L):
        s.w, s.L, s.taps, (s.n, s.k) = w, L, np.array(TAPS[w]), EXT[w]
        assert irreducible(s.n)[1](2 ** s.n + 2 ** s.k + 1)
        e = np.eye(w, dtype=U)
        s.T = np.array([[mul(e[i], e[j], s.taps) for j in range(w)] for i in range(w)])      # X^i X^j
        tr = np.array([sum(s.T[i, j, j] for j in range(w)) for i in range(w)], U)
        B = s.T @ tr
        D = solve2((B % U(2)).astype(np.uint8), np.eye(w, dtype=np.uint8)).astype(U)
        for _ in range(6):
            D = D @ (U(2) * e - B @ D)
        s.tr, s.one = tr, D[0]      # Tr(one y) = y for a plain y
        s.IN, s.OUT = s.lanes()
        s.theta = s.OUT.T @ D      # out_b(z) = Tr(theta_b z)

    def at(s, x): return np.array([[v >> i & 1 for i in range(s.w)] for v in x], U)

    def lanes(s):
        """v_1, ..., v_L with sum 1 and a map out with out(v_i v_j) = [i = j] e_i: a search modulo 2, then a lift digit by digit."""
        w, L, pairs = s.w, s.L, [(i, j) for i in range(s.L) for j in range(i, s.L)]
        want = np.array([[int(i == j == b) for b in range(L)] for i, j in pairs], U)
        rest = lambda V, O: np.r_[(np.array([mul(V[i], V[j], s.taps) for i, j in pairs]) @ O - want).ravel(), V.sum(0) - np.eye(w, dtype=U)[0]]
        table = s.at(range(2 ** w))
        num = lambda z: int(sum(int(v & U(1)) << i for i, v in enumerate(z)))
        prod = [[num(mul(a, b, s.taps)) for b in table] for a in table]
        def rank(xs):
            base = []
            for x in xs:
                for y in base:
                    x = min(x, x ^ y)
                base += [x] * bool(x)
            return len(base)
        for head in combinations(range(2, 2 ** w), L - 1):
            v = list(head) + [1]
            for x in head:
                v[-1] ^= x
            cross = [prod[a][b] for a, b in combinations(v, 2)]
            if rank(cross[:L + 1]) > w - L or rank(cross) > w - L or rank(cross + v) != rank(cross) + L:
                continue
            V = table[v]
            O = solve2(s.at([prod[v[i]][v[j]] for i, j in pairs]).astype(np.uint8), want.astype(np.uint8)).astype(U)
            z = np.r_[V.ravel(), O.ravel()]
            split = lambda z: (z[:L * w].reshape(L, w), z[L * w:].reshape(w, L))
            J = np.array([(rest(*split(z + U(2) * d)) - rest(*split(z))) >> U(1) & U(1) for d in np.eye(len(z), dtype=U)], np.uint8).T
            for i in range(1, 64):
                d = solve2(J, (rest(*split(z)) >> U(i) & U(1)).astype(np.uint8)[:, None])
                if d is None:
                    break
                z = z + (d[:, 0].astype(U) << U(i))
            else:
                assert not rest(*split(z)).any()
                return split(z)

    def dot(s, a, b, n=4): return dot(a, b, s.k, s.taps) % U(2 ** n)


def qweights(nodes, at):
    out = np.zeros((len(at), len(nodes)), np.int64)
    for j, x in enumerate(nodes):
        low = 1
        for y in nodes:
            low = low * (x - y) % Q if y != x else low
        low = pow(low, -1, Q)
        for t, a in enumerate(at):
            top = low
            for y in nodes:
                top = top * (a - y) % Q if y != x else top
            out[t, j] = top
    return out


def dither(T, rows, n):
    """The integer matrix of the drawn dither, by signer: E[j] has rows * n lines and n columns."""
    p = irreducible(n)[0]
    low = np.array([p >> i & 1 for i in range(n)])
    X = np.eye(n, k=1, dtype=np.int64)
    X[-1] = low      # a row vector times X, over GF(2)
    powers = [np.eye(n, dtype=np.int64)]
    for _ in range(T.bit_length()):
        powers.append(powers[-1] @ X % 2)
    out = []
    for j in range(T):
        a, m, col = sum(powers[i] for i in range(T.bit_length()) if j >> i & 1) + 0 * X, powers[0], []
        for _ in range(rows):
            col.append(m.T)
            m = m @ a % 2
        out.append(np.concatenate(col))
    return np.array(out)
