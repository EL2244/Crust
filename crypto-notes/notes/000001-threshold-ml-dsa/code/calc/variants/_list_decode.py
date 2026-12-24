"""List decoding of Reed-Solomon words over F_q (Guruswami and Sudan), for the response in proofs/tables-large-robust.md."""
from math import comb

import numpy as np
from numba import njit

Q = 8380417


def multiplicity(n, d, t):
    """The least multiplicity m with more monomials of weighted degree under t m than conditions, or None up to 40."""
    for m in range(1, 41):
        if sum(t * m - d * j for j in range((t * m - 1) // d + 1)) > n * m * (m + 1) // 2:
            return m
    return None


@njit(cache=False)
def kernel(A):
    """One nonzero vector in the kernel of A modulo q, which has more columns than rows."""
    n, c = A.shape
    piv, r = np.full(c, -1), 0
    for col in range(c):
        p = r
        while p < n and A[p, col] == 0:
            p += 1
        if p == n:
            x = np.zeros(c, np.int64)
            x[col] = 1
            for k in range(col - 1, -1, -1):
                if piv[k] >= 0:
                    v = 0
                    for t in range(k + 1, col + 1):
                        v = (v + A[piv[k], t] * x[t]) % Q
                    x[k] = (Q - v) % Q
            return x
        for t in range(col, c):
            A[r, t], A[p, t] = A[p, t], A[r, t]
        e, b, iv = Q - 2, A[r, col], 1
        while e:
            if e & 1:
                iv = iv * b % Q
            b, e = b * b % Q, e >> 1
        for t in range(col, c):
            A[r, t] = A[r, t] * iv % Q
        for i in range(r + 1, n):
            g = A[i, col]
            if g:
                for t in range(col, c):
                    A[i, t] = (A[i, t] + (Q - g) * A[r, t]) % Q
        piv[col] = r
        r += 1
    return np.zeros(c, np.int64)


def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmod(a, m):
    a, iv = list(a), pow(m[-1], -1, Q)
    while len(trim(a)) >= len(m):
        g, at = a[-1] * iv % Q, len(a) - len(m)
        for i, v in enumerate(m):
            a[at + i] = (a[at + i] - g * v) % Q
    return a


def pmul(a, b, m):
    o = [0] * (len(a) + len(b))
    for i, u in enumerate(a):
        for j, v in enumerate(b):
            o[i + j] = (o[i + j] + u * v) % Q
    return pmod(o, m)


def ppow(a, e, m):
    o = [1]
    for bit in bin(e)[2:]:
        o = pmul(o, o, m)
        o = pmul(o, a, m) if bit == "1" else o
    return o


def pgcd(a, b):
    while trim(b):
        a, b = b, pmod(a, b)
    return a


def pdiv(a, m):
    a, iv, o = list(a), pow(m[-1], -1, Q), [0] * (len(a) - len(m) + 1)
    while len(trim(a)) >= len(m):
        g, at = a[-1] * iv % Q, len(a) - len(m)
        o[at] = g
        for i, v in enumerate(m):
            a[at + i] = (a[at + i] - g * v) % Q
    return o


def roots(p):
    p = trim([int(x) for x in p])
    if len(p) < 2:
        return []
    x = ppow([0, 1], Q, p) + [0, 0]
    x[1] = (x[1] - 1) % Q
    todo, out, a = [pgcd(p, trim(x)) if trim(x) else p], [], 0
    while todo:
        g = todo.pop()
        if len(g) == 2:
            out.append(-g[0] * pow(g[1], -1, Q) % Q)
        elif len(g) > 2:
            a += 1
            h = ppow([a, 1], (Q - 1) // 2, g) + [0]
            h[0] = (h[0] - 1) % Q
            h = pgcd(list(g), trim(h)) if trim(h) else g
            todo += [h, pdiv(g, h)] if 1 < len(h) < len(g) else [g]
    return out


def decode(xs, ys, d, t):
    """All polynomials of degree at most d that meet at least t of the points, as sets of indices."""
    n, m = len(xs), multiplicity(len(xs), d, t)
    top = t * m - 1
    mono = [(i, j) for j in range(top // d + 1) for i in range(top - d * j + 1)]
    I, J = np.array(mono).T
    rows = []
    for x, y in zip(xs, ys):
        px, py = (np.array([pow(int(v), e, Q) for e in range(top + 1)]) for v in (x, y))
        for a in range(m):
            cx = np.array([comb(i, a) % Q for i in range(top + 1)]) * np.r_[np.zeros(a, np.int64), px[:top + 1 - a]] % Q
            for b in range(m - a):
                cy = np.array([comb(j, b) % Q for j in range(J.max() + 1)]) * np.r_[np.zeros(b, np.int64), py[:J.max() + 1 - b]][:J.max() + 1] % Q
                rows.append(cx[I] * cy[J] % Q)
    v = kernel(np.array(rows)[:, :len(rows) + 1].copy())
    P = np.zeros((top + 1, J.max() + 1), np.int64)
    P[I[:len(v)], J[:len(v)]] = v
    found, todo = [], [(P, [])]
    while todo:      # Roth and Ruckenstein: one coefficient at a time
        P, c = todo.pop()
        if len(c) == d + 1:
            found.append(c)
            continue
        P = P[np.flatnonzero(P.any(1))[0]:]
        for r in roots(P[0]):
            S = np.zeros((len(P) + P.shape[1], P.shape[1]), np.int64)
            for j in range(P.shape[1]):
                for b in range(j + 1):
                    S[b:b + len(P), b] = (S[b:b + len(P), b] + P[:, j] * (comb(j, b) * pow(r, j - b, Q) % Q)) % Q
            todo.append((S[:np.flatnonzero(S.any(1))[-1] + 1], c + [r]))
    out = []
    for c in found:
        at = [i for i, (x, y) in enumerate(zip(xs, ys)) if sum(v * pow(int(x), e, Q) for e, v in enumerate(c)) % Q == y]
        out += [at] * (len(at) >= t and at not in out)
    return out
