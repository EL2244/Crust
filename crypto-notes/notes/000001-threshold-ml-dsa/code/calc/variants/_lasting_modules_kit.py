"""Arithmetic and matrices for the toy of proofs/glaze-lasting-setup-modules.md: degree 16, Q = 2^61 - 1."""
import functools
import hashlib

import numpy as np

from _inputs_kit import H, flow

Q, PR, DEG = 2 ** 61 - 1, 251, 16
U = np.uint64
inv = lambda a, m=Q: pow(int(a) % m, -1, m)
arr = lambda x: np.array([int(v) % Q for v in x], np.int64)
def mid(x, m=Q): return (np.asarray(x).astype(object) + m // 2) % m - m // 2
def norm2(x): return int(sum(int(v) ** 2 for v in x))


def _fold(parts):
    out = np.zeros(parts[0].shape, U)
    for s, x in zip((0, 21, 42, 2, 23), parts):
        x = x.astype(U)
        out = (out + ((x & U((1 << (61 - s)) - 1)) << U(s)) % U(Q) + (x >> U(61 - s))) % U(Q)
    return out.astype(np.int64)


def _both(op, a, b):
    a, b = np.asarray(a, np.int64) % Q, np.asarray(b, np.int64) % Q
    x, y = ([(v >> s) & (2 ** 21 - 1) for s in (0, 21, 42)] for v in (a, b))
    return _fold([sum(op(x[i], y[d - i]) for i in range(3) if 0 <= d - i < 3) for d in range(5)])


def mm(a, b): return _both(np.matmul, a, b)
def mul(a, b): return _both(np.multiply, a, b)
def dot(a, b): return int(mm(np.asarray(a)[None, :], np.asarray(b)[:, None])[0, 0])
def add(*xs): return functools.reduce(lambda a, b: (np.asarray(a, np.int64) % Q + np.asarray(b, np.int64) % Q) % Q, xs)
def res(count, m, *label): return (np.frombuffer(flow(8 * count, *label), U) % U(m)).astype(np.int64)


_i, _j = np.indices((DEG, DEG))
def neg(a):
    """The matrix of the product by a."""
    a = np.asarray(a, np.int64) % Q
    x = a[(_i - _j) % DEG]
    return np.where(_i >= _j, x, (Q - x) % Q)
def row(v): return np.hstack([neg(v[i:i + DEG]) for i in range(0, len(v), DEG)])
def inner(v, w): return mm(row(v), np.asarray(w)[:, None])[:, 0]
def ringmul(a, b): return inner(a, b)


@functools.lru_cache(None)
def public(label, size):
    """The maps of B and of its transpose on lists of coefficients."""
    b = res(size * size * DEG, Q, "B", label).reshape(size, size, DEG) if label != "weak" else np.zeros((size, size, DEG), np.int64)
    if label == "weak":
        b[0, 0, 0] = b[0, 1, 0] = 2 ** 40
    block = lambda g: np.vstack([np.hstack([neg(g(i, j)) for j in range(size)]) for i in range(size)])
    return block(lambda i, j: b[i, j]), block(lambda i, j: b[j, i])


def solve(a, b, m=Q):
    """One solution of a x = b modulo a prime, or None."""
    rows = [[int(v) % m for v in r] + [int(y) % m] for r, y in zip(a, b)]
    n, piv = len(rows[0]) - 1, []
    for c in range(n):
        p = next((i for i in range(len(piv), len(rows)) if rows[i][c]), None)
        if p is None:
            continue
        k = len(piv)
        rows[k], rows[p] = rows[p], rows[k]
        t = inv(rows[k][c], m)
        rows[k] = [v * t % m for v in rows[k]]
        for i in range(len(rows)):
            if i != k and rows[i][c]:
                t = rows[i][c]
                rows[i] = [(v - t * w) % m for v, w in zip(rows[i], rows[k])]
        piv.append(c)
    if any(r[-1] for r in rows[len(piv):]):
        return None
    x = [0] * n
    for r, c in zip(rows, piv):
        x[c] = r[-1]
    return x


# Polynomials as lists of integers, for rows on columns and for answers.
def at(c, x):
    out = 0
    for a in reversed(c):
        out = (out * x + int(a)) % Q
    return out
def times(a, b): return [sum(int(a[i]) * int(b[n - i]) for i in range(len(a)) if 0 <= n - i < len(b)) % Q for n in range(len(a) + len(b) - 1)]
def plus(*ps): return [sum(int(p[i]) for p in ps if i < len(p)) % Q for i in range(max(map(len, ps)))]
def scale(t, p): return [int(t) * int(a) % Q for a in p]
def vanish(xs): return functools.reduce(lambda z, x: times(z, [-x, 1]), xs, [1])


@functools.lru_cache(None)
def basis(xs):
    """Row i holds the coefficients of the polynomial that is 1 at xs[i] and 0 at the other points."""
    z, out = vanish(xs), []
    for x in xs:
        q, carry = [], 0
        for c in reversed(z[1:]):
            carry = (carry * x + c) % Q
            q.append(carry)
        out.append(scale(inv(at(q[::-1], x)), q[::-1]))
    return np.array(out, np.int64)


def through(xs, ys): return [int(v) for v in mm(arr(ys)[None, :], basis(tuple(xs)))[0]]


def weight(j, s, x=0): return functools.reduce(lambda o, l: o * (l + 1 - x) * inv(l - j) % Q, [l for l in s if l != j], 1)


@functools.lru_cache(None)
def code(k):
    """For a matrix of length k: values at the points to values at the places, to coefficients, and values at 2k - 1 places to coefficients."""
    points, places = list(range(1, k + 1)), list(range(k + 1, 9 * k + 1))
    coef, wide = basis(tuple(points)), basis(tuple(places[:2 * k - 1]))
    power = np.array([[pow(x, e, Q) for x in places] for e in range(2 * k - 1)], np.int64)
    return places, mm(coef, power[:k]), coef, wide, power


def total(q, k): return sum(at(q, x) for x in range(1, k + 1)) % Q
def lines(values, k, t, spare):
    w = k - t
    v = np.concatenate([np.asarray(values, np.int64) % Q, np.zeros(-len(values) % w, np.int64)]).reshape(-1, w)
    return np.hstack([v, spare(len(v))])
def pick(seed, k, t):
    out, n = [], 0
    while len(out) < t:
        out += [x for x in dict.fromkeys(hashlib.shake_256(seed + bytes([n])).digest(2 * t)) if x % (8 * k) not in out and not out.count(x % (8 * k))][:t - len(out)]
        out, n = list(dict.fromkeys(x % (8 * k) for x in out)), n + 1
    return out


class Matrix:
    """Lines, two masks, salted leaves and a tree. names goes into each hash."""

    def __init__(m, values, k, t, names, fresh, spare=True, m0=True, m1=True, salts=True, bend=lambda x: x):
        places, ext, coef, wide, power = code(k)
        rnd = lambda *shape: res(int(np.prod(shape)), Q, fresh()).reshape(shape)
        m.k, m.t, m.names = k, t, names
        m.lines = lines(values, k, t, (lambda n: rnd(n, t)) if spare else (lambda n: np.zeros((n, t), np.int64)))
        m.m0 = rnd(k) if m0 else np.zeros(k, np.int64)
        one = [int(x) for x in (rnd(2 * k - 1) if m1 else np.zeros(2 * k - 1, np.int64))]
        one[0] = (one[0] - total(one, k) * inv(k)) % Q
        m.table = bend(np.vstack([mm(m.lines, ext), mm(m.m0[None, :], power[:k]), mm(np.array([one]), power)]))
        seed = fresh() if salts else b""
        m.salt = [hashlib.sha256(seed + bytes([c])).digest() if salts else b"" for c in range(8 * k)]
        m.levels = [[leaf(names, c, m.salt[c], m.table[:, c]) for c in range(8 * k)]]
        while len(m.levels[-1]) > 1:
            x = m.levels[-1]
            m.levels.append([node(names, len(m.levels), i, x[2 * i], x[2 * i + 1]) for i in range(len(x) // 2)])
        m.root = m.levels[-1][0]

    def answer(m, gamma, weights):
        places, ext, coef, wide, power = code(m.k)
        q0 = add(m.m0, mm(mm(gamma[None, :], m.lines), coef)[0])
        n = 2 * m.k - 1
        w = mm(lines(weights, m.k, m.t, lambda c: np.zeros((c, m.t), np.int64)), ext[:, :n])
        on = add(m.table[-1, :n], *mul(w, m.table[:-2, :n]))
        return q0, mm(on[None, :], wide)[0]

    def open(m, where): return [(m.salt[c], m.table[:, c], [x[(c >> d) ^ 1] for d, x in enumerate(m.levels[:-1])]) for c in where]


def leaf(names, c, salt, values): return hashlib.sha256(names + b"leaf" + bytes([c]) + salt + np.ascontiguousarray(values).tobytes()).digest()
def node(names, d, i, a, b): return hashlib.sha256(names + b"node" + bytes([d, i]) + a + b).digest()


def climb(names, c, salt, values, path):
    x = leaf(names, c, salt, values)
    for d, y in enumerate(path):
        x = node(names, d + 1, c >> (d + 1), *((y, x) if c >> d & 1 else (x, y)))
    return x


def lll(b):
    """The textbook reduction, on exact fractions."""
    from fractions import Fraction
    b, n = [list(map(int, v)) for v in b], len(b)
    ip = lambda x, y: sum(p * q for p, q in zip(x, y))
    def gs():
        star, mu = [], [[0] * n for _ in range(n)]
        for i in range(n):
            v = [Fraction(x) for x in b[i]]
            for j in range(i):
                mu[i][j] = ip(b[i], star[j]) / ip(star[j], star[j])
                v = [p - mu[i][j] * q for p, q in zip(v, star[j])]
            star.append(v)
        return [ip(v, v) for v in star], mu
    size, mu = gs()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            t = round(mu[k][j])
            if t:
                b[k] = [p - t * q for p, q in zip(b[k], b[j])]
                for l in range(j):
                    mu[k][l] -= t * mu[j][l]
                mu[k][j] -= t
        if size[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * size[k - 1]:
            k += 1
            continue
        m, big = mu[k][k - 1], size[k] + mu[k][k - 1] ** 2 * size[k - 1]
        mu[k][k - 1], size[k], size[k - 1] = m * size[k - 1] / big, size[k - 1] * size[k] / big, big
        b[k], b[k - 1] = b[k - 1], b[k]
        for j in range(k - 1):
            mu[k][j], mu[k - 1][j] = mu[k - 1][j], mu[k][j]
        for i in range(k + 1, n):
            t = mu[i][k]
            mu[i][k] = mu[i][k - 1] - m * t
            mu[i][k - 1] = t + mu[k][k - 1] * mu[i][k]
        k = max(k - 1, 1)
    return b
