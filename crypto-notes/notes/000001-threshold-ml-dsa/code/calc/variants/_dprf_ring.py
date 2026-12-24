"""The small ring that the toys on the noisy lattice PRF share: Z[X]/(X^n + 1) modulo Q, with points at the m-th roots of unity."""
import math

from _inputs_kit import *


def prime(x):
    if x < 2 or any(x % p == 0 for p in (2, 3, 5, 7, 11, 13) if x != p):
        return False
    d, s = x - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    return all(pow(a, d, x) == 1 or any(pow(a, d << r, x) == x - 1 for r in range(s)) for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37) if a % x)


def root(order, p): return next(w for w in (pow(x, (p - 1) // order, p) for x in range(2, 999)) if pow(w, order // 2, p) == p - 1)


def ints(raw, count, mod, size=16): return [int.from_bytes(raw[size * j:size * j + size], "little") % mod for j in range(count)]


def gauss(raw, count, width):
    """Rounded normal values of deviation width, cut at six deviations, from 8 bytes each."""
    out = []
    for j in range(count):
        u, v = (int.from_bytes(raw[8 * j + o:8 * j + o + 4], "little") for o in (0, 4))
        z = math.sqrt(-2 * math.log((u + 1) / 2 ** 32)) * math.cos(2 * math.pi * v / 2 ** 32)
        out.append(round(max(-6, min(6, z)) * width))
    return out


class Ring:
    def __init__(R, n, m, Q):
        R.n, R.m, R.Q = n, m, Q
        w = root(2 * n, Q)
        R.roots = [[pow(w, (2 * s + 1) * j, Q) for j in range(n)] for s in range(n)]

    def mul(R, a, b):
        """The product over the integers."""
        out = [0] * (2 * R.n)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] += x * y
        return [out[j] - out[j + R.n] for j in range(R.n)]

    def mod(R, a): return [x % R.Q for x in a]
    def centre(R, a): return [(x + R.Q // 2) % R.Q - R.Q // 2 for x in a]
    def add(R, *v): return [sum(c) for c in zip(*v)]
    def sub(R, a, b): return [x - y for x, y in zip(a, b)]
    def times(R, t, a): return [t * x for x in a]
    def const(R, t): return [t] + [0] * (R.n - 1)
    def dot(R, a, k): return R.mod(R.add(*(R.mul(x, y) for x, y in zip(a, k, strict=True))))

    def point(R, e):
        """The root of unity with exponent e."""
        j = e % R.m * (2 * R.n // R.m)
        return [(1 if j < R.n else -1) * (t == j % R.n) for t in range(R.n)]

    def at(R, poly, e):
        acc = R.const(0)
        for c in reversed(poly):
            acc = R.mod(R.add(R.mul(acc, R.point(e)), c))
        return acc

    def weight(R, e, S):
        """m times the Lagrange weight at 0 of exponent e in the set S. It lies in the ring."""
        g = R.const(1)
        for u in range(R.m):
            if u not in S:
                g = R.mul(g, R.sub(R.const(1), R.point(e - u)))
        return g

    def combine(R, y): return R.add(*(R.mul(R.weight(e, y), v) for e, v in y.items()))      # m times the value at 0, from values by exponent

    def fit(R, y):
        """The coefficients of m times the polynomial through the values y."""
        out = [R.const(0)] * len(y)
        for e, v in y.items():
            c = [R.mul(R.weight(e, y), v)]      # m L_e(X) = m L_e(0) times the product of (1 - X / a_u)
            for u in y:
                if u != e:
                    c = [R.sub(a, R.mul(b, R.point(-u))) for a, b in zip(c + [R.const(0)], [R.const(0)] + c)]
            out = [R.mod(R.add(a, b)) for a, b in zip(out, c)]
        return out

    def slots(R, a): return [sum(x * w for x, w in zip(a, r)) % R.Q for r in R.roots]
    def back(R, s): return [sum(s[t] * pow(R.roots[t][j], -1, R.Q) for t in range(R.n)) * pow(R.n, -1, R.Q) % R.Q for j in range(R.n)]
    def inverse(R, a): return R.back([pow(x, -1, R.Q) for x in R.slots(a)])
    def over(R, a, t): return R.mod(R.times(pow(t, -1, R.Q), a))
    def hash(R, d, *x): return [ints(flow(16 * R.n, "H", j, x), R.n, R.Q) for j in range(d)]
    def draw(R, rng, d): return [ints(rng.bytes(16 * R.n), R.n, R.Q) for _ in range(d)]

    def solve(R, rows, values):
        """The vector k with <row, k> = value for each of d rows, slot by slot, by elimination."""
        d, A, y = len(rows), [[R.slots(a) for a in row] for row in rows], [R.slots(v) for v in values]
        k = [linear([[A[i][j][s] for j in range(d)] for i in range(d)], [y[i][s] for i in range(d)], R.Q) for s in range(R.n)]
        return None if None in k else [R.back([k[s][j] for s in range(R.n)]) for j in range(d)]

    def mean(R, ys, shift=0):
        """The rounded mean of values that lie near one another modulo Q, less a known shift."""
        off = [R.centre(R.sub(y, ys[0])) for y in ys]
        return R.mod([c + round(sum(o[j] for o in off) / len(ys) - shift) for j, c in enumerate(ys[0])])

    def secret(R, shares):
        """The value at 0 of a shared vector, from shares by exponent."""
        return [R.over(R.combine({e: k[j] for e, k in shares.items()}), R.m) for j in range(len(next(iter(shares.values()))))]


def linear(A, y, p):
    n, A = len(A), [r + [v] for r, v in zip(A, y)]
    for c in range(n):
        at = next((r for r in range(c, n) if A[r][c] % p), None)
        if at is None:
            return None
        A[c], A[at] = A[at], A[c]
        A[c] = [v * pow(A[c][c], -1, p) % p for v in A[c]]
        for r in range(n):
            if r != c:
                A[r] = [(u - A[r][c] * v) % p for u, v in zip(A[r], A[c])]
    return [r[n] for r in A]
