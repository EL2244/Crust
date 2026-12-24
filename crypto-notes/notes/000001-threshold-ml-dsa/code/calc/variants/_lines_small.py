"""Small parts that the two toys on lines share: a signature in the shape of ML-DSA on a ring of degree 4, a block of lines, and the scalar test.

The moduli q and P are the real ones. The sizes are far too small for security: a play uses only the move that it names, and none inverts A or searches for a short vector.
"""
from functools import lru_cache

from _inputs_kit import *

Q, NR, DIM, G2 = 8380417, 4, 8, 8380416 // 16      # DIM: coordinates of an attempt, four that face s1 and four that face s2


def draw(m, count, *label):
    """Values modulo m from a stream."""
    b = flow(16 * count, "draw", m, label)
    return [int.from_bytes(b[16 * i:16 * i + 16], "little") % m for i in range(count)]


def add(a, b, m): return [(x + y) % m for x, y in zip(a, b, strict=True)]
def sub(a, b, m): return [(x - y) % m for x, y in zip(a, b, strict=True)]
def times(t, a, m): return [t * x % m for x in a]
def total(vs, m): return [sum(c) % m for c in zip(*vs, strict=True)]
def dot(a, b, m): return sum(x * y for x, y in zip(a, b, strict=True)) % m
def centred(x, m): return (x + m // 2) % m - m // 2
def mul(a, b, m=None): return [(lambda s: s % m if m else s)(sum(a[i] * b[(k - i) % NR] * (1 if i <= k else -1) for i in range(NR))) for k in range(NR)]
def star(a): return [a[0]] + [-x for x in a[:0:-1]]


@lru_cache(None)
def weights(xs, at, m):
    """Lagrange weights of the points xs at the point at."""
    out = []
    for x in xs:
        n = d = 1
        for y in xs:
            if y != x:
                n, d = n * (at - y) % m, d * (x - y) % m
        out.append(n * pow(d, -1, m) % m)
    return out


def read(points, m, at=0):
    """The value at a point of the vectors that a dict gives by index."""
    xs = tuple(sorted(points))
    return total([times(w, points[x], m) for w, x in zip(weights(xs, at, m), xs)], m)


def fits(points, f, m):
    xs = sorted(points)
    return all(read({x: points[x] for x in xs[:f + 1]}, m, y) == [v % m for v in points[y]] for y in xs[f + 1:])


def solve(rows, rhs, m):
    """One solution of a square system modulo a prime, or None."""
    a = [list(r) + [b] for r, b in zip(rows, rhs)]
    for i in range(len(a)):
        p = next((k for k in range(i, len(a)) if a[k][i] % m), None)
        if p is None:
            return None
        a[i], a[p] = a[p], a[i]
        a[i] = times(pow(a[i][i], -1, m), a[i], m)
        a = [r if k == i else sub(r, times(r[i], a[i], m), m) for k, r in enumerate(a)]
    return [r[-1] for r in a]


def divide(z, c, m=Q):
    """z / c in the ring."""
    cols = [mul(c, [int(i == k) for i in range(NR)], m) for k in range(NR)]
    return solve(list(zip(*cols)), z, m)


class Field:
    """The prime of the computation, with roots, an extension of degree 2, cells and the lift to q."""

    def __init__(F, P, nr):
        F.P, F.nr, F.bits = P, nr, P.bit_length()
        F.W, F.k = 1 << F.bits - 2, 1 << F.bits - 29      # the width of a cell, and the factor of the scalar v
        F.root = lru_cache(None)(F._root)

    def _root(F, a):
        """The root below P/2 of a nonzero square, or None."""
        P = F.P
        if a % P == 0 or pow(a, P // 2, P) != 1:
            return None
        s, t = 0, P - 1
        while t % 2 == 0:
            s, t = s + 1, t // 2
        c, r, u = pow(F.nr, t, P), pow(a, (t + 1) // 2, P), pow(a, t, P)
        while u != 1:
            i, w = 0, u
            while w != 1:
                i, w = i + 1, w * w % P
            b = pow(c, 1 << s - i - 1, P)
            s, c, r, u = i, b * b % P, r * b % P, u * b * b % P
        return min(r, P - r)

    def ext(F, a, b): return [(a[0] * b[0] + F.nr * a[1] * b[1]) % F.P, (a[0] * b[1] + a[1] * b[0]) % F.P]
    def window(F, lo, hi): return F.W * lo // 100, F.W * hi // 100
    def admitted(F, v, win): return [j for j in range(3) if win[0] <= (v - (j + 1) * F.W + 1) % F.P <= (v - j * F.W) % F.P < win[1]]
    def lift(F, x, e, g): return [(2 * (Q * ((F.P - 1) // (2 * g * Q) * a % F.P) + b) + F.P) // (2 * F.P) % Q for a, b in zip(x, e, strict=True)]
    def dither(F, *seed): return [(a - 8) * F.P + b for a, b in zip(draw(17, DIM, "e", seed), draw(F.P, DIM, "e", seed))]
    def noise(F): return [F.W >> i + 1 for i in range(6)]      # E is W plus six bits

    def scalar(F, c, u, gram, er):
        """v from u, the two values of the autocorrelation and E + r. It is linear in them."""
        cc = mul(c, star(c))
        return (er - F.k * (dot(c, u, F.P) + cc[0] * gram[0] + 2 * cc[1] * gram[1])) % F.P


def correlate(x, s, g, m): return times(g, add(mul(x[:NR], star(s[:NR]), m), mul(x[NR:], star(s[NR:]), m), m), m)
def gram(s): return add(mul(s[:NR], star(s[:NR])), mul(s[NR:], star(s[NR:])), 1 << 60)[:1] + [mul(s[:NR], star(s[:NR]))[1] + mul(s[NR:], star(s[NR:]))[1]]
def image(a, y): return add(mul(a, y[:NR], Q), y[NR:], Q)
def high(w): return tuple((x + G2 // 2) // G2 % 16 for x in w)
def challenge(mu, w1): return [x - 30 for x in draw(61, NR, "c", mu, w1)]
def digest(pk, m): return H("mu", pk, m)


def keypair(rng):
    s, a = [int(x) for x in rng.integers(-2, 3, DIM)], [int(x) for x in rng.integers(Q, size=NR)]
    return s, (tuple(a), tuple(image(a, s)))


def verify(pk, m, c, z): return max(abs(centred(x, Q)) for x in z) < 1 << 17 and list(c) == challenge(digest(pk, m), high(sub(mul(pk[0], z, Q), mul(c, pk[1], Q), Q)))


@lru_cache(None)
def paley(n):
    sq = {x * x % (n - 1) for x in range(1, n - 1)}
    return [[1 if r == s or r == 0 else -1 if s == 0 else 1 if (s - r) % (n - 1) in sq else -1 for s in range(n)] for r in range(n)]


def mix(v, m): return [sum(a * b for a, b in zip(row, v, strict=True)) % m for row in paley(len(v))]


def public(*coin): return [1 - 2 * (b & 1) for b in flow(150, "signs", coin)]


class Shape:
    """Where the signs of a block lie. On lines: 75 points on three levels over the field of 5, and 48 lines in two directions. On fresh signs each entry has five signs of its own."""

    def __init__(S, lines, K):
        S.lines, S.K, S.n = lines, K, 48 if lines else 24
        S.first = 75 if lines else 3 * S.n
        S.signs = S.first + 2 * S.n + DIM * K
        S.out = S.first + 2 * S.n

    def factors(S, sg, pub, m):
        """The two sums of each line, on values or on shares."""
        short, long = [], []
        for l in range(S.n):
            a, i, j = l // 25, l // 5 % 5, l % 5
            pt = [sg[(5 * k + (i + a * k) % 5) * 5 + (j + a * k) % 5] * pub[3 * l + k] if S.lines else sg[3 * l + k] for k in range(3)]
            short.append((3 * sg[S.first + l] + pt[0]) % m)
            long.append((1000 * sg[S.first + S.n + l] + 600 * pt[1] + 300 * pt[2]) % m)
        return short, long
