#!/usr/bin/env python3
"""Layouts across lanes, run on integers: limb windows for P-521 (product, square, carries), the NEON products, and Karatsuba without its two devices."""
import random
from fractions import Fraction
random.seed(2)
p521, p384 = 2**521 - 1, 2**384 - 2**128 - 2**96 + 2**32 - 1

# Eleven limbs; limb f has weight t^f, t = 2^379.
e = [-(-521 * i // 11) for i in range(12)]
bit, width = {7 * i % 11: e[i] for i in range(11)}, {7 * i % 11: e[i + 1] - e[i] for i in range(11)}
value = lambda a: sum(int(a[f]) * pow(2, 379 * f, p521) for f in range(11)) % p521
draw = lambda: [random.getrandbits(width[f]) for f in range(11)]
align = lambda lo, hi, k: (lo + hi)[k:k + 4]                      # valignq


def windows(a):
    """W[x] = limbs x, x - 1, x - 2, x - 3, doubled below 0: two registers as they are, nine alignments, one addition."""
    A0, A1, A2 = a[10:6:-1], a[6:2:-1], [a[2], a[1], a[0], None]
    W = {10: A0, 6: A1}
    for k in (1, 2, 3):
        W[10 - k], W[6 - k] = align(A0, A1, k), align(A1, A2, k)
    D = [2 * x for x in A0]
    for k in (1, 2, 3):
        W[3 - k] = align(W[3], D, k)
    return W


for _ in range(100):
    a, b = draw(), draw()
    W, c, doubled = windows(a), [0] * 11, 0
    for v in range(3):
        for f in range(11):
            x = 10 - 4 * v - f
            doubled += x < 0
            for l in range(4 - (v == 2)):
                c[10 - 4 * v - l] += W[x % 11][l] * b[f] * (2 if x < 0 else 1)
    assert value(c) == value(a) * value(b) % p521 and doubled == 12
    c, products = [0] * 11, 0
    for h in (5, 9, 1):                                           # lanes h, h - 1, h - 2, h - 3
        s = [0] * 4
        for d in range(6):
            shift = (d > 0) + 2 * h // 11 - (h + d) // 11 - (h - d) // 11
            assert shift >= 0
            s = [y + (u * v << shift) for y, u, v in zip(s, W[(h + d) % 11], W[(h - d) % 11])]
            products += 1
        for l in range(4):
            c[2 * (h - l) % 11] = Fraction(s[l], 2 if h - l < 0 else 1)
    assert value(c) == value(a)**2 % p521 and products == 18
    col = [random.getrandbits(60) for _ in range(11)]
    low, up = ([g(col[f], width[f]) for f in range(11)] for g in (lambda x, w: x % 2**w, lambda x, w: x >> w))
    U = windows(up)
    into = U[3] + U[10] + U[6][:3]                                # one alignment; the other two registers move on as they are
    assert value([low[f] + into[10 - f] for f in range(11)]) == value(col)
print("eleven limbs: product from 11 windows and 33 pairs, 12 doubled; square from 18 products of windows,")
print("  columns (10 8 6 4) (7 5 3 1) (2 0 9 7), the last two lanes doubled; carries with one alignment")

# NEON, P-384: one level of Karatsuba on 14 limbs, seven steps from each end.
x = 2**28
for _ in range(100):
    a, b = ([random.randint(-2**8, x + 2**8) for _ in range(13)] + [random.randint(-2**25, 2**25)] for _ in range(2))
    n, c = 0, [0] * 29
    for u, v, at in ((a[:7], b[:7], ((0, 1), (7, 1))), (a[7:], b[7:], ((7, 1), (14, 1))),
                     ([s - t for s, t in zip(a, a[7:])], [s - t for s, t in zip(b, b[7:])], ((7, -1),))):
        for i in range(7):
            for j in range(7):
                n += 1
                for o, s in at:
                    c[i + j + o] += s * u[i] * v[j]
    for k in (19, 20):
        c[k + 1] += c[k] >> 28; c[k] %= x
    for j in range(7):
        for k, terms in ((j, ((1, 2**4), (3, -2**12), (4, -2**16), (13, 2**20))), (21 + j, ((-14, 2**8), (-13, -2**12), (-11, 2**20), (-10, 2**24)))):
            m = c[k] % x if k < 27 else c[k]
            c[k + 1] += c[k] - m >> 28; c[k] = 0
            for o, t in terms:
                assert 7 <= k + o < 18 if k > 20 else k < k + o < 20
                c[k + o] += m * t
    val = lambda y: sum(t * x**i for i, t in enumerate(y))
    assert n == 147 and not any(c[:7] + c[21:]) and (val(c) - val(a) * val(b)) % p384 == 0 and max(map(abs, c)) < 2**63
print("NEON, P-384: 147 products; after seven steps from each end columns 7 to 20 hold a b / 2^196")


# NEON, P-521: nine pairs over theta = 2^261, three-way Toeplitz split.
class Pair:
    count = 0
    def __init__(s, a, b): s.a, s.b = a, b
    def __add__(s, o): return Pair(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return Pair(s.a - o.a, s.b - o.b)
    def theta(s): return Pair(2 * s.b, s.a)
    def __mul__(s, o):
        Pair.count += 2                                           # s times lane 0 of o, theta s times lane 1
        t = s.theta()
        return Pair(s.a * o.a + t.a * o.b, s.b * o.a + t.b * o.b)


for _ in range(50):
    a, b = ([Pair(random.randint(-2**28, 2**28), random.randint(-2**28, 2**28)) for _ in range(9)] for _ in range(2))
    T = lambda d: a[d] if d >= 0 else a[d + 9].theta()
    S = lambda d: T(d - 3) + T(d) + T(d + 3)
    block = lambda M, y: [M(r) * y[0] + M(r - 1) * y[1] + M(r - 2) * y[2] for r in range(3)]
    sub = lambda y, z: [s - t for s, t in zip(y, z)]
    Pair.count, (x0, x1, x2) = 0, (b[:3], b[3:6], b[6:])
    A, B, C = block(lambda d: T(d - 3), sub(x1, x2)), block(T, sub(x0, x2)), block(lambda d: T(d + 3), sub(x0, x1))
    c = [y + s + t for y, s, t in zip(block(lambda d: S(d - 3), x2), A, B)] + [y - s + t for y, s, t in zip(block(S, x1), A, C)] \
        + [y - s - t for y, s, t in zip(block(lambda d: S(d + 3), x0), B, C)]
    val = lambda y: sum((t.a + (t.b << 261)) << 29 * i for i, t in enumerate(y)) % p521
    assert val(c) == val(a) * val(b) % p521 and Pair.count == 108
print("NEON, P-521: 108 multiply-adds on pairs")


# One level of Karatsuba on eleven limbs in IFMA, operations counted; merges are a shift and an addition in every form.
def counted(level, start=True, biased=True):
    b, v, n, memo = draw(), draw(), [0], {}
    def op(y, key=None):
        if key in memo: return memo[key]
        n[0] += 1
        if key: memo[key] = y
        return y
    if level:                                                     # a multiple of p that makes v_f - v_(f+6) non-negative
        G = [2 * (f < 5) for f in range(11)]
        bias = [(G[f] << width[f]) - G[(f + 4) % 11] for f in range(11)]
        assert value(bias) == 0
        v = [max(y, 2) + z if biased or not z else op(max(y, 2) + z) for y, z in zip(v, bias)]
    t = lambda d: b[d] if d >= 0 else op(2 * b[d + 11], ("t", d))
    u = lambda d: op(t(d) + t(d - 6) if d >= 0 else 2 * u(d + 11), ("u", d))
    def madd(acc, y, z):
        assert 0 <= y < 2**52 and 0 <= z < 2**52
        acc[0], acc[1] = op(acc[0] + y * z % 2**52), op(acc[1] + (y * z >> 52))
    c = [[0, 0] for _ in range(11)]
    if level:
        s = [[0, 0] for _ in range(6)]
        for j in range(6):
            d = op(v[j] - v[j + 6]) if j < 5 else v[5]
            for k in range(6): madd(s[k], t(k - j), d)
        if start: c = s + [[op(-y), op(-z)] for y, z in s[:5]]
        for k in range(11):
            for j in range(6, 11) if k < 6 else range(6): madd(c[k], u(k - j + 6 if k < 6 else k - j), v[j])
        if not start: c = [[op(y + (z if k < 6 else -z)) for y, z in zip(c[k], s[k % 6])] for k in range(11)]
    else:
        for k in range(11):
            for j in range(11): madd(c[k], t(k - j), v[j])
    col = {(f + 7) % 11: op(c[(f + 7) % 11][0] + op(c[f][1] << 52 - width[f])) for f in range(11)}
    r = {(f + 7) % 11: op(op(col[(f + 7) % 11] % 2**width[(f + 7) % 11]) + op(col[f] >> width[f])) for f in range(11)}
    assert value(r) == value(b) * value(v) % p521
    return n[0]


print("P-521, IFMA, operations: schoolbook %d; one level %d, without initial values %d, without biased limbs %d, without both %d"
      % (counted(0), counted(1), counted(1, start=False), counted(1, biased=False), counted(1, False, False)))
