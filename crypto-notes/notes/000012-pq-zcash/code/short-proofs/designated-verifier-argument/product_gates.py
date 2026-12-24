# A product in GF(2^192) with 1,269 AND gates: evaluate two polynomials of degree 23 over GF(256) at 47 points,
# multiply each pair of values with 27 gates by Karatsuba's method, and interpolate. All other steps are linear over
# GF(2).
import random

ands = 0


def karatsuba(a, b, n):
    global ands
    if n == 1:
        ands += 1
        return a & b
    h = n // 2
    a0, a1, b0, b1 = a & (1 << h) - 1, a >> h, b & (1 << h) - 1, b >> h
    lo, hi, mid = karatsuba(a0, b0, h), karatsuba(a1, b1, h), karatsuba(a0 ^ a1, b0 ^ b1, h)
    return lo ^ (lo ^ hi ^ mid) << h ^ hi << 2 * h


def reduce_byte(p):
    for i in range(14, 7, -1):
        if p >> i & 1:
            p ^= 0x11B << (i - 8)
    return p


def times(a, b):  # in GF(256), used only where one factor is a constant, or outside the circuit
    p = 0
    for i in range(8):
        if b >> i & 1:
            p ^= a << i
    return reduce_byte(p)


INV = {a: next(b for b in range(1, 256) if times(a, b) == 1) for a in range(1, 256)}


def evaluate(f, x):
    v = 0
    for c in reversed(f):
        v = times(v, x) ^ c
    return v


def schoolbook(f, g):
    h = [0] * (len(f) + len(g) - 1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            h[i + j] ^= times(a, b)
    return h


def interpolate(values):  # Newton's form, at the points 0, 1, 2, ...
    d = list(values)
    for k in range(1, len(d)):
        for i in range(len(d) - 1, k - 1, -1):
            d[i] = times(d[i] ^ d[i - 1], INV[i ^ (i - k)])
    h = [d[-1]]
    for i in range(len(d) - 2, -1, -1):
        h = schoolbook(h, [i, 1])
        h[0] ^= d[i]
    return h


random.seed(1)
for _ in range(20):
    f, g = ([random.randrange(256) for _ in range(24)] for _ in range(2))
    ands = 0
    h = interpolate([reduce_byte(karatsuba(evaluate(f, x), evaluate(g, x), 8)) for x in range(47)])
    assert h == schoolbook(f, g)
print("AND gates in one product:", ands)
