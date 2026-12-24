#!/usr/bin/env python3
"""P-384 on six words: counts of the links of carry chains (add, adc, sub, sbb), on routines that are run and checked, and small facts."""
import random
from math import log2
Y = 2**64; R = 2**384; d = 2**128 + 2**96 - 2**32 + 1; p = R - d
B = 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
n384 = 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
n521 = 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
words = lambda v, n: [v >> 64 * i & Y - 1 for i in range(n)]
value = lambda w: sum(x << 64 * i for i, x in enumerate(w))
links = 0
def chain(a, b, sign=1, c=0):
    global links; out = []
    for x, y in zip(a, b): t = x + sign * (y + c); out.append(t % Y); c = int(not 0 <= t < Y); links += 1
    return out, c
def exact(a, b, sign=1, c=0):
    r, c = chain(a, b, sign, c); assert c == 0; return r
def row(t, a, y):
    """t + a y: the row is summed, then added; t is empty or as long as a."""
    m = [divmod(x * y, Y) for x in a]
    s = [m[0][1]] + exact([lo for _, lo in m[1:]] + [0], [hi for hi, _ in m])
    return exact(s, t + [0]) if t else s
def counted(f, *x):
    global links; links = 0; r = f(*x); return r, links
rng = random.Random(1); pick = lambda: [rng.choice((rng.getrandbits(64), 0, Y - 1)) for _ in range(6)]

LAYERS = [[(2, 3)], [(1, 3), (2, 4)], [(1, 2), (1, 4), (3, 4)], [(0, 2), (0, 4), (1, 5), (3, 5)], [(0, 1), (0, 3), (0, 5), (2, 5), (4, 5)]]
def by_layers(a):
    w = []
    for layer in LAYERS:
        x = [v for i, j in layer for v in words(a[i] * a[j], 2)]
        w = x[:1] + exact(x[1:], w + [0]) if w else x
    return [0] + w
def by_rows(a):
    w = [0] + row([], a[1:], a[0])
    for i in range(1, 5):
        at = 2 * i + 1; m = a[i + 1:]; s = row([], m, a[i]) if len(m) > 1 else words(a[i] * m[0], 2); w = w[:at] + exact(s, w[at:] + [0])
    return w
assert sorted(q for l in LAYERS for q in l) == [(i, j) for i in range(6) for j in range(i + 1, 6)]
for a in [[Y - 1] * 6] + [pick() for _ in range(20000)]:
    (u, n_layers), (v, n_rows) = counted(by_layers, a), counted(by_rows, a)
    assert value(u) == value(v) == sum(a[i] * a[j] << 64 * (i + j) for i in range(6) for j in range(i + 1, 6))
print(f"links: cross products of a square by layers {n_layers}, by rows {n_rows}")

x = 2**32
print(f"bits: 2^384 - n {(R - n384).bit_length()}, 2^521 - n {(2**521 - n521).bit_length()}, p (x^2 + x + 1) {(p * (x * x + x + 1)).bit_length()}; log2(delta / p) = {log2(d) - log2(p):.9f}")

def pmul(u, v, m):
    w = [0] * 5
    for i, s in enumerate(u):
        for j, t in enumerate(v): w[i + j] += s * t
    for k in (4, 3):
        for i in range(3): w[k - 3 + i] -= w[k] * m[i]
    return [c % p for c in w[:3]]
def ppow(u, e, m):
    r = [1, 0, 0]
    for bit in bin(e)[2:]:
        r = pmul(r, r, m)
        if bit == "1": r = pmul(r, u, m)
    return r
def gcd(u, v):
    trim = lambda w: w[:max([i + 1 for i, c in enumerate(w) if c % p], default=0)]
    u, v = trim(u), trim(v)
    while v:
        while len(u) >= len(v):
            q = u[-1] * pow(v[-1], -1, p); k = len(u) - len(v); u = trim([(c - q * (v[i - k] if i >= k else 0)) % p for i, c in enumerate(u)])
        u, v = v, u
    return u
def lazy(a, b): s, c = chain(a, b); return chain(s, words(p * c, 6), -1)[0]
for r in range(d - 1, 0, -1):        # a point on the line x + y = r: (r - x)^2 = x^3 - 3 x + b
    m = [(B - r * r) % p, (2 * r - 3) % p, p - 1]; f = ppow([0, 1, 0], p, m); g = gcd(m + [1], [f[0], f[1] - 1, f[2]])
    if len(g) == 2: break
X = -g[0] * pow(g[1], -1, p) % p; Z = (r - X) % p; assert (Z * Z - X**3 + 3 * X - B) % p == 0
s = lazy(words(X, 6), words(Z, 6)); assert value(s) == X + Z == p + r
print(f"point with x + y = 2^384 - {R - value(s)}: x = {X:#x}")
print("doubling of the unreduced sum is right:", (value(lazy(s, s)) - 2 * (X + Z)) % p == 0)
edge = R - (d - 1) // 2; ok = lambda v: (value(lazy(words(v, 6), words(v, 6))) - 2 * v) % p == 0
assert ok(edge - 1) and not ok(edge); print(f"first wrong value: 2^384 - (2^127 + 2^95 - 2^31): {R - edge == 2**127 + 2**95 - 2**31}")
