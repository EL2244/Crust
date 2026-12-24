#!/usr/bin/env python3
"""Steps that compare sizes. f and g have opposite signs; a step adds f to an odd g, halves, and keeps as f the old value whose
sign is opposite to the result. On exact values |f||g| at least halves at every step, so 2b steps suffice for b bits.
On words the steps see the low k bits and the top h bits of the magnitudes only. Whole runs on 64-bit words must not overflow,
must return the matrix column (v, r) and must end at the gcd."""
import random
from listings import sizes
bits = lambda x: abs(x).bit_length()

def words(f, g, k, h):
    "the words of -f and g: low k bits, the marker above them, the top h bits above that, as in ../divstep-words/sizes.cpp"
    n = max(bits(f), bits(g), h); b = 2 * k + 1; a = 3 * k + 3
    word = lambda x: x % 2**k + (x >> n - h) * 2**a
    return -word(f), word(g) + 2**b
def batch(f, g, k, h):
    "k steps from (-f, g), decided on the words and applied to the values; the magnitudes are returned"
    F, G = words(f, g, k, h); f, v, r = -f, 0, 1
    for _ in range(k):
        odd = G % 2; _, F1, G1 = sizes(0, F, G)
        f, g = (g if F1 != F else f), (g + odd * f) // 2; v, r = 2 * (r if F1 != F else v), r + odd * v
        assert -2**63 <= 128 * G < 2**63 and -2**63 <= 128 * F < 2**63; F, G = F1, G1
    assert all((W + 2**k >> k + 1) % 2**(k + 2) == x for W, x in ((F, v), (G, r)))
    return abs(f), abs(g)

R = random.Random(3)
for _ in range(20000):
    f, g = R.randrange(2**40) | 1, -R.randrange(1, 2**40)
    if R.randrange(2): f, g = -f, -g
    _, f1, g1 = sizes(0, f, g); assert 2 * abs(f1 * g1) <= abs(f * g) and f1 % 2 and (g1 == 0 or f1 * g1 < 0)
print("exact values: |f||g| at least halves at every step (20000 random pairs)")
k = max(k for k in range(1, 32) if 7 + (3 * k + 3) + k + 1 <= 64)
print("64-bit words scaled by 128, h = k: inner batches of k = %d steps" % k)
for b, p in ((384, 2**384 - 2**128 - 2**96 + 2**32 - 1), (521, 2**521 - 1)):
    most = 0
    for x in [1, 2, p - 1, p - 2, p // 2, p // 3] + [2**i for i in range(b)] + [p - 2**i for i in range(b - 1)] + [R.randrange(1, p) for _ in range(2000)]:
        f, g, n = p, x, 0
        while g: f, g = batch(f, g, k, k); n += k
        assert abs(f) == 1; most = max(most, n)
    print("%d bits: bound %d steps on exact values; on words 2b - 1 steps, %d in whole inner batches; g = 0 after at most %d on the inputs tried" % (b, 2 * b, -(-(2 * b - 1) // k) * k, most))
rate = 1199 / 521
print("by dependency loops, half-delta takes %.2f cycles a bit with hand-overs of six cycles after 26 steps;" % (rate * (3 + 6 / 26)))
print("size comparison is level with it at hand-overs of %.1f cycles after %d steps" % ((rate * (3 + 6 / 26) / 2 - 3) * k, k))
print("period three takes %.2f cycles a bit with the same hand-overs, size comparison %.2f without any" % (1377 / 521 * (2 + 6 / 26), 2 * 3))
