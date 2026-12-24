#!/usr/bin/env python3
"""Inputs and small numbers behind statements of chapter 8, on the reference model of the curves."""
import math, os, random, sys
note = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../..")
sys.path.insert(0, note + "/writeup/programs")
import curves as ec
rnd = random.Random(8)
CURVES = [(ec.P384, 192, 16 * 51, 39), (ec.P521, 260, 22 * 51, 53)]   # h, divsteps of a shortened run, columns of five bits
slow = [int(l, 16) for l in open(note + "/code/small/testdata/slow.txt") if l[0] not in "#\n"]

def valid(c, A, e, r, s):
    R = c.muladd(e * pow(s, -1, c.n), r * pow(s, -1, c.n), A)
    return R is not None and R[0] % c.n == r

def divsteps(n, x):
    """The number of steps of the rule of period three after which f stays +-1, from (f, g) = (n, x)."""
    y, f, g, k, last = 0, n, x, 0, 0
    while g:
        s, i = ((-1, 0), (-1, 1), (1, 1))[k % 3]
        if g & 1 and y >= 0: y, f, g = -y, g, (g + s * f) >> 1
        else: y, g = y + i, (g + s * (g & 1) * f) >> 1
        k += 1
        if abs(f) != 1: last = k + 1
    return last

def odd_digits(k, columns):
    top = lambda p: k >> p | 1
    return [top(5 * i) - 32 * top(5 * i + 5) for i in range(columns - 1)] + [top(5 * columns - 5)]

def naf_weight(k, w):
    count = 0
    while k:
        if k & 1: k -= (k + (1 << w - 1)) % (1 << w) - (1 << w - 1); count += 1
        k >>= 1
    return count

for c, h, steps, columns in CURVES:
    n, p, G = c.n, c.p, c.G
    scalar = lambda: rnd.randrange(1, n)
    print(c.name)
    print("  r + n < p for a share 2^%.1f of all r" % (math.log2(p - n) - math.log2(n)))

    d, e, s = scalar(), scalar(), scalar(); A = c.mul(d, G); r = -e * pow(d, -1, n) % n
    assert c.muladd(e * pow(s, -1, n), r * pow(s, -1, n), A) is None
    print("  r = -e/d with any s: the sum is O")

    e, k, s = scalar(), scalar(), scalar(); R = c.mul(k, G); r = R[0] % n
    k1, k2 = e * pow(s, -1, n) % n, r * pow(s, -1, n) % n; low, high = k2 % 2**h, k2 >> h
    wrong = c.mul(pow(high, -1, n), c.add(R, c.neg(c.muladd(k1, low, A))))
    assert c.on_curve(*wrong) and c.add(c.muladd(k1, low, A), c.mul(high, wrong)) == R and not valid(c, A, e, r, s)
    print("  a false signature passes with a point in place of [2^h]A that is made without the private key")

    sample = [divsteps(n, scalar()) for _ in range(2000)]
    mean = sum(sample) / 2000; dev = (sum((x - mean)**2 for x in sample) / 2000)**.5
    most, x = max((divsteps(n, x), x) for x in slow if 0 < x < n)
    print("  divsteps modulo n: a shortened run has %d; random s needs %.0f +- %.1f; %d are needed for s = %x" % (steps, mean, dev, most, x))
    assert most > steps

    half = (n.bit_length() + 1) // 2
    for i, j in ((1, 1), (3, 1), (1, 3), (5, 3), (2, 1)):
        hits = sum(any(abs(j * a) == abs(i * b) for a, b in zip(*(odd_digits(rnd.getrandbits(half) | 1, columns) for _ in "uv")))
                   for _ in range(20000))
        print("  R = (%d/%d)A: some column of five bits adds equal or opposite points for %.0f%% of the pairs (u, v)" % (i, j, hits / 200))

    both = 0
    for _ in range(400):
        k, e = scalar(), scalar(); R = c.mul(k, G); s = pow(k, -1, n) * (e + R[0] * d) % n
        if R[1] & 1: s = n - s
        both += s < n // 2
    print("  after the choice of even y, s is below n/2 for %d of 400 nonces" % both)

    seen = set()
    while len(seen) < 2:
        P, Q = (c.lift(c.mul(scalar(), G)[0], 0) for _ in "PQ"); seen.add(P[1] * Q[1] % p & 1)
    print("  two even ordinates have products of either parity")

p = 2**521 - 1; x = pow(rnd.randrange(p), 2, p); y = 2 * x % p
for _ in range(519): y = 2 * y * y % p
assert y * y % p == x and (2**520 - 1) % 521 == 0
print("519 steps y -> 2 y^2 from 2 x give a square root of x modulo 2^521 - 1; limb products of a square: %d for ten limbs, %d for eleven" % (10 * 11 // 2, 11 * 12 // 2))
print("entries of 144 bytes in 32 KiB: %d; 128 of them hold digits below 256, 224 below 448" % (32768 // 144))
print("digits below 16 in a weight of 128 bits: %.1f on average" % (sum(naf_weight(rnd.getrandbits(128), 5) for _ in range(20000)) / 20000))
