#!/usr/bin/env python3
"""weights.py: lengths of weights in batch verification, and a reduction modulo n from a table of the key."""
import math
import random
N = {384: 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
     521: 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}
rnd = random.Random(1)


def windows(k, w):
    c = 0
    while k:
        if k & 1:
            r = k % 2**w
            k -= r - 2**w if r >> (w - 1) else r
            c += 1
        k >>= 1
    return c


print("Sliding windows with odd digits below 16 on a uniform 128-bit weight: %.1f digits" % (sum(windows(rnd.getrandbits(128), 5) for _ in range(20000)) / 20000))


def shortest_odd(n, c):
    """The least max(|v|, |u|) over u = v c mod n with u and v odd."""
    a, b = (0, n), (1, c)
    norm = lambda x: x[0]**2 + x[1]**2
    while True:
        if norm(a) < norm(b):
            a, b = b, a
        q = (2 * (a[0] * b[0] + a[1] * b[1]) + norm(b)) // (2 * norm(b))
        if q == 0:
            break
        a = (a[0] - q * b[0], a[1] - q * b[1])
    best = None
    for i in (0, 1, 2, 3):                       # i a + j b, with j near the zeros of either coordinate and of their sum and difference
        near = {(-i * x) // y + t for x, y in [(a[0], b[0]), (a[1], b[1]), (a[0] + a[1], b[0] + b[1]), (a[0] - a[1], b[0] - b[1])] if y for t in range(-2, 4)}
        for j in near:
            v, u = i * a[0] + j * b[0], i * a[1] + j * b[1]
            if v & u & 1 and (best is None or max(abs(v), abs(u)) < best):
                best = max(abs(v), abs(u))
    return best


for m in (101, 1009):                            # the search against all pairs
    for c in range(1, m):
        assert shortest_odd(m, c) == min(max(v, abs(u)) for v in range(1, m + 1, 2) for u in (v * c % m, v * c % m - m, v * c % m + m) if u & 1)
print("\nShortest pair (v, u) of odd numbers with u = v c mod n, 20000 random c: part below 2^bits, and three-bit digits for that length")
for bits, lo in ((384, 192), (521, 261)):
    L = [shortest_odd(N[bits], rnd.randrange(1, N[bits])).bit_length() for _ in range(20000)]
    for t in range(lo, lo + 7):
        print("P-%d  2^%d  %.3f  %d" % (bits, t, sum(x <= t for x in L) / len(L), -(-t // 3)))
print("a lattice weight of 326 bits on P-521 has %d three-bit digits" % -(-326 // 3))


def halfway(n, c):
    """The two vectors (a, s), (b, t) that Euclid's algorithm leaves at the first remainder b with b^2 <= n."""
    a, s, b, t = n, 0, c, 1
    while b * b > n:
        q = a // b
        a, s, b, t = b, t, a - q * b, s - q * t
    return a, s, b, t


def reduced(a, s, b, t):
    """Lagrange's reduction; (b, t) is the shorter vector."""
    while True:
        q = (2 * (a * b + s * t) + b * b + t * t) // (2 * (b * b + t * t))
        a, s = a - q * b, s - q * t
        if a * a + s * s >= b * b + t * t:
            return a, s, b, t
        a, s, b, t = b, t, a, s


def weight(a, s, b, t, l, z):
    """(w c, w) from 128 bits z, of which l go to the coefficient of (b, t); both entries are odd."""
    x, y = 2 * (z % 2**l - 2**(l - 1)) + (a + s) % 2, 2 * ((z >> l) - 2**(127 - l)) + (b + t) % 2
    return x * b + y * a, x * t + y * s


print("\nLattice weights from 128 random bits, 20000 random c: part of the weights that reach 2^bits")
for bits, top in ((384, 257), (521, 326)):
    n, draw, euclid, split, corner = N[bits], random.Random(2), 0, 0, 0
    for _ in range(20000):
        c, z = draw.randrange(1, n), draw.getrandbits(128)
        e = halfway(n, c)
        a, s, b, t = r = reduced(*e)
        assert abs(a * t - b * s) == n and 2 * abs(a * b + s * t) <= b * b + t * t <= a * a + s * s
        l = 64 + ((4 * (a * a + s * s) // (b * b + t * t)).bit_length() - 1) // 4
        for v, k in ((e, 64), (r, l)):
            u, w = weight(*v, k, z)
            assert u & w & 1 and (w * c - u) % n == 0
        euclid += max(map(abs, weight(*e, 64, z))) >= 2**top
        split += max(map(abs, weight(*r, l, z))) >= 2**top
        corner = max(corner, (abs(b) << l) + (abs(a) << 128 - l), (abs(t) << l) + (abs(s) << 128 - l))
    assert euclid > 3000 and split == 0 and corner < 2**top
    print("P-%d  2^%d  Euclid's vectors with 64 + 64 bits %.2f, reduced basis with the bits divided by length %.2f (no string above 2^%.2f)" % (
        bits, top, euclid / 20000, split / 20000, math.log2(corner)))

print("\ns = r + h a mod n from the table T_i = a 2^(52 i) mod n, for h of L + 32 bytes, as in the Schnorr example, and of 2 L bytes")
for bits, hb in ((384, 640), (384, 768), (521, 784), (521, 1056)):
    n = N[bits]
    k, t = -(-hb // 52), 2**bits - n
    for i in range(2000):
        a, r, h = (n - 1, n - 1, 2**hb - 1) if i == 0 else (rnd.randrange(n), rnd.randrange(n), rnd.getrandbits(hb))
        s = r + sum((h >> 52 * j) % 2**52 * (a * 2**(52 * j) % n) for j in range(k))
        s = s % 2**bits + (s >> bits) * t
        assert s < 2 * n and (s - r - h * a) % n == 0
    bound = (n - 1) * (1 + k * (2**52 - 1))
    assert 2**bits + (bound >> bits) * t <= 2 * n
    print("P-%d, h of %d bits: %d digits, sum below 2^%d, quotient of %d bits, 2^%d - n of %d bits, one subtraction of n at most; table of %d bytes" % (
        bits, hb, k, bound.bit_length(), bound.bit_length() - bits, bits, t.bit_length(), k * -(-bits // 8)))
