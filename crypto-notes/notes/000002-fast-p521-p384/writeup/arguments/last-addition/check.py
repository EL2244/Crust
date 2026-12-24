#!/usr/bin/env python3
"""Exceptional scalars of the last addition: the numbers of chapter 6 for the curves, and exhaustive runs on small orders.
An addition of the multiples u and v of a point of order n is exceptional if n divides u, v, u - v or u + v."""
N = {256: 2**256 - 2**224 + 2**192 - 0x4319055258e8617b0c46353d039cdaaf,
     384: 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
     521: 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}
assert all(pow(3, n - 1, n) == 1 for n in N.values())
mask = lambda places: sum(1 << p for p in places)

def part(K, L, places):
    """the sum over these bit positions of the L signed terms of the odd number K, |K| < 2^L"""
    x = (K + 2**L - 1) // 2
    return sum((1 if x >> p & 1 else -1) << p for p in places)

def bad(u, v, n): return any(t % n == 0 for t in (u, v, u - v, u + v))

def horner(K, L, n, columns, w, fused=False):
    """columns[0] is the lowest column, each next one lies w places higher. Returns the exceptional steps."""
    c = len(columns) - 1
    val = lambda j: part(K, L, columns[j]) >> w * j
    R, fails = val(c), []
    for j in range(c - 1, -1, -1):
        T = val(j)
        if fused:
            H = R << w - 1
            if bad(H, T, n) or bad(H + T, H, n): fails.append(j)
        elif bad(R << w, T, n): fails.append(j)
        R = (R << w) + T
    assert R == K
    return fails

def split(parts, size, w):
    return [[size * p + w * j + i for p in range(parts) for i in range(w)] for j in range(size // w)]

def candidates(n, L, places):
    return [(m, m * n ^ 2 * mask(places)) for m in range(1, 2**L // n + 1, 2) if m * n ^ 2 * mask(places) < n]

def equal_last(K, L, n, places):
    D = part(K, L, places)
    return (K - 2 * D) % n == 0

print("1. windows: (n xor 2M) - n for w = 2 .. 11")
for c, n in N.items(): print("  P-%d" % c, *["%+d" % ((n ^ 2 * (2**w - 1)) - n) for w in range(2, 12)])

print("2. columns: candidates mn xor 2M below n, and the length in bits of 2n - K")
for c, name, L, places in ((384, "4 parts, 4-bit digits", 384, split(4, 96, 4)[0]), (384, "8 parts, 2-bit digits", 384, split(8, 48, 2)[0]),
                           (384, "8 parts, 4-bit digits", 384, split(8, 48, 4)[0]), (384, "8 lanes, 48 teeth", 384, range(0, 384, 8)),
                           (384, "8 lanes, 49 teeth", 392, range(0, 392, 8)), (521, "8 lanes, 66 teeth", 528, range(0, 528, 8))):
    n = N[c]; found = candidates(n, L, places)
    assert all(equal_last(K, L, n, places) for _, K in found)
    print("  P-%d %s, M %s n:" % (c, name, "<" if mask(places) < n else ">"), *["m = %d, K = %x, %d bits" % (m, K, (2 * n - K).bit_length()) for m, K in found] or ["none"])

print("3. combs with one table, t teeth and c = ceil(bits / t) >= t + 3 columns")
print("  n = 337, t = 2, c = 5: exceptional (K, steps)", [(K, f) for K in range(1, 337, 2) for f in [horner(K, 10, 337, [[j, 5 + j] for j in range(5)], 1)] if f])
for c, n in N.items():
    ts = [t for t in range(2, c) if -(-c // t) >= t + 3]
    hit = [t for t in ts for h in [-(-c // t)] for _, K in candidates(n, t * h, range(0, t * h, h)) if horner(K, t * h, n, [range(j, t * h, h) for j in range(h)], 1) == [0]]
    print("  P-%d, n mod 4 = %d, t = %d .. %d: an exceptional scalar for t in" % (c, n % 4, ts[0], ts[-1]), hit)
runs = 0
for n in range(257, 4096, 2):
    for t in (2, 3):
        h = -(-n.bit_length() // t)
        if h < t + 3: continue
        cols = [range(j, t * h, h) for j in range(h)]
        got = [K for K in range(1, n, 2) if equal_last(K, t * h, n, cols[0])]
        assert got == ([n ^ 2 * mask(cols[0])] if n >> (t - 1) * h + 1 & 1 else []); runs += 1
print("  the bit above the highest tooth decides in all", runs, "layouts with odd n from 257 to 4095")

print("4. windows that end with (R + T) + R, odd K in (n, 2n): e = (n + 2^(w-1)) mod 2^w")
for c in (384, 521): print("  P-%d, w = 2 .. 7: e =" % c, *[(N[c] + 2**(w - 1)) % 2**w for w in range(2, 8)])
runs = 0
for w in (2, 3, 4, 5):
    for n in range(2**(w + 2) + 1, 1024, 2):
        L = w * -(-(n.bit_length() + 1) // w); e = (n + 2**(w - 1)) % 2**w
        got = [(K, f) for K in range(n + 2, 2 * n, 2) for f in [horner(K, L, n, split(1, L, w), w, True)] if f]
        assert got == [(2 * n - 3 * e, [0]), (2 * n - e, [0])]; runs += 1
print("  exactly 2n - 3e and 2n - e fail, in the last step, in all", runs, "cases with w = 2 .. 5 and odd n from 2^(w+2) to 1023")

print("5. run-time combs that end with (R + T) + R: exceptional (K, steps)")
for n, parts, size, w in ((137, 2, 4, 2), (251, 2, 4, 1)):
    cols = split(parts, size, w); L = parts * size; M = mask(cols[0])
    print("  n = %d, %d parts, %d-bit digits, largest |R| + |T| = %d:" % (n, parts, w, (2**L - 1 - M) // 2 + M),
          [(K, f) for K in range(1, n, 2) for f in [horner(K, L, n, cols, w, True)] if f][:6])

print("6. every set of bit positions without the top one, odd n below 128, L up to bits + 2")
runs = 0
for n in range(5, 128, 2):
    for L in range(n.bit_length(), n.bit_length() + 3):
        for M in range(1, min(n, 2**(L - 1))):
            places = [p for p in range(L) if M >> p & 1]; z = n ^ 2 * M
            got = [K for K in range(2 - n, n, 2) if equal_last(K, L, n, places)]
            assert got == ([-z, z] if z < n else [])
            if M & 1: assert all(part(K, L, places) % n and (K - part(K, L, places)) % n for K in range(2 - n, n, 2))
            runs += 1
print("  M < n, odd K in (-n, n): equal operands exactly for K = +-(n xor 2M); both finite if bit position 0 is in M;", runs, "cases")
n, L = 13, 5
print("  beyond n, an operand can be infinite: n = 13, L = 5, M = 1:", [(K, K - part(K, L, [0])) for K in range(n + 2, 2 * n, 2) if (K - part(K, L, [0])) % n == 0])
