#!/usr/bin/env python3
"""Products in double precision, on integers rounded to 53 bits: ties, the room of a chained column, and columns with one FMA a product."""
import math, random
random.seed(1)


def rne(x):
    k = max(abs(x).bit_length() - 53, 0)
    q, r = divmod(abs(x), 1 << k)
    q += 2 * r > 1 << k or (2 * r == 1 << k and q & 1)
    return (q << k) * (1 if x >= 0 else -1)


def chain(K, products):
    H, L = K, 0
    for P in products:
        h = rne(P + H)
        L, H = rne(L + rne(P + rne(H - h))), h
    return H - K, L


print("ties")
for w in range(2, 11):
    assert sum(u * v % 2**w == 2**(w - 1) for u in range(2**w) for v in range(2**w)) == w * 2**(w - 1)
print(f"  pairs modulo 2^w with u v = 2^(w-1): w 2^(w-1), checked for w <= 10; w = 48: one product in 2^{49 - math.log2(48):.1f}")
K, tie = 3 * 2**99, lambda u, v: u * v % 2**48 == 2**47
ends = [s * (2**k + 64) for k in (46, 47) for s in (1, -1)]
assert not any(tie(u, v) for u in ends for v in ends) and tie(-2**47, 2**47 - 1) and tie(2**47, 1)
a, b = -2**47 * (2**47 - 1), 2**48
print("  limbs +-(2^46 + 64), +-(2^47 + 64): no tie; -2^47 times 2^47 - 1: tie, parts in two orders", chain(K, [a, b])[1], chain(K, [b, a])[1])

print("room of a chained column: n (S + u/2) <= 2^51 u and n u/2 <= 2^53 for the best grid u = 2^g; S = (2^(w-1) - 1)^2")
for w in (48, 50, 51, 52):
    print(f"  w = {w}: n <= {max(min(2**(51 + g) // ((2**(w - 1) - 1)**2 + 2**(g - 1)), 2**(54 - g)) for g in range(1, 55))}")


def spoil(K):
    """Ten products of limbs below 2^51 that the chain from K sums wrongly: every remainder is taken positive and large, the last odd."""
    u, s, out = 2**51 - 2**11 + 1, 1 if K >= 0 else -1, []
    for k in range(10):
        tries = [s * u * (2**51 - 1 - random.getrandbits(44)) for _ in range(24)]
        if k == 9:
            return next((out + [P] for P in tries if sum(chain(K, out + [P])) != sum(out) + P), None)
        out.append(max(tries, key=lambda P: s * chain(K, out + [P])[1]))


starts = [0] + [rne(s * random.getrandbits(e)) for e in range(1, 200) for s in (1, -1)] + [3 << e for e in range(200)]
assert all(spoil(K) for K in starts)
print(f"  a wrong column of ten 52-bit products found for each of {len(starts)} starts K")
for _ in range(2000):
    P = [random.choice((1, -1)) * random.randint(2**46, 2**47) * random.randint(2**46, 2**47) for _ in range(22)]
    assert sum(chain(K, P)) == sum(P)
print("  control: 22 products of 48-bit limbs are summed exactly")

print("one FMA a product, P-384 in n centred limbs: bits of the largest column above its grid")
for n in (16, 15, 14):
    e = [-(-384 * i // n) for i in range(n + 1)]
    col = [(sum(2**(e[i + 1] + e[k - i + 1] - 2) for i in range(n) if 0 <= k - i < n), min(e[i] + e[k - i] for i in range(n) if 0 <= k - i < n)) for k in range(2 * n - 1)]
    print(f"  n = {n}: {n * n} products, {max(math.log2(c) - g for c, g in col):.1f} bits")
