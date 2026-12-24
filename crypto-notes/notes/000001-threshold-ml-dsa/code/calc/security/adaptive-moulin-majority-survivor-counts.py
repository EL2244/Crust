#!/usr/bin/env python3
"""Chances of the attack in which the survivors choose the coin, and what a false run gives.

Run:  python3 adaptive-moulin-majority-survivor-counts.py      (seconds)
Expected: Table 1 and the counts of responses in section 2 of security/adaptive-attacks-majority.md; the two controls at the
end print "ok". All lines are counts by formula, for coins from the field of P^4 elements. Nothing is played here.
"""
from math import comb, erfc, hypot, log, log2, sqrt

q = 8380417
P = 240 * q * 2**13 + 1
FIELD = 4 * log2(P)
x, small = P**4 - 1, []
for d in range(2, 1 << 22):
    while x % d == 0:
        small.append(d)
        x //= d
divisors = {1}
for d in small:
    divisors |= {a * d for a in divisors if a * d < 1 << 23}
best = lambda bound: max(d for d in divisors if d < bound)
per = lambda a, b: -(-a // b)
print(f"log2 P^4 = {FIELD:.2f}")

# A batch of K attempts logs 70,013 K relations, and 66,697 K working values stand before the first coin. A party gets
# forwarded entries from f - 1 dealers. Keeping a earlier masks of the coin's dealing clean leaves f - 1 - a free
# directions, and a coin that runs into the next dealing can be moved there with nothing to keep clean.
print("unpacked batch and resharing: T f | batch (K, M) | resharing | binom(2f+1, f) 2^-153.5")
for T in (7, 17, 67, 85, 86, 127):
    f = (T - 1) // 2
    sets, options = log2(comb(2 * f + 1, f)), []
    for K in range(4, 33, 4):
        a = 66697 * K % (f + 1)
        rank = max(min(4, f + 1 - a, f - 1 - a), min(a + 4 - (f + 1), f - 1) if a else 0, 0)
        if rank:
            options.append((min(sets, rank * log2(P)) + log2(best(70013 * K)) - FIELD, K, best(70013 * K)))
    batch = max(options)
    # The blind of the coin must stay clean. With f + 1 = 4 values a dealing it lies in the next dealing, else in the coin's own.
    rank = min(4, f - 1) if f + 1 == 4 else min(4, f - 1 - 4)
    if T % 2 == 0:                  # f + 2 survivors must fit exactly, and their coins lie on a line
        move = min(log2(P), log2(comb(2 * f + 2, f))) + log2(best(2944)) - FIELD
    elif rank > 0:
        move = min(sets, rank * log2(P)) + log2(best(2944)) - FIELD
    else:                           # one root for each set
        move = sets - FIELD
    print(f"{T} {f} | {batch[0]:.1f} ({batch[1]}, {batch[2]}) | {move:.1f} | {sets - 153.5:.1f}")

# Both false values stand in one slot, so both are relations on packed values (section 7.4 of specs/moulin-majority-bytes.md).
# The first is an inverse root of a source of the nonce, and the second one of the kept values that end the list.
# No test of form reads either.
print("packed batch of 32: T N kappa | play (M)")
for T, N in ((7, 10), (17, 25), (67, 100), (85, 128), (86, 128), (125, 128)):
    f = (T - 1) // 2
    kappa = per(256, per(256, (N - 2 * f + 1) // 2))
    c, groups = per(256, kappa), per(32, kappa)
    block = 11 * c * 32
    relations = 2 * (22 * block + 764 * groups) + 3 * block + 1929 * groups + 2 * block + 244 * groups
    M = best(relations - 1)
    assert relations - 242 * groups - M < 44 * block
    sets = comb(2 * f + 1, f) if T % 2 else min(P, comb(2 * f + 2, f))
    print(f"{T} {N} {kappa} | {log2(sets * M) - FIELD:.1f} ({M})")

print("after the mend: T N | (f + 1) 2^-153.5 | union term with a coin in the field of P^8 elements")
for T, N in ((17, 25), (67, 100), (86, 128), (127, 128)):
    f = (T - 1) // 2
    print(f"{T} {N} | {log2(f + 1) - 153.5:.1f} | {log2(sum(comb(N, j) for j in range(f + 1))) + 22.1 - 2 * FIELD:.1f}")

# Responses with no nonce (the dither alone), and responses with no rejection (least squares, then rounding).
var = 20 / 3
for name, g, dither, count in (("s1", 5, 11432, 1280), ("s2", 20, 1810, 1536)):
    after = 1 / (1 / var + 49 * 32 / dither**2)
    t = next(k / 100 for k in range(100, 900) if erfc(k / 100 / sqrt(2)) <= log(2) / count)
    need = (2 * t * hypot(sqrt(472433829120) / (2 * g), dither)) ** 2 / 49
    print(f"{name}: variance {var:.3f} falls to {after:.3f} after 32 responses under the dither; "
          f"2^{log2(need):.1f} responses with no rejection round to it with chance 1/2")

print("control, static figure near -154:", "ok" if abs(log2(70013 * 32) - FIELD + 154.5) < 0.2 else "FAIL")
print("control, a number that divides P^4 - 1 and one that does not:",
      "ok" if (P**4 - 1) % best(2944) == 0 and (P**4 - 1) % (best(2944) + 1) else "FAIL")
