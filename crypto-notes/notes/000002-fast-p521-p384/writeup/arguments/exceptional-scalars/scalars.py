#!/usr/bin/env python3
"""Three facts on combs of eight parts or lanes, computed on integers from the group orders.
An odd K below 2^L is the sum of e_i 2^i over i < L, with e_i = 2 bit_(i+1)(K) - 1 and the top sign +."""
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "proofs", "tools-schedule"))
from combs import F, lanes
from schedule import ORDER, Schedule
n384, n521 = ORDER["p384"], ORDER["p521"]
sign = lambda K, L, i: 1 if i == L - 1 or K >> i + 1 & 1 else -1
val = lambda K, L, places: sum(sign(K, L, i) << i for i in places)

print("eight parts and 2-bit digits, ordinary last addition: the exceptional scalar n xor 2M and the digits of its last column")
places = [48 * j + i for j in range(8) for i in range(2)]
K = n384 ^ 2 * sum(1 << p for p in places)
assert K < n384 and (K - 2 * val(K, 384, places)) % n384 == 0
print("  P-384: %x, column digits" % K, *[val(K, 384, [48 * j, 48 * j + 1]) >> 48 * j for j in range(8)])

print("eight lanes, K = 1 + 256 + ... + 256^(t-1): steps R <- 2R + A with R = -A")
for name, n, t in (("P-384", n384, 49), ("P-521", n521, 66)):
    K = sum(256**u for u in range(t))
    A = [val(K, 8 * t, range(j, 8 * t, 8)) >> j for j in range(8)]
    R, hits = A[7], 0
    for a in A[6::-1]: hits += R == -a; R = 2 * R + a
    assert R == K
    print("  opposite %s, %d teeth: %d of 7 steps, K // n = %d" % (name, t, hits, K // n))

print("eight lanes, digits of 2k - n over G/2, steps 2R + A by a formula that is right for A = -R: verdict of the layout checker")
for curve, teeth in (("p521", [6] + [5] * 12), ("p384", [7] + [6] * 7), ("p384", [6] * 8)):
    t = sum(teeth)
    S = Schedule(lanes("x", curve, 8, teeth, {"kind": "half", "digits": 8 * t}, F(1, 2), "opp"))
    print("  checker %s, %d teeth: %s" % (curve, t, "rejected" if S.check() else "accepted, no exceptional scalar"))
