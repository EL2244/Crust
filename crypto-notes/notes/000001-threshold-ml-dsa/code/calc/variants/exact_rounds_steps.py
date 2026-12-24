"""Constants of proofs/exact-rounds-steps.md: the wide signer.

Run:  python3 exact_rounds_steps.py   (seconds)

All arithmetic is exact, on integers and fractions.
"""
import sys
from fractions import Fraction as Fr
from itertools import product
from math import log2

Q, bad = 8380417, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


lg = lambda x: log2(x.numerator) - log2(x.denominator)

PZ, PW = Fr(1048183, 2 ** 20), Fr(16 * 523383, Q)
A0 = PZ ** 1280 * PW ** 1536
check(f"both norm tests pass on uniform values with chance a_0 = {float(A0):.6f}, a_0^128 = 2^{lg(A0 ** 128):.1f}", A0 < Fr(1954, 10 ** 4) and A0 ** 128 < Fr(1, 2 ** 301))
check(f"the largest share of a value of w_1 is 2^{lg(Fr(523777, Q) ** 1536):.2f}", Fr(523777, Q) ** 1536 < Fr(1, 2 ** 6143))
check("classical calls: at 2^128 calls and 2^70 attempts the terms of Theorem 3 sum to under 2^-230", 2 ** 70 * (Fr(1, 2 ** 396) + Fr(1, 2 ** 301)) + Fr(2 ** 256, 2 ** 513) + Fr(1, 2 ** 512) + Fr(2 ** 198, 2 ** 6142) < Fr(1, 2 ** 230))
check("quantum calls: 2^70 (2^-233 + 2^-301) + 2^-395 / 2^-232 is under 2^-161, and twice the largest share is under 2^-6142", 2 ** 70 * (Fr(1, 2 ** 233) + Fr(1, 2 ** 301)) + Fr(1, 2 ** 163) < Fr(1, 2 ** 161) and 2 * Fr(523777, Q) ** 1536 < Fr(1, 2 ** 6142))


def small(q, n, m, gam, beta, cell):
    """All keys, challenges and nonces of a small ring: the passes (c, z) of the signer and of the simulator, which reads t only."""
    mul = lambda a, b: [sum((a[j] * b[(i - j) % n]) * (1 if j <= i else -1) for j in range(n)) % q for i in range(n)]
    cen = lambda x: (x + q // 2) % q - q // 2
    high = lambda x: (x + cell // 2 - 1) // cell % ((q - 1) // cell)
    low = lambda x: cen(x - high(x) * cell)
    same = True
    for a in ([3, 7], [11, 2], [0, 5]):
        for s1, s2, c in product(product((-1, 0, 1), repeat=n), product((-1, 0, 1), repeat=n), ((1, 0), (0, -1))):
            t = [(u + v) % q for u, v in zip(mul(a, s1), s2)]
            real, sim = set(), set()
            for y in product(range(-gam + 1, gam + 1), repeat=n):
                w, z = mul(a, y), [u + cen(v) for u, v in zip(y, mul(c, s1))]
                if max(map(abs, z)) < gam - beta and max(abs(low((u - v) % q)) for u, v in zip(w, mul(c, s2))) < cell // 2 - m:
                    real.add((tuple(z), tuple(map(high, w))))
                r = [(u - v) % q for u, v in zip(mul(a, y), mul(c, t))]
                if max(map(abs, y)) < gam - beta and max(abs(low(u)) for u in r) < cell // 2 - m:
                    sim.add((y, tuple(map(high, r))))
            same &= real == sim
    return same


check("in a ring of degree 2 modulo 97 the passes of signer and simulator are one set, for all keys and challenges", small(97, 2, 1, 8, 1, 24))
check("control: with no margin on the response the two sets are not equal", not small(97, 2, 1, 8, 0, 24))
check("control: with no margin on the low part the two sets are not equal", not small(97, 2, 0, 8, 1, 24))

sys.exit(1 if bad else 0)
