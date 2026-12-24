#!/usr/bin/env python3
"""The classical sums of the main text and the bounds of Appendix D, as log2 of the work at which they reach a level."""
import os
import re
from math import floor, log2, sqrt

P = 2.0**-256


def bits(bound, level=1.0, low=0.0, high=140.0):
    """log2 of the Q at which bound(Q) reaches the level, rounded down to two places."""
    for _ in range(200):
        mid = (low + high) / 2
        low, high = (mid, high) if bound(2.0**mid) < level else (low, mid)
    return floor(100 * low) / 100


def terms(rounds132, rounds140, collisions):
    return lambda q: rounds132 * q * 2.0**-132 + rounds140 * q * 2.0**-140 + collisions * q * q * P


def show(name, *values):
    print(f"  {name:58}", *(f"{v:7.2f}" for v in values))


print("Theorem 1, classical calls: reaches 1; 2^-20")
for name, bound in (("one step", terms(1, 0, 1 / 2)),
                    ("four steps and two collision terms", terms(3, 1, 3)),
                    ("the same, with a term for SHA-256", terms(3, 1, 7 / 2))):
    show(name, bits(bound), bits(bound, 2.0**-20))

print("Lean's bounds (Fin, child_fin), classical calls")
LEAN = (("block proof or seal", (1, 0, 1 / 2)), ("batch", (1, 0, 5 / 6)),
        ("wallet proofs", (2, 0, 5 / 6)), ("history proof", (0, 1, 1 / 2)))
for name, t in LEAN:
    show(name, bits(terms(*t)))
upper = [sum(t[i] for _, t in LEAN[:3]) for i in range(3)]
four = [sum(t[i] for _, t in LEAN) for i in range(3)]
show("upper three levels (FinYBase)", bits(terms(*upper)))
for extra in (1, 2, 3):
    show(f"four levels and {extra} collision terms", bits(terms(four[0], four[1], four[2] + extra / 2)))
show("quantum queries, block proof (FinQ)", bits(lambda q: 8 * q * q * (2.0**-132 + q * P)))

print("Sums with the constants of other pages")
for steps in (4, 8, 19):
    show(f"one-proof design's count, {steps} steps", bits(terms(steps, 0, 3 * steps / 4 + 1 / 2)))
show("recursive back ends' count, tower", bits(terms(4, 1, 3 / 2 + 5 / 6 + 3 / 2)))
show("recursive back ends' count, ranked merges", bits(terms(8, 1, 1 + 5 + 3 / 2)))

print("Load of Appendix A")
SECONDS = 50 * 365.25 * 86400
show("wallet proofs a second, 2^50 calls at 670 each", 2**50 / SECONDS / 670)
show("batches a second, 2^50 calls at 14 * 2^10 each", 2**50 / SECONDS / (14 * 2**10))
gates = 60 + 17.22 - 2
show("log2 gates in 2^60 Keccak calls at the low price", gates)
show("core-years at 2^43.8 gates a second", 2 ** (gates - 43.8) * 50 / SECONDS)

print("Theorem 2: log2 of its term, m = 2^31 attempts, 16 calls a column")


def hiding(q, c, m=2.0**31, l=16):
    return 2 * (l + 4) * m * sqrt(q * P) + 4 * q * sqrt(m * P) + sqrt((l + 7) * m * c * P)


show("delta_h at q = 2^64, c = 2^80", log2(hiding(2.0**64, 2.0**80)))
show("its square at q = 0, c = 2^128", 2 * log2(hiding(0, 2.0**128)))

print("Theorem E.3, 2^30 keys with 2^64 signatures each: classical; quantum")
signer = open(os.path.dirname(os.path.abspath(__file__)) + "/../../../signing/stateless-hash-signer/figures.out").read()
honest = 2.0 ** (30 + 64 + float(re.search(r" sign ([\d.]+) table", signer)[1]))          # calls of honest signing
target = 2.0**-127 + 2.0 ** float(re.search(r"^random: X2.*?bits \(.*?, .*?, (.*?)\)", signer, re.M)[1])


def forgery(guess, c=0.0):
    """Bits against classical and quantum queries, with a guess at a secret and c further classical calls."""
    root = sqrt(guess) + sqrt(target)
    return bits(lambda q: (q + c) * (guess + target)), bits(lambda t: (2 * t * root + sqrt(c * (guess + target))) ** 2)


show("as stated", *forgery(2.0**-192))
show("log2 of the calls of honest signing", log2(honest))
show("with these charged as classical calls", *forgery(2.0**-192, honest))
show("with a collision term Q^2 / 2^257", bits(lambda q: q * (2.0**-192 + target) + q * q * P / 2))
show("log2 of a guess at one of 2^30 * 2^69 chaining values", log2(2.0 ** (30 + 69) * P))
show("with that guess", *forgery(2.0**-192 + 2.0 ** (30 + 69) * P))

print("Grafting: log2 of the tries for a message under a given one-time key, by layer from the top")
HEIGHTS = (4, 6, 6, 6, 6, 6, 5, 5, 5, 5, 5, 5)
print(" ", *(sum(HEIGHTS[: i + 1]) for i in range(len(HEIGHTS))))
