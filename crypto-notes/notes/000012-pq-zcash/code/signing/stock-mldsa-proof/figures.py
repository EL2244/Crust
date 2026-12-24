"""Computed figures for ML-DSA inside the recursive design's proof."""

import os
import re
from fractions import Fraction
from math import comb, log2

Q = 8380417
SHAKE256_RATE, SHAKE128_RATE = 136, 168
SALT = 32

# FIPS 204: rows k, columns l, bits per coefficient of w1, key bytes, signature bytes.
SETS = {"ML-DSA-44": (4, 4, 6, 1312, 2420), "ML-DSA-65": (6, 5, 4, 1952, 3309), "ML-DSA-87": (8, 7, 4, 2592, 4627)}


def lg(p):
    return log2(p.numerator) - log2(p.denominator)


def absorb(n):
    """Keccak-f calls of SHAKE256 on n bytes, for at most one block of output."""
    return n // SHAKE256_RATE + 1


def ball_overflow(cap, tau=60):
    """Probability that SampleInBall needs more than cap uniform bytes."""
    alive = {256 - tau: Fraction(1)}  # the index that awaits a byte
    for _ in range(cap - 8):  # the first 8 bytes are signs
        step = {}
        for i, p in alive.items():
            accept = Fraction(i + 1, 256)
            step[i] = step.get(i, 0) + p * (1 - accept)
            if i < 255:
                step[i + 1] = step.get(i + 1, 0) + p * accept
        alive = step
    return sum(alive.values())


def matrix_overflow(cap, entries=56):
    """Probability that some entry of the matrix needs more than cap uniform bytes."""
    n, accept = cap // 3, Fraction(Q, 2**23)
    one = sum(comb(n, a) * accept**a * (1 - accept) ** (n - a) for a in range(256))
    return 1 - (1 - one) ** entries


print("set        reply  signature  entries  Keccak-f in Y  in X")
for name, (k, l, bits, pk, sig) in SETS.items():
    # mu from (tr, 2 + 6 context bytes, message); the commitment hash; SampleInBall.
    y = absorb(64 + 8 + 32) + absorb(64 + 32 * k * bits) + 1
    x = y + absorb(pk) + 5 * k * l
    print(f"{name}  {SALT + pk + sig:5}  {sig:9}  {k * l:7}  {y:13}  {x:4}")

print(f"\nexpanded ML-DSA-87 key: {8 * 8 * 256 * 23 // 8} bytes")

print("\nlog2 of the probability of passing a cap, ML-DSA-87")
print(f"SampleInBall, {SHAKE256_RATE} bytes: {lg(ball_overflow(SHAKE256_RATE)):.1f}")
print(f"ExpandA, {5 * SHAKE128_RATE} bytes per entry: {lg(matrix_overflow(5 * SHAKE128_RATE)):.1f}")

# Millions of cycles: the mean, the 99th percentile and the part before the screen.
# The hash signer's are from ../recursive-hash-signer/device_wallet.out, with the most of 128 runs for the tail.
here = os.path.dirname(os.path.abspath(__file__))
# The host's proving after approval, in the 81 kB variant, for the hash signer and forms Y and X.
after = [
    float(x) for x in re.findall(r"after approval: ([\d.]+)", open(os.path.join(here, "cycle", "times.out")).read())[:3]
]
rows = {"hash signer": (317.2, 357.9, 16.4, after[0])}
for line in open(os.path.join(here, "device", "run.out")):
    m = re.match(r"form X ML-DSA-87 (.*?) +equal.*\| +([\d.]+) \(([\d.]+)\).*screen ([\d.]+)", line)
    if m:
        rows["form X, " + m[1]] = (*map(float, m.groups()[1:]), after[2])

MHZ = 64
print(f"\nseconds at {MHZ} MHz: from approval to proof; the device with a 12% margin, mean and 99th percentile")
for name, (cycles, tail, before, proving) in rows.items():
    print(f"{name}: {(cycles - before) / MHZ + proving:.1f}; {1.12 * cycles / MHZ:.1f}, {1.12 * tail / MHZ:.1f}")

print(f"\nseconds at {MHZ} MHz from approval to proof, at the 99th percentile (hash signer: the most of 128 runs)")
for name, (cycles, tail, before, proving) in rows.items():
    print(f"{name}: {(tail - before) / MHZ + proving:.1f}")
