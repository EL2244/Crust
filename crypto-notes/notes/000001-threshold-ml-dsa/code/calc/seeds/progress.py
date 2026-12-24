#!/usr/bin/env python3
# python3 calc/seeds/progress.py
# The terms of the proofs of progress of the key sessions on a timely log (proofs/varve.md),
# and the longest head or part of an honest Varve post.
# The lines on Search also give the first term of Theorem 4 in proofs/own-key-timelock.md, for one view.
# 2^-174.8 is the failure rate of ML-KEM-1024 (FIPS 203, Table 1).
import os, sys
sys.dont_write_bytecode = True
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != os.path.dirname(os.path.abspath(__file__))]  # numbers.py beside this file would hide the standard module
from fractions import Fraction
from math import ceil, comb, log2


def lg(x):
    x = Fraction(x)
    return log2(x.numerator >> max(0, x.numerator.bit_length() - 60)) + max(0, x.numerator.bit_length() - 60) \
        - log2(x.denominator >> max(0, x.denominator.bit_length() - 60)) - max(0, x.denominator.bit_length() - 60)


def up(x, places=1):
    return f"2^{ceil(10**places * x + 1e-9) / 10**places:.{places}f}"


def total(*logs):
    top = max(logs)
    return top + log2(sum(2.0 ** (x - top) for x in logs))


def fewer(n, k, p):
    """The chance of fewer than k successes among n."""
    return sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(k))


def ball(tau, count):
    """The chance that SampleInBall places fewer than tau values from count bytes."""
    state = [Fraction(1)] + [Fraction(0)] * tau
    for _ in range(count):
        for n in range(tau - 1, -1, -1):
            p = Fraction(257 - tau + n, 256)
            state[n + 1] += state[n] * p
            state[n] *= 1 - p
    return 1 - state[tau]


print("log2 figures are rounded up, and room is rounded down")
print("Stall, the bounded loops of the ML-DSA code")
balls = {}
for name, tau, mean in (("ML-DSA-65", 49, 5.1), ("ML-DSA-87", 60, 3.85)):
    balls[name] = lg(1000 * ball(tau, 248))
    print(f"  {name}: 814 attempts fail {up(814 * log2(1 - 1 / mean))}, 1,000 fail {up(1000 * log2(1 - 1 / mean))} at the mean of FIPS 204, Table 1;"
          f" a challenge of 1,000 attempts runs out of bytes {up(balls[name])}")
matrix, secrets = lg(56 * fewer(336, 256, Fraction(8380417, 2**23))), lg(15 * fewer(962, 256, Fraction(15, 16)))
print(f"  a session key of ML-DSA-87: the matrix {up(matrix)}, the secret vectors {up(secrets)}")
print(f"  one call, with 2^-256 for the attempts (FIPS 204, Appendix C): {up(total(-256, *balls.values(), matrix, secrets))}")

print("Search, (Q_h + 1) N 2^-174.8 for one attempt")
for n in (25, 100, 128):
    print(f"  N = {n}: " + "; ".join(f"{up(log2((2**h + 1) * n) - 174.8)} at 2^{h} calls" for h in (64, 128)))

CAPSULE, DIGEST = 1568, 48
packed = lambda n: n + -(-n // 2)


def varve(n):
    """The longest head or part of an honest post, at the largest plan, over all numbers of counted dealers."""
    f, rows = (n - 1) // 3, 2**20 + 960
    t, pads = n - f, 21 * rows + 205 * 2**14
    pairs = pads + 21 * rows
    rest = packed(pairs + 246 + 36)
    slices = max(packed(-(-(21 * d * rows + pads * (d - t)) // (f + 1))) for d in range(t, n + 1))
    return max(CAPSULE + rest, 2 + f * (37 + rest), 2 + f * (CAPSULE + packed(pairs)),
               2 + n * DIGEST + packed(21 * rows * f), 2 + slices)


print("the longest head or part of an honest post, in bytes, against 2^32 = 4,294,967,296")
size = max(map(varve, range(4, 129)))
print(f"  Varve: {size:,}, {'fits' if size < 2**32 else 'does not fit'}")
