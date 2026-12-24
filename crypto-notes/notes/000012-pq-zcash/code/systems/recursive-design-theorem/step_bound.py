"""Evaluates the bound of Step in notes/systems/recursive-design-theorem.md, for Q queries before the key and Q after."""

from math import floor, log2, sqrt

for target in (0.5, 1.0):
    x = (sqrt(1 + 4 * target) - 1) / 2  # x = Q / 2^120 solves x + x^2 = target
    q = 120 + log2(x)
    print(
        f"The bound reaches {target} at Q = 2^{floor(10 * q) / 10}, rounded down; 2Q is {128 - (q + 1):.1f} bits short of 2^128"
    )

K = Q = 2.0**60
print(f"K times the bound at K = Q = 2^60: {K * (Q / 2**120 + Q * Q / 2**240):.3f}")
