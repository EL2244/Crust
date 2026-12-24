#!/usr/bin/env python3
"""The number of classical queries Q at which the ideal-cipher bounds of Theorems A and E reach 1/2 or 1."""

from fractions import Fraction as F

rho = 1 + F(1, 2**256)
circuits = 16
good_c = 2053 + 33 * circuits
step_c = F(2049 + 4, 2)


def good(q):
    return rho * (q / 2**131 + good_c * q * q / 2**256)


def step1(q):
    return rho * (q * (F(1, 2**132) + F(2049, 2**256) + F(1, 2**152)) + step_c * q * q / 2**256)


def rare(q, b):
    return rho * (q / 2**b + q * q / 2**257)


def reach(f, p):
    lo, hi = 0.0, 140.0
    for _ in range(50):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(F(2.0**mid)) <= p else (lo, mid)
    return lo


print(f'constant of Q^2 / 2^256: Gt.good {good_c} for {circuits} circuits, step1 {float(step_c)}')
print('lg Q at 1/2 and at 1')
for name, f in (
    ('Gt.good', good),
    ('step1', step1),
    ('rare, history proofs', lambda q: rare(q, 160)),
    ('rare, service proofs', lambda q: rare(q, 140)),
    ('rare, both kinds', lambda q: rare(q, 160) + rare(q, 140)),
):
    print(f'  {name:22} {reach(f, F(1, 2)):7.2f} {reach(f, 1):7.2f}')
