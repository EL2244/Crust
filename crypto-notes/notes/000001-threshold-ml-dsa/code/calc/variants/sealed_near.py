"""Sealed attempts: the chance of more than J near coefficients, and how rarely a matrix moves it past the bound.

Run: python3 sealed_near.py

A coefficient is near if a shift of size at most 196 can make it fail. The near values are two short intervals of the
nonce's range and of each cell. The script checks at every frequency that the envelopes of the proof on exact tests
also bound these pieces, so that its Fourier lemma applies. The control takes near intervals ten times as long.
"""
from fractions import Fraction
from math import ceil, comb, log2

import numpy as np

Q, Y, CELL = 8380417, 2**20, 523776
NU = np.arange(1, Q // 2 + 1, dtype=np.float64)


def modulus(length):
    return np.minimum(length, abs(np.sin(np.pi * (length * NU % Q) / Q) / np.sin(np.pi * NU / Q)))


def fits(scale):
    psi_y = np.where(NU <= 2, 1 - NU**2 / 42, np.where(NU <= 14, 17 / 20, 12 / NU))
    psi_w = np.where(NU <= 10, 1 - 3 * NU**2 / 2000, np.where(NU <= 16384, 10.19 / NU + 0.00076, 33 / NU))
    cases = [(Y, 392, 393, psi_y), (CELL, 392, 393, psi_w), (CELL + 1, 393, 393, psi_w)]
    return all(np.all(modulus(n - scale * (a + b)) + modulus(scale * a) + modulus(scale * b) <= n * psi) for n, a, b, psi in cases)


def more_than(j):
    law = lambda n, p: [comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(j + 1)]
    a, b = law(1280, Fraction(785, Y)), law(1536, Fraction(16 * 785 + 1, Q))
    return 1 - sum(a[i] * b[k] for i in range(j + 1) for k in range(j + 1 - i))


print("the envelopes bound the near pieces:", "yes" if fits(1) else "no", "; control:", "seen" if not fits(10) else "not seen")
for j, eta in ((21, 2**-36.9), (28, 2.0**-58)):
    ideal = float(more_than(j))
    need = log2(2 * (eta - ideal))
    print(f"J = {j}: 2^{log2(ideal):.3f} for a uniform w; passing 2^{log2(eta):.1f} needs epsilon above 2^{need:.1f}, "
          f"which a uniform matrix has with chance under 2^{ceil(-395 - need)}")
print(f"challenges: 2^{log2(comb(256, 49)) + 49:.3f}")
