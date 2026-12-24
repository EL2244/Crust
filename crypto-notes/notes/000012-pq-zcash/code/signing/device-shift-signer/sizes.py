"""Sizes, norm bounds and the terms for seeding and for a retry."""

from fractions import Fraction
from math import comb, log2

q, k, l, n, tau, beta = 8380417, 8, 7, 256, 60, 120
gamma1, gamma2, g, B, zeta = 2**19, (q - 1) // 32, 2**18, 4096, 769537

key, digest = k * n * 10 // 8, 64  # t1 without the matrix seed; the challenge digest
print("key and signature, bytes")
for omega in (75, 120, 144):
    print(f"omega {omega}: {key + digest + l * n * 20 // 8 + omega + k}")
print(f"hints as a bitmap: {key + digest + l * n * 20 // 8 + k * n // 8}")
print(f"C87S: {key + digest + l * n * 19 // 8 + 113 + l + 120 + k}")
print(f"ML-DSA-87, with its 32-byte seed: {32 + key + digest + l * n * 20 // 8 + 75 + k}")

print(f"\nlimit zeta - beta: {zeta - beta}")
print(f"largest honest |z'|: {g - beta - 1 + tau * B}")
for name, Z, U in [("C87N", 507783, 392960), ("C87S", 393215, 392960), ("standard", gamma1 - beta - 1, 2 * gamma2 + 1)]:
    print(f"{name}: |x1| <= {Z + tau * B}, |x2| <= {U + 6144 * tau}")
print(f"|ce| <= {tau * 4096}, gamma2 = {gamma2}")

print("\nbase-2 logarithms")
for views in (0, 64):
    print(f"seeding, 2^128 queries, 2^{views} views: {log2(24) + 128 + views / 2 - 256:.1f}")
refusal = -39.2  # C87S, from refusals.out
print(f"one retry, C87S: refusal {2 * refusal:.1f}, distance {log2(2**-140.8 + 2 * 2**refusal):.1f}")
short = sum(comb(544, a) * Fraction(15, 16) ** a * Fraction(1, 16) ** (544 - a) for a in range(256)) * (k + l)
print(
    f"two blocks do not suffice for some polynomial of the secret: {log2(short.numerator) - log2(short.denominator):.0f}"
)
