#!/usr/bin/env python3
"""Closing data for late binding from a hash (Section D). Lower bounds are rounded down."""
from itertools import count
from math import ceil, comb, e, log2
from pathlib import Path

SIZES = (2, 16, 2048)  # commitments in a bundle
ROWS = [(128, 134, 256), (128, 300, 512)]  # lambda, q, z/n
ROWS += [(128, 2**k, 2 ** (k + 1)) for k in (12, 16, 20, 22, 24)]
ROWS += [(lam, q, r) for lam in (192, 256) for q, r in ((600, 1024), (2**22, 2**23))]


def corollary(lam, q, z, n):
    """The best bound on s, in bits, with its c and m. Here 2^-t = 2(n - c)/n."""
    bounds = []
    for c in range((n + 1) // 2, n):
        k = 2 * (n - c)
        if q * z * n**3 > 2 ** (lam - 21) * k**3:
            continue
        m = next(j for j in count() if q ** (j + 1) * z * n**2 > 2 ** (lam - 7) * k**2)
        M = (c + 1) * (m + 1)
        each = lam - 6 - log2(n / k) - log2(q + lam) - log2(e * z / M)
        bounds.append((M * each - n - 5, c, m))
    return max(bounds)


def opened_points(lam, q, z):
    """The least o that satisfies the last inequality of Theorem 3a."""
    need = 2 ** (lam - 3) // z - 1600 * q - 1
    return next(o for o in range(q + 1) if sum(comb(q, j) for j in range(o + 1)) >= need)


def grinding_tail(x, bits):
    """The probability that two searches, which end with probability 2^-bits a call, take more than x calls."""
    p, r = (2.0**-g for g in bits)
    return (p * (1 - r) ** x - r * (1 - p) ** x) / (p - r)


print("Corollary: bytes per commitment, with the best (c, m)")
print("lambda         q       z/n" + "".join(f"{f'n = {n}':>18}" for n in SIZES))
for lam, q, r in ROWS:
    cells = ""
    for n in SIZES:
        s, c, m = corollary(lam, q, r * n, n)
        cells += f"{f'{int(s // (8 * n))} ({c}, {m})':>18}"
    print(f"{lam:6}{q:10}{r:10}{cells}")

slack = 1 / 2 - 1 / 64 - 1 / (2 * e) - 1 / 20 - 1 / 4, 31 / 128 - 1 / 128 - 1 / (4 * e) - 1 / 64 - 1 / 8
print(f"\nRoom left in the proofs: 2^{log2(slack[0]):.1f} in Theorem 3a, chi 2^{log2(slack[1]):.1f} in the corollary")
print(f"\nTheorem 3a at lambda = 128, q = 300, z = 1024: {opened_points(128, 300, 1024)} opened points")

lam, field_bits = 128, 64
D = next(d for d in count(1) if comb(2 * d, d) >= 2 ** (lam + 2))
closing = D * (lam + field_bits)
ratios = ", ".join(f"{(2 * D + n * closing) / corollary(lam, 2 * D, 256 * n, n)[0]:.1f}" for n in SIZES)
print(f"\nProposition 2 at lambda = {lam}, over a {field_bits}-bit field: D = {D}, q = {2 * D}")
print(f"  commitment: {ceil(2 * D * (lam + 2) / 8)} bytes")
print(f"  closing data: {closing // 8} bytes per commitment and {ceil(2 * D / 8)} per bundle")
print(f"  closing data, all of it, over the lower bound: {ratios}")

wide = next(d for d in count(1) if comb(2 * d, d) >= 2 ** (2 * lam + 2))
bounds = ", ".join(f"{int(corollary(lam, 2 * wide, 3 * n * wide + 2, n)[0] // (8 * n))} at n = {n}" for n in SIZES)
print(f"\nProposition 2 at lambda = {2 * lam}: D = {wide}, q = {2 * wide}")
print(f"  commitment: {ceil(2 * wide * (2 * lam + 2) / 8)} bytes")
print(f"  closing data: {wide * (2 * lam + field_bits) // 8} bytes per commitment")
print(f"  the lower bound at lambda = {lam}, with z = 3nD + 2, bytes per commitment: {bounds}")

GRINDING = (18, 19)  # bits, in the two levels of the main shape
fixed = int(Path(__file__).with_name("prover_calls.out").read_text().split()[-1])
mean = fixed + sum(2**g for g in GRINDING)
print(f"\nThe BLAKE3 wallet proof: {fixed} calls and {mean - fixed} for grinding on average, {mean} in all")
print("  a prover that stops at q calls, with completeness error 1/64 for the bundle, and z/n = 2q")
for n in SIZES:
    q = next(q for q in count(0, 10**5) if q > fixed and n * grinding_tail(q - fixed, GRINDING) <= 1 / 64)
    print(f"  n = {n:4}: q = {q / 10**6:.1f} million, {int(corollary(lam, q, 2 * q * n, n)[0] // (8 * n))} bytes")
