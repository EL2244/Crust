#!/usr/bin/env python3
# python3 calc/gyre/moulin-tracked.py   (from code/)
# The computed figures of ideas/test-hidden/moulin-tracked.md, late-leaks.md, signs-on-lines.md, specs/moulin-tracked.md, proofs/moulin-tracked.md and proofs/group-key.md.
from fractions import Fraction as Fr
from math import ceil, comb, log2, sqrt, exp, log

q = 8380417
P = 240 * q * 2**13 + 1
lg = lambda x: log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x)

print("guessing the leaked set, bits")
for T, N in [(3, 5), (17, 25), (67, 100)]:
    print(f"  {T} of {N}: sets of size T - 1 {lg(comb(N, T - 1)):.1f}, all sets below T {lg(sum(comb(N, j) for j in range(T))):.1f}")

print("accept labels")
Qs, T = 97 * 2**58, 128
print(f"  log2 Q_s {lg(Qs):.2f}, log2 P^3 {3 * lg(P):.1f}, log2 P^5 {5 * lg(P):.1f}")
print(f"  3 Q_s/(P^3 - Q_s) = 2^{lg(Fr(3 * Qs, P**3 - Qs)):.1f}, Q_s (T + 2)/P^5 = 2^{lg(Fr(Qs * (T + 2), P**5)):.1f}, Q_s T^2 2^-213 = 2^{lg(Fr(Qs * T * T, 2**213)):.1f}")
print(f"  challenges 2^{lg(comb(256, 49) * 2**49):.2f}; a label share of five 6-byte values has {5 * 6} bytes")

print("the nonce theorem for blocks of 30, general form")
k0, k1 = 227 / 2**70, 495 / 2**69
print(f"  factor {exp(Qs * (k0 + k1) / 512):.4f}, added term 2^{lg(Fr(101 * Qs, 2**205)):.1f}, B at most {sqrt(0.1188 / 30 * 160 / 161):.5f}")

print("loss of the brackets with the key factor 1.064")
for bits in (128.0, 207.0):
    inner = (bits - log2(1.064)) * (1 - 1 / 512) - log2(1.06)
    inner = (inner - log2(exp(0.014))) * (1 - 1 / 8192)
    inner = (inner - log2(exp(0.09) * (1 + 2**-18.4))) * (1 - 1 / 512)
    print(f"  at an advantage of 2^-{bits:.0f}: {bits - inner:.2f} bits")
print(f"  strong reading: {log2(3.9):.2f} bits more on the second term")
print("  key generations 2^16, 2^20:", *(f"{2**k * log2(1 + 2**-18.4):.1f} bits" for k in (16, 20)))

print("bound B of each parameter set, from the caps")
var = 472433829120
for Tm, c0, c1 in [(16, 2.560e6, 3.88e11), (32, 3.281e6, 6.25e11), (64, 4.001e6, 9.22e11), (128, 6.251e6, 2.25e12)]:
    print(f"  up to {Tm}: {sqrt(4 * (49 * c0 + 2 * sqrt(1250 * c1)) / var):.7f}")

print("fair tests, by condition 3 of the signing layer: bounds 0.989 and 0.738")
U, J, Om, cell = 6 * var, 2**31, 3 * 2**42, 2**37
cU = ((exp(J / U) - 1) * U / J) ** 4 * (1 - exp(-J / U)) * U / J / (1 - exp(-Om / U))
for B, kept, join in [(0.03789, 72, 1), (0.04284, 60, 1), (0.04728, 60, 1), (0.05909, 30, 2)]:
    lo, hi = ceil(9 * B * U) + 4 * J, Om - ceil(16.8 * B * U)
    ends = [(a, min(a + join * cell, P)) for a in range(0, P, join * cell)]
    taken = lambda v: sum(lo <= (v - b + 1) % P <= (v - a) % P < hi for a, b in ends)
    least = min(taken(v) for a, b in ends for v in (lo + b - 2, hi + a))  # the count falls only where a cell leaves the window
    p0, mass = cU * (exp(-lo / U) - exp(-(lo + kept * join * cell) / U)), cU * exp(-lo / U)
    fair = least >= kept and p0 * exp(9 * B) <= 0.989 and mass < 0.738 - 2**-41 and lo - (Om - hi) + P > Om + 4 * J
    print(f"  B {B}: at least {least} cells admitted, {kept} kept; p0 at most {p0:.3f}, times e^(9B) {p0 * exp(9 * B):.3f}; mass {mass:.3f}; fair {fair}")

print("audits: spoiled attempts for each failed audit", 30 / 8)
print("one-time signature:", 64 + 67 * 32, "bytes")

print("signs on lines")
for name, Q, pts, dirs, H, G, C, a in [("18 directions", 193, 97, 18, 670400, 165, 1.040, 1680), ("35 directions", 139, 93, 35, 675840, 24, 1.037, 464)]:
    n = H // 2816
    squares = (pts * Q * Q + 2 * H + 2816 * n) / (2816 * n)
    products = (H + 2816 * n) / (2816 * n)
    print(f"  {name}: {n} nonces, {squares:.2f} squares and {products:.2f} products a coordinate, {pts * H / 1e6:.0f} million terms,"
          f" bound {log2(1 + G) / 2:.2f}, loss at 2^-128 over 2^60 attempts {log2(C) + 128 / a:.2f} bit")

print("elements for one random value and one opening, all parties")
for N in (25, 37):
    f = (N - 1) // 3
    T = 2 * f + 1
    dealt = (2 * f - 1) * N / (N - f)
    zero = f * N / (N - f)
    print(f"  N = {N}: bound {5 * f - 0.5:.1f}, crew {dealt + 4 * f + zero * f / T:.1f}, all parties {dealt + 2 * N * (N - 1) / T + zero * f / T:.1f},"
          f" coded copies {T / (f + 1):.2f}")
