#!/usr/bin/env python3
"""Recomputes the sizes, probabilities and cycle counts of Appendix D."""
import hashlib
from fractions import Fraction
from math import comb, e, log2

p = 2**254 + 45560315531419706090280762371685220353
q, K, L, TAU, BETA, OMEGA = 8380417, 8, 7, 60, 120, 75
GAMMA1, GAMMA2 = 2**19, (q - 1) // 32
B = GAMMA1 - BETA - 1


def lg(x):
    """log2 of a positive Fraction, however small."""
    x = Fraction(x)
    return log2(x.numerator) - log2(x.denominator)


print('Lemma NW')
D = 256 * L * (q // 2) * B + 2**31 + 2**27 * q + 32 * GAMMA2
print(f'  log2 of a coefficient of D_i: {log2(D):.2f}; of the packed sum: {log2(D * sum(2**(54 * i) for i in range(4))):.1f}')
print(f'  five rows need {log2(D) + 4 * (log2(D) + 1) + 1:.1f} bits')


def expand_a(rho):
    """FIPS 204 ExpandA, then the inverse NTT: the matrix with centered coefficients."""
    zetas = [pow(1753, int(f'{i:08b}'[::-1], 2), q) for i in range(256)]
    rows = []
    for r in range(K):
        row = []
        for s in range(L):
            out = hashlib.shake_128(rho + bytes([s, r])).digest(1008)
            w = [z for i in range(0, 1008, 3) if (z := int.from_bytes(out[i:i + 3], 'little') & 0x7fffff) < q][:256]
            m, length = 256, 1
            while length < 256:
                for start in range(0, 256, 2 * length):
                    m -= 1
                    for j in range(start, start + length):
                        t, u = w[j], w[j + length]
                        w[j], w[j + length] = (t + u) % q, (q - zetas[m]) * (t - u) % q
                length *= 2
            row += [(x * 8347681 + q // 2) % q - q // 2 for x in w]
        rows.append(row)
    return rows


# A coefficient of Az is a signed sum over one row of A. Given the test on z, the coefficients of z are independent
# and uniform on [-B, B]. The quotient reaches 2^27 only if that sum reaches 2^27 q less the other terms of (D1).
A = expand_a(hashlib.shake_256(b'PQ node: shared rho, ML-DSA-87').digest(32))
reach = (2**27 - 1) * q - 2**13 * TAU * 1023 - 32 * GAMMA2
exponents = [reach**2 / (2 * B * B * sum(a * a for a in row)) * log2(e) for row in A]
per_attempt = log2(sum(2 * 256 * 2**(300 - x) for x in exponents)) - 300
print('A quotient of 2^27 or more, by Hoeffding for the matrix of mldsa.h')
print(f'  log2 probability for one attempt that passes the test on z: {per_attempt:.1f}')
print(f'  over 4,096 attempts, more than either signer makes: {per_attempt + 12:.1f}')

print('Lemma UC')
C = comb(256, TAU)
Qp = p // (4 * C)
print(f"  log2 C = {log2(C):.2f}, log2 Q' = {log2(Qp):.2f}, log2 Pr[no challenge] = {lg(1 - Fraction(4 * Qp * C * 2**254, p * p)):.1f}")

# n counts the ones before the 1,024th zero, or all the ones if 4,096 bits hold fewer zeros.
law = {n: Fraction(comb(n + 1023, n), 2**(n + 1024)) for n in range(3073)}
more = 1 - sum(law.values())
print('The limit on attempts')
print(f'  log2 Pr[n < 256] = {lg(sum(law[n] for n in range(256))):.1f}, log2 Pr[n > 3072] = {lg(more):.1f}')
abort = Fraction(3, 4)
print(f'  log2 Pr[give up] at abort probability 3/4: {lg(sum(w * abort**max(256, n) for n, w in law.items()) + more * abort**3073):.1f}')
print(f'  zeta = {max(GAMMA1 - BETA, 2 * GAMMA2 + 1 + 2**12 * TAU)}, 2^12 tau = {2**12 * TAU}, gamma2 = {GAMMA2}')

# Theorems 3 and 2 of Barbosa et al. (ePrint 2023/246) at abort probability 1/2, with (delta, epsilon) of their Figure 8.
qs, qh = 2**74, 2**256 + 2**64
classical = (4 * qs * (qh + 1) + 2 * qs * (qs + 1)) * Fraction(1, 2**1584) + Fraction(1, 2**1268)
terms = [log2(4 * qs) - 832 + log2(qh + 1 + 2 * qs) / 2, log2(2 * (qh + 1)) + (log2(2 * qs) - 1664) / 2, -540]
quantum = max(terms) + log2(sum(2**(x - max(terms)) for x in terms))
print(f'Lemma SO at 2^64 signatures and 2^256 queries\n  log2 of their loss: {lg(classical):.1f} classical, {quantum:.1f} quantum; log2 L = {64 - 361}')

print('Standard variant')
# state[t] = probability that t positions have been accepted after the bytes read so far
state = [Fraction(1)] + TAU * [Fraction(0)]
for _ in range(128):
    new = [Fraction(0)] * (TAU + 1)
    new[TAU] = state[TAU]
    for t in range(TAU):
        ok = Fraction(197 + t, 256)
        new[t + 1] += state[t] * ok
        new[t] += state[t] * (1 - ok)
    state = new
short = 1 - state[TAU]
print(f'  log2 Pr[128 bytes do not suffice]: {lg(short):.1f} for one block, {lg(2 * short):.1f} for two')
print(f'  log2 Pr[g >= 2^254] = {lg(Fraction(p - 2**254, p)):.1f}')

print('Device: millions of cycles at 250 and 500 cycles per product')
PRODUCTS = 8 * (5 * 3 + 25) + 56 * (3 + 9) + 16  # full rounds, sparse partial rounds, one 4 x 4 matrix
print(f'  products per Poseidon permutation: {PRODUCTS}')
# Permutation counts are those of device_costs.out. The third entry is the rest of the work, in millions of cycles
# emulated for ML-DSA-87 with the matrix in flash (row "shared" of run.out and totals.out in shared/mldsa-signer):
# a key and a signature; a key and one accepted attempt; and the totals with the accepted attempt or all repeated.
KEY, SIGN, ATTEMPT = 1.2, 7.1, 12.9 - 9.9 - 0.1
for name, n, rest in [('approval, Poseidon variant', 73, (KEY + SIGN,) * 2), ('self-test', 21 + 9, (KEY + ATTEMPT,) * 2),
                      ('approval, standard variant', 40, (12.9, 18.2)), ('hashing a matrix', -(-K * L * 256 // 11 // 4), (0, 0))]:
    lo, hi = n * PRODUCTS * 250 / 1e6, n * PRODUCTS * 500 / 1e6
    print(f'  {name}: {n} permutations, {lo:.0f} to {hi:.0f}; in all {lo + rest[0]:.0f} to {hi + rest[1]:.0f}')
