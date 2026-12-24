"""The room for noise in ML-DSA-65's verifier, beside what published flooding and two-round proofs ask for.

Run: python3 room.py
It prints the numbers of ideas/published/published-own-verifier.md, its Figure 1 and proofs/room-for-two-rounds.md.
A deviation is a standard deviation. So is a width in parts 1 and 2. In parts 3 and 4 a width s belongs to exp(-pi x^2 / s^2), so its deviation is s / sqrt(2 pi).
"""
from math import ceil, comb, erf, log, log2, pi, sqrt

Q, N, K, L, TAU, GAMMA1, BETA = 8380417, 256, 6, 5, 49, 2**19, 196  # FIPS 204, Table 1
BOUND = GAMMA1 - BETA
ROOT = sqrt(2 * pi)


def passes(dev):
    """log2 of the chance that all coefficients of a Gaussian z of this deviation lie under the verifier's bound."""
    return L * N * log2(erf(BOUND / (dev * sqrt(2))))


def control(name, ours, printed, slack):
    print(f"  control, {name}: ours {ours:.2f}, printed {printed}")
    assert abs(ours - printed) <= slack, name


print("1. ML-DSA-65")
low, high = 1e4, 1e6
for _ in range(60):
    mid = (low + high) / 2
    low, high = (mid, high) if passes(mid) > log2(0.99) else (low, mid)
ROOM = low
print(f"  modulus 2^{log2(Q):.1f}, bound on z {BOUND} = 2^{log2(BOUND):.1f}, largest key term {BETA} = 2^{log2(BETA):.1f}")
print(f"  z passes with chance 0.99 up to the deviation {ROOM:,.0f} = 2^{log2(ROOM):.1f}")
POSTERIOR, PRIOR = 7.2, 64  # ideas/test-skipped/flooding.md: a posterior width at which the key is priced level with ML-DSA-65, and the width at which it is drawn
count = ROOM**2 * (1 / POSTERIOR**2 - 1 / PRIOR**2) / TAU
print(f"  key term {log2(POSTERIOR) + log2(TAU) / 2:.1f} bits (posterior width {POSTERIOR}, weight {TAU}),"
      f" left for signatures and signers {log2(count) / 2:.1f} bits, or {count / 1e6:.1f} million responses")

print("2. Threshold Raccoon (ePrint 2024/184, Table 2, section 8.2 and Lemma B.2)")
for level, log_qs, weight in ((128, 60, 19), (192, 64, 31)):
    n, signers, key, summed = 512, 1024, 2.0**20, 2.0**42
    hints = 2.0**log_qs * weight * (1 + n * (level + 1 + 2 * log2(n)) / 2 ** (log_qs / 2))
    posterior = 1 / sqrt(2 * (1 / key**2 + hints * signers / summed**2))
    term = log2(posterior) + log2(2 * weight) / 2  # Kim et al.'s lemma, as the paper uses it; the sharper form of section 1 makes this term about half a bit smaller
    print(f"  {level} bits: posterior width 2^{log2(posterior):.1f}, key term {term:.1f} bits, signatures {log_qs / 2:.0f} bits,"
          f" signers {log2(signers) / 2:.0f} bits, sum {term + log_qs / 2 + log2(signers) / 2:.1f}, modulus 49 bits")

print("3. Zhu and Tessaro's rule (Zhu's thesis, Figure 13.2 and section 13.2.2)")


def weights(n, kappa):
    return ceil(2 * kappa / log2(2 * n))


def challenge_weight(n, kappa):
    return next((b for b in range(1, n + 1) if 2**b * comb(n, b) >= 2 ** (2 * kappa)), None)


def summed_deviation(planted, weight, signatures, signers, nonces, n=N, m=K + L):
    key = 2 * planted * sqrt(m * n)
    nonce = key * weight * sqrt(8 * n * signatures)
    return key / ROOT, nonce / ROOT, nonce / ROOT * sqrt(signers * nonces)


control("weights at degree 512 (Figure 13.5)", weights(512, 128), 26, 0)
key, nonce, _ = summed_deviation(1, 64, 2**60, 1, 1, n=512)  # the key width 2^10.6 and the challenge weight 64 are inputs from the figure
control("log2 of the nonce width at 2^60 signatures (Figure 13.5)", 10.6 + log2(nonce / key), 52.6, 0.05)
for name, planted, weight, kappa in (("favourable inputs", 1, TAU, 128), ("the rule's own challenge weight", 1, challenge_weight(N, 128), 128),
                                     ("nonces for 192 bits", 1, TAU, 192), ("planted vector bounded by 4", 4, TAU, 128)):
    nonces = weights(N, kappa) + 1
    key, nonce, total = summed_deviation(planted, weight, 1, 2, nonces)
    print(f"  {name}: weight {weight}, {nonces} nonces, deviation of the key {key:.0f}, of one nonce {nonce:,.0f},"
          f" of the sum {total:,.0f} = 2^{log2(total):.1f}, {total / ROOM:.1f} times the room, z passes with chance 2^{passes(total):.0f}")

print("4. Ringtail's rule (ePrint 2024/1113, Theorem 2.8, section 3.3 and Table 2)")


def form(log_b, digits, m, n):
    """log2 of sqrt(2b) (2b + 1) (sqrt(n m (2 + k)) + sqrt(2 n m)): how the width of the weights grows with radix b, k digits, m rows and degree n.

    The first factors are those of sigma_g in Theorem 2.8, the last is Bai and Yin's estimate of the trapdoor's largest singular value (section 3.3)."""
    b = 2.0**log_b
    return log2(sqrt(2 * b) * (2 * b + 1) * (sqrt(n * m * (2 + digits)) + sqrt(2 * n * m)))


def wide_nonce(log_weights, n, level, weight, log_queries, c):
    """log2 of the wide nonce's width, by the two Hint-LWE instances of section 3.3: one hides the weights' part, B_u = s_u^2 2n (n log 2 + level), one the challenges', B_c = weight^2 Q_u."""
    first = log_weights + log2(2 * n * (n * log(2) + level)) / 2
    second = log2(weight) + log_queries / 2
    return max(first, second) + c


ROWS = ((256, 48, 8, 48, 27.2), (512, 46, 6, 42, 23.5), (512, 48, 8, 48, 27.8))  # degree, bits of q, rows, columns, log2 of the width
gaps = [width - form(bits / (cols // m - 2), cols // m - 2, m, n) for n, bits, m, cols, width in ROWS]
constant = gaps[0]
print(f"  the constant of the rule, fitted to the first row of Table 2: 2^{constant:.2f}")
for n, bits, m, cols, width in ROWS[1:]:
    control(f"log2 of the weights' width at degree {n} and {cols} columns", constant + form(bits / (cols // m - 2), cols // m - 2, m, n), width, 0.15)
wrong = [gap + (bits / (cols // m - 2) + 1) / 2 for gap, (n, bits, m, cols, width) in zip(gaps, ROWS)]
print(f"  a wrong form, with no factor sqrt(2b), misses the second row by {abs(wrong[0] - wrong[1]):.2f} bits, so the control can fail")
assert abs(wrong[0] - wrong[1]) > 0.15
WIDE = ((128, 23, 37.3), (192, 31, 36.4), (256, 44, 38.6))  # level, challenge weight, log2 of the wide nonce's width (Table 2)
c_wide = WIDE[0][2] - wide_nonce(ROWS[0][4], ROWS[0][0], 128, 1, 0, 0)
print(f"  the constant of the wide nonce's rule, fitted to the first row of Table 2: 2^{c_wide:.2f}")
for (n, bits, m, cols, width), (level, weight, wide) in zip(ROWS[1:], WIDE[1:]):
    control(f"log2 of the wide nonce's width at {level} bits", wide_nonce(width, n, level, weight, 60, c_wide), wide, 0.35)
COLUMN = 6.1 / ROOT  # the narrowest columns of Table 2
for b in (2, 3, 4, 16):
    digits = ceil(log2(Q) / log2(b))
    cols = 2 * K + K * digits
    weight = 2 ** (constant + form(log2(b), digits, K, N)) / ROOT
    part = weight * COLUMN * sqrt(N * cols)
    wide = [2 ** wide_nonce(log2(weight * ROOT), N, level, TAU, 0, c_wide) / ROOT for level in (128, 192)]
    print(f"  radix {b}: {cols} narrow columns and a wide one, {(cols + 1) * K * N * 23 // 8:,} B, deviation of a weight {weight:,.0f},"
          f" of the columns' part of one response {part:,.0f} = 2^{log2(part):.1f}, {part / ROOM:.1f} times the room;"
          f" wide nonce for one signature 2^{log2(wide[0]):.1f}, {wide[0] / ROOM:.1f} times the room (2^{log2(wide[1]):.1f} at 192 bits)")

print("5. Bits that weights carry")
weighted = ceil(128 / log2(2 * N))
print(f"  nonces for 128 bits of binding by signed monomials (ePrint 2024/496, Table 1): {weighted + 1}, one of weight 1 and {weighted} of {log2(2 * N):.0f} bits each, {weighted * log2(2 * N):.0f} bits")
target = K * N * log2(Q)
print(f"  a target has {target:,.0f} bits, a signed monomial carries {log2(2 * N):.0f}, so {ceil(target / log2(2 * N)):,} monomials reach every target")
