#!/usr/bin/env python3
"""Numbers on the limits of aggregates (proofs/aggregate-limits.md, ideas/aggregate/obstacles.md).

Run: python3 aggregates.py

Each line prints one labelled number. Inputs are ML-DSA-65's parameters (FIPS 204, Table 1)
or design parameters. The model of the low bits of c t0 assumes independent uniform coefficients of t0,
as the heuristic analysis of FIPS 204's hint does.
"""
import math
import numpy as np

Q, D, TAU, ETA = 8380417, 13, 49, 4
G1, G2, BETA, OMEGA = 2**19, (Q - 1) // 32, TAU * ETA, 55
SIG = 3309                      # bytes of an ML-DSA-65 signature (FIPS 204, Table 2)
W1_BYTES = 768                  # w1Encode of w1: 1,536 coefficients of 4 bits


def say(label, value, unit=""):
    print(f"{label}: {value}{(' ' + unit) if unit else ''}")


# 1. Aggregates from which every signature can be recovered.
m0 = 2 * (G1 - BETA) - 1                      # values of one coefficient of z
w0 = 2 * (G2 - BETA) - 1                      # residues of one low part that pass the second test
p_h = 0.0629                                  # share that passes the limit on hints (proofs/lower-bounds/aggregate.md, proof of Theorem 2)
log_z = 1280 * math.log2(m0) + 1536 * math.log2(16 * w0 / Q) + math.log2(p_h)
say(f"recoverable, log2 Z with p_h {p_h} (proved)", f"{log_z:.1f}", "bits")
say("recoverable, bytes a signer (proved)", f"{log_z / 8:.1f}")
gap = 1280 * math.log2(m0) - log_z
say("recoverable, log2(m0^1280 / Z), proved", f"{gap:.2f}", "bits")

# 2. Recoding a signature with no proof: send c in place of c~, and code the hint.
log_c = math.log2(math.comb(256, TAU)) + TAU
say("challenge polynomials, log2 of their number", f"{log_c:.2f}", "bits")
say("bytes for c", math.ceil(log_c / 8))
say("bytes for z", 1280 * 20 // 8)
# The hint given w' = A z - c t1 2^d: a coefficient's hint is 1 when r0 + e leaves the cell of width 2 gamma2,
# where r0 is uniform on the accepted low parts and e = (c t0)_j is a sum of 49 coefficients of t0.
one = np.ones(2**12 * 2, dtype=np.float64) / 2**13        # t0 coefficient uniform on (-2^12, 2^12]
dist = np.array([1.0])
base, k = one, TAU
while k:                                                  # 49-fold convolution by doubling
    if k & 1:
        dist = np.convolve(dist, base) if dist.size * base.size < 4e6 else np.real(np.fft.irfft(np.fft.rfft(dist, dist.size + base.size) * np.fft.rfft(base, dist.size + base.size), dist.size + base.size))[: dist.size + base.size - 1]
    k >>= 1
    if k:
        n = 2 * base.size - 1
        base = np.real(np.fft.irfft(np.fft.rfft(base, n + 1) ** 2, n + 1))[:n]
dist = np.clip(dist, 0, None)
dist /= dist.sum()
e_lo = -TAU * (2**12 - 1)                                 # least value of e
B = G2 - BETA - 1                                         # |r0| <= B
r0 = np.ones(2 * B + 1) / (2 * B + 1)
n = r0.size + dist.size - 1
x = np.real(np.fft.irfft(np.fft.rfft(r0, n + 1) * np.fft.rfft(dist, n + 1), n + 1))[:n]
x = np.clip(x, 0, None)
xs = np.arange(n) + (-B + e_lo)                           # value of r0 + e
inside = (xs > -G2) & (xs <= G2)
p0 = np.zeros(2 * G2)
p1 = np.zeros(2 * G2)
np.add.at(p0, xs[inside] + G2 - 1, x[inside])
out = ~inside
np.add.at(p1, ((xs[out] + G2 - 1) % (2 * G2)), x[out])
tot = p0 + p1
mask = tot > 0
q1 = np.where(mask, p1 / np.where(mask, tot, 1), 0)
h2 = np.where((q1 > 0) & (q1 < 1), -q1 * np.log2(np.where(q1 > 0, q1, 1)) - (1 - q1) * np.log2(np.where(q1 < 1, 1 - q1, 1)), 0)
h_bits = 1536 * float((tot * h2).sum())
say("hint given w', sum of the coefficients' entropies", f"{h_bits:.0f}", "bits")
say("mean hint weight", f"{1536 * p1.sum():.2f}")
say("recoded honest signature", f"{math.ceil(log_c / 8) + 3200 + math.ceil(h_bits / 8)}", "bytes")
say("recoded, t0 registered (hint computed by the verifier)", f"{math.ceil(log_c / 8) + 3200}", "bytes")

# 3. Proof-free linear sums over independent keys (Theorem 3): fewest lost columns.
def least_delta(n_sig, b=128, m=1, target=128):
    cols = 1280 * n_sig
    for delta in range(1, 10**5):
        lg = math.lgamma(cols + 1) - math.lgamma(delta + 1) - math.lgamma(cols - delta + 1)
        if b + lg / math.log(2) - m * delta * math.log2(Q) <= -target:
            return delta
say("rank theorem at 67 signers, 2^128 matrices, error 2^-128: columns that may fall, at most", least_delta(67) - 1)
say("the same, columns in all", 1280 * 67)
for rows in (1150, 1536):
    slots = math.ceil(rows / 6)
    cols = 5 * min(slots, 256)
    say(f"signer checked on {rows} equations: bytes a signer at least", f"{(cols * math.log2(m0) - gap) / 8:.0f}")

# 4. Half-aggregates send the high bits of each commitment.
say("signature over the high bits", f"{SIG / W1_BYTES:.2f}")
