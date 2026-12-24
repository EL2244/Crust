#!/usr/bin/env python3
"""Message sizes of the ticket (Section H).

For each ring degree D the script minimizes the entropy-coded message over the rows m, the rank k,
the rows of randomness nu, the bits of the modulus and the dropped bits j, under the hypotheses of
Theorems 6 and 7.  The commitment's Module-SIS instance must have BKZ block size at least 638, the
figure for ML-DSA-65.  The modulus is a prime just below 2^log_q.

B_r and B_u are those of Lemma 11, which bounds the rate p of resampled tickets.  A run that exceeds
S, S_f or B_z only aborts, and their constants (1.25, 3 and 1.04) are chosen by experiment.
The circuit is a chain of BLAKE3 calls and 256 gates that compare the last output with the statement.
"""

import os
import sys
from math import ceil, e, exp, log, log2, pi, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../shared"))
from lattice_size import ANCHOR, sis_block_l2, sis_rows

GATES_PER_CALL = 7 * 8 * 6 * 31  # rounds, quarter-rounds, additions, carries
RATE, TRIES = 1.6, 8  # the repetition rate M and the number J of masks
X = 143 * log(2)  # each tail of Lemma 11 is e^-X
ENTROPY = log2(sqrt(2 * pi * e))  # bits of a Gaussian coefficient, beyond log2 of its deviation


def tail_bound(mean, v, c):
    """mean + 2 sqrt(v X) + c X, the threshold in the proof of Lemma 11."""
    return mean + 2 * sqrt(v * X) + c * X


def block_size(k, columns, D, log_q, beta):
    """The block size, or None if it is below 638.  A closed formula filters first."""
    if sis_rows(2**log_q, beta) > 1.005 * k * D:
        return None
    b = sis_block_l2(k * D, columns * D, 2**log_q, beta) or float("inf")
    return b if b >= ANCHOR["sis"]["ML-DSA-65"] else None


def bounds(N, D, m, K, k, nu, log_q, j, s0):
    """(B_r, B_u, B_z, beta) for one shape, with s1 = s0 sqrt 2 and s2 = s1 S."""
    n = K * D / 4  # the most gates in a row
    S = 1.25 * sqrt(D / 4) * (sqrt(K) + sqrt(m))
    S_f = sqrt(n * (1 + 3 * sqrt(D / K)))
    vm = (S * S * N - N * N / (4 * m)) / (2 * log(RATE))  # varsigma^2; sum n_i^2 >= N^2 / m
    v1 = s0 * s0 / pi  # s1^2 / (2 pi)
    v2 = v1 * S * S  # s2^2 / (2 pi)
    v0 = (4**j / 12 + 1 / 6) * (1 + 2 ** (j + 1 - log_q))  # mean square of a coefficient of T_0
    t0 = k * K * D * v0 + 4 ** (j - 1) * sqrt(k * K * D * X / 2)
    B_r = sqrt(tail_bound(nu * K * D * v1 + t0, nu * K * D * v1 * v1 + 2 * v1 * t0, 2 * v1))
    B_u = sqrt(n * n / 4 + tail_bound(D * (m * vm + nu * v2), D * (m * vm * vm + nu * v2 * v2), 2 * max(vm, v2)))
    B_z = 1.04 * sqrt(D * (m * vm + nu * (v2 + v1 * n) + k * v0 * n))
    return B_r, B_u, B_z, B_z + B_u + S_f * sqrt(N + B_r * B_r)


def best(calls, D):
    N, witness = calls * GATES_PER_CALL + 256, calls * 256 + 256
    out, m0 = (float("inf"),), (4 * N / D) ** (1 / 3)
    for m in range(int(m0 / 2), int(2.5 * m0)):
        K = 4 * ceil(N / (m * D))
        n, S = K * D / 4, 1.25 * sqrt(D / 4) * (sqrt(K) + sqrt(m))
        vm = (S * S * N - N * N / (4 * m)) / (2 * log(RATE))
        floor = 2 * sqrt(D * m * vm)  # beta is at least this
        top = N - 256 + witness + m * m * D * (log2(vm) / 2 + ENTROPY)  # d and Z_m
        for k in range(1, 13):
            for log_q in range(20, 72):
                if floor > 2 ** (log_q - 1) or sis_rows(2**log_q, floor) > 1.005 * k * D:
                    continue
                for j in range(15, 4, -1):
                    T1 = k * K * D * (log_q - j)
                    if top + T1 + k * m * D * log_q > out[0]:
                        break
                    for nu in range(k + 1, 10 * k + 10):
                        s0 = max(6, 2 ** ((k * log_q + 400 / D) / nu))
                        if s0 > sqrt(2 ** (log_q - 1) / D) / 4:
                            continue
                        v1 = s0 * s0 / pi
                        wide = v1 * (S * S + n)
                        bits = (
                            top
                            + T1
                            + m
                            * D
                            * ((nu - k) * (log2(wide) / 2 + ENTROPY) + k * (log2(wide + 4**j / 12 * n) / 2 + ENTROPY))
                        )
                        if bits > out[0]:
                            break
                        B = bounds(N, D, m, K, k, nu, log_q, j, s0)
                        if max(B[3], 2 * B[2]) < 2 ** (log_q - 1) and block_size(k, m + nu, D, log_q, B[3]):
                            out = (bits, N, m, K, k, nu, log_q, j, s0, B)
                            break
    return out


for calls in (74, 2048):
    for D in (256, 512, 1024):
        bits, N, m, K, k, nu, log_q, j, s0, B = best(calls, D)
        eps = (K + TRIES * m) * (2**-143 + 3 * nu * D * exp(-pi * s0 * s0))
        p = (TRIES * m + 3) * exp(-X)
        T1, TU = k * K * D * (log_q - j) / 8, k * m * D * log_q / 8
        values = 4 * N + nu * K * D + TRIES * (m + nu) * m * D
        print(
            f"{calls} calls, N = {N}, D = {D}: message {bits / 8e6:.2f} MB, of which d {(N + calls * 256) / 8e6:.3f} MB"
        )
        print(f"  m, K, k, nu = {m}, {K}, {k}, {nu}; log Q = {log_q}, j = {j}, s0 = {s0:.1f}")
        print(
            "  log B_r, B_u, B_z, beta = %.2f, %.2f, %.2f, %.2f;" % tuple(map(log2, B)),
            f"block size {block_size(k, m + nu, D, log_q, B[3])}",
        )
        print(f"  log eps = {log2(eps):.1f}, log p = {log2(p):.1f}, log(4 eps + p) = {log2(4 * eps + p):.1f}")
        print(
            f"  Tkt: {values / N:.1f} integer coefficients per gate;",
            f"the handle hashes {(T1 + TRIES * TU) / 1e6:.2f} MB, and Check {(T1 + TU) / 1e6:.2f} MB",
            flush=True,
        )
print(f"all {TRIES} tries rejected with probability {(1 - 1 / RATE) ** TRIES:.1e}")
