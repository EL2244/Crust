#!/usr/bin/env python3
"""Single terms of the bounds at the sizes that the page names. The output is in term_sizes.out."""

from math import ceil, log2


def core(block):
    """log2 of the classical core-SVP cost of a block size."""
    return 0.292 * block


def strict(runs, T, W):
    """log2 of 2 sqrt(runs T / W), the bound for a solver in expected time if t / W holds for strict time t."""
    return 1 + (log2(runs) + T - W) / 2


print('Theorem 8: t_0 / W is 2^%d at t_0 = 2^146, W = 2^186' % (146 - 186))

# One closed step, 120 runs. Through the modulus switch the success falls by 3, and expected time grows by 3/2.
# For strict time the solver is cut off before the switch, so only the factor 3 enters, under the root.
print(
    'plain node, block size 800: strict time 2^%.1f at T = 1, 2^%.1f at T = 2^64; expected time 2^%.1f'
    % (strict(120, 0, core(800)), strict(120, 64, core(800)), log2(120) + 64 - core(800))
)
print(
    'plain node, block size 425 through the switch, T = 2^64: strict time 2^%.1f, expected time 2^%.1f'
    % (strict(3 * 120, 64, core(425)), log2(4.5 * 120) + 64 - core(425))
)
# One hiding step, 99 runs.
print('hiding node, block size 782: strict time 2^%.1f at T = 2^64' % strict(99, 64, core(782)))
print(
    'hiding node, block size 462 through the switch: log2 W %.1f; bound 1 at log2 T %.1f (expected), %.1f (strict)'
    % (core(462), core(462) - log2(4.5 * 99), core(462) - log2(4 * 3 * 99))
)

Q = 64
print('Theorem 22, m = Q = 2^64:', ', '.join('E 2^%d at l = %d' % (3 + Q + (64 - l) / 2, l) for l in (512, 256)))
print('256-bit PRF key, Q = 2^64: bound 2^%d, key search of order 2^%d' % (2 + Q - 128, 2 * Q - 256))
print('Theorem K3, n L = Q = 2^64:', ', '.join('E 2^%d at u = %d' % (2 + Q + (64 - u) / 2, u) for u in (256, 512)))

# Theorem 27 at V = 2^51, N = 2^30.
V, N = 51, 30
print('Theorem 27, 1 / (a V N^2):', ', '.join('2^%.0f at a = %d' % (-V - 2 * N - log2(a), a) for a in (1, 2, 4095)))
print('a V N^2 T^2 / 2^257 reaches 1/2 at log2 T %.0f for a = 2' % ((257 - 1 - 1 - V - 2 * N) / 2))

# The locator of locator_size.out: rank 4, degree 256, q = 31659, 1,568 bytes.
k, d, q, size = 4, 256, 31659, 1568
print(
    'locator: key %d bytes, %d ring products, %d range checks, %d roundings, %d calls of TurboSHAKE256, %d of BLAKE3'
    % (
        (k + 1) * k * d * ceil(log2(q)) // 8,
        (k + 1) * k,
        (2 * k + 1) * d,
        (k + 1) * d,
        ceil(size / 136),
        ceil(size / 64),
    )
)
