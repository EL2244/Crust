#!/usr/bin/env python3
"""The terms of Theorem 5 summed over key sets, salts and wallets (Section 5, Appendix A), and the room for noise
in the example of Theorem 10.  Logarithms are to base 2."""

from math import erfc, log2, sqrt

WINDOW, EPOCH, DAY = 512, 4096, 1152  # blocks
eps, svp, reduction, levels = -124, 113, 60, 7  # Section 2, box_parameters.out, Section 2, Section 4

print('kappa at %d levels, terms linear in the queries: %.1f' % (levels, log2(levels + 2) - 121))
print('square roots of Lemma 7 reach 1 at %.1f queries' % ((256 - 2) / 3))
print('Q^2 2^-121 reaches 1 at %.1f queries' % (121 / 2))
print('16 k eps for k = 4, 8: %d, %d' % tuple(log2(16 * k) + eps for k in (4, 8)))

# As in costs/fixed.py: two key sets a window, one an epoch tree, and 1 + 1/8 a send, with a tree in 64 blocks of an
# epoch.
small, trees = 2 * DAY / WINDOW + 1 + 1 / 8, DAY / EPOCH + 64 / EPOCH
print('key sets a day: %.1f' % (small + trees))
for k in 4, 8:
    f = log2(365 * 2 * (4 * small + k * trees))
    print(
        'trees at k = %d: 2 k Q_K in a year %.1f; term in eps %.1f; KD term at the start %.1f, 1 at time %.1f, '
        'for 10^6 wallets %.1f, if only its square grows %.1f'
        % (k, f, f + 3 + eps, f + reduction - svp, svp - f, svp - f - log2(1e6), svp - 2 * f)
    )
print('a sampler cut at 16 deviations: %.1f; 2^21 draws at 2^-180: %d' % (log2(erfc(16 / sqrt(2))), 21 - 180))

send = 116 * 128 * 105 * 2.0**-44
tips = 365 * DAY // 8
year = 116 * 128 * (365 * DAY / WINDOW + tips * 9 / 8) * 2.0**-44
print('prints: 1 after %.2g sends; 365 sends %.1f, 1 at %d wallets' % (1 / send, log2(365 * send), 1 / (365 * send)))
print('prints, all %d tips and all windows of a year: %.1f, 1 at %d wallets' % (tips, log2(year), 1 / year))

B, n, p = 32, 2048, 257
room = 2 ** (-2.25) / sqrt(2)
norm = room * 2**24 / sqrt(B / 12)
digit = sqrt((256**2 - 1) / 12)
print(
    'ring-unit example: room %.4f; p times a row norm below %.1f; norm %.0f at p = 257; '
    'five byte digits of deviation %.1f give %.0f' % (room, log2(norm), norm / p, digit, digit * sqrt(5 * n))
)
