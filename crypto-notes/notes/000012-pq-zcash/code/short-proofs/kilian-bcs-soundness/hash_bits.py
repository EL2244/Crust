#!/usr/bin/env python3
"""Hash bits that each bound needs at the benchmark of Chiesa, Guan, Wang and Wu (ePrint 2026/2209):
time 2^60, length 2^30, PCP error 2^-42, total error 2^-40. An ideal hash of w bits binds with error
T^2/2^w in strict time T and T/2^(w/2) in expected time T."""

from math import ceil, log2

t, l, eps = 2.0**60, 2.0**30, 2.0**-40 - 2.0**-42
q, tv = 128, 2.0**30  # queries and time of a non-adaptive verifier
n = l / q  # tries at a challenge that queries the chosen position
print('error left for the commitment: 2^%.2f' % log2(eps))
for name, w in (
    ('expected time, l + 1 runs', 2 * log2((l + 1) * t / eps)),
    ('one rerun, time 2t + 2t_V with t_V = t', log2(l * (4 * t) ** 2 / eps**2)),
    ('one rerun, t includes verification', log2(l * (2 * t) ** 2 / eps**2)),
    ('two runs on bits (l/2), t includes verification', log2(l / 2 * (2 * t) ** 2 / eps**2)),
    ('random oracle', log2(t * t / eps)),
    ('one rerun, t_V = 2^30', log2(l * (2 * t + 2 * tv) ** 2 / eps**2)),
    ('aimed rerun, q = 128, t_V = 2^30, N = l/q', log2(q * (q + l / n) * (2 * t + (n + 2) * tv) ** 2 / eps**2)),
):
    print('%-50s %.2f, so %d' % (name, w, ceil(w)))
