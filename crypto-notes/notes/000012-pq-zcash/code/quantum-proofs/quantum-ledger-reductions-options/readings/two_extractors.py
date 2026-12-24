#!/usr/bin/env python3
# Section S10: the term delta_R + (N/j) Col^x of Theorem S10.1 for a random function, on the base set with N = 2^38.
# A superposed step counts as eight calls, as in Section 8 of the main page, and a classical step as one.
# All figures are log2.
from math import log2, pi

N = 2.0**38
columns, grinding = 2**16, 19
t_K = pi / 2 * 2.0**128


def stages(T0, Q0, j, delta):
    "Superposed calls first (the main line, the run with its readers, and j searches), then the classical replays"
    replays = (columns + 1) * 2.0**-grinding * Q0 / delta
    return 8 * (2 * T0 + j * (t_K + 5 * T0)), replays * T0


def all_superposed(T0, Q0, j, delta, width):
    "Hash bound Y on all calls"
    t, c = stages(T0, Q0, j, delta)
    return delta + N / j * 4 / 3 * (t + c) ** 3 * 2.0 ** (-8 * width)


def mixed(T0, Q0, width, delta=2.0**-10):
    "N Col^x at j = 1, with the replays valued as classical"
    t, c = stages(T0, Q0, 1, delta)
    return N * (144 * t**3 + 36 * c * (t + c)) * 2.0 ** (-8 * width)


T0, Q0 = 2.0**70, 2.0**60.5
grid = ((j, d) for j in range(1, 200) for d in range(400, 1600))
best, j, d = min((all_superposed(T0, Q0, j, 2 ** (-d / 100), 57), j, d) for j, d in grid)
print('Y on all calls, 57 bytes: least value %.2f, at j = %d and delta_R = 2^-%.2f' % (log2(best), j, d / 100))
print('j = 1, delta_R = 2^-10: t %.1f, c %.1f' % tuple(map(log2, stages(T0, Q0, 1, 2.0**-10))))
for width in (57, 60):
    print('N Col^x for %d bytes: %.1f' % (width, log2(mixed(T0, Q0, width))))
for x in (96, 97, 98):
    print("N Col^x for 57 bytes at T'_0 = Q_0 = 2^%d: %.1f" % (x, log2(mixed(2.0**x, 2.0**x, 57))))
