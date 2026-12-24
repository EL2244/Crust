#!/usr/bin/env python3
"""The batch sizes that Theorem (planted rows) rules out, for a 40-bit prime q, hints of norm 2^10 and M = 4n."""
from math import ceil, exp, floor, log, log2, pi, sqrt

LOG_Q, BETA = 40, 2 ** 10


def threshold(n, M, r, target):
    """Least k = h + b + u on a grid at which the right side of the theorem is below target."""
    best = float('inf')
    for a in range(4 * r, max(4 * r, 40) + 1):
        for x in range(1, 200):             # M/b is about x/200
            b = ceil(200 * M / x)
            for y in range(1, 200 - x):     # br/(h+1) is about y/200
                h = ceil(200 * b * r / y)
                room = target - exp(-a / 8) - M / b - b * r / (h + 1)
                if room > 0:
                    count = n + a * M * (3 + log2(h * BETA * sqrt(a)))
                    best = min(best, h + b + floor(count / room))
    return best


print('log2 of the batch size from which the bound applies, at small delta + epsilon (and at 1/2)')
for n in 512, 1024, 2048:
    M = 4 * n
    for r in 1, floor(n * LOG_Q / log2(7)):
        k, k_half = threshold(n, M, r, 1), threshold(n, M, r, 1 / 2)
        line = '  n = %4d, rank %5d: %.1f (%.1f)' % (n, r, log2(k), log2(k_half))
        if r > 1:
            line += '; Theorem (batch size) needs slack 2^%.1f' % log2(7 * sqrt(log(8 * k * k) / pi * k * M))
        print(line)
