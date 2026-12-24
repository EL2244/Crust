#!/usr/bin/env python3
# Noise of the two modes of private read (section 5 and Appendix A.4).
# Checked pass: the norm bound theta of Lemma 10, the widths of Theorem 9, and the rate at which an honest reply is rejected.
# Default pass: the rate at which a candidate for the online block is not small.
# Both rates are estimates: they take digits and rounding errors as independent and uniform.
from math import ceil, erfc, exp, log, log2, pi, sqrt
PHI, Q = 2048, 2 ** 32 - 12287
G0, GAMMA = .6267, 168

def theta(n, j, p=256):
    t1 = G0 * p / 2 * (sqrt(j * PHI) + sqrt(n) + sqrt(1.39 * GAMMA))
    t2 = 8 * G0 * sqrt(PHI) * (sqrt(j * PHI) + sqrt(8 * PHI) + sqrt(24 * j + 2.8 * GAMMA))
    t3 = 128 * G0 * sqrt(PHI / 2) * (2 * sqrt(j) + 7.8 + sqrt(2.8 * GAMMA))
    return sqrt(t1 * t1 + t2 * t2 + t3 * t3)

def row(n, p=256):
    "mean squared norm of a row of the centered matrix: the table's part, and the whole"
    table = n * (p * p - 1) / 12
    return table, table + PHI * (PHI - 2) * 8 * (16 * 16 - 1) / 12 + 4 * PHI * (256 * 256 - 1) / 12

def rejected(n, j, m, se, sz, p=256):
    """log2 Pr[some coordinate of the residual reaches Delta/2 - m]. The reply's rounding to 12 bits is uniform; the error, the blur and
    the query's rounding to 27 bits, each a sum of many terms or Gaussian, are taken as one Gaussian."""
    table, whole = row(n, p)
    sd = sqrt(se * se * whole + sz * sz + table * (Q / 2 ** 27) ** 2 / 12)
    t, half, steps = Q // p / 2 - m, Q / 2 ** 13, 400
    tail = sum(erfc((t - half * (2 * (i + .5) / steps - 1)) / sd / sqrt(2)) for i in range(steps)) / steps
    return log2(tail * j * PHI)

def fitted(n, j, s0=3.2, p=256):
    "the widths of reads/checked_coding.h: least noise with s0^-2 = 2 (se^-2 + theta^2 sz^-2)"
    th, r = theta(n, j, p), sqrt(row(n, p)[1])
    return s0 * sqrt(2 * (1 + th / r)), s0 * sqrt(2 * th * (r + th))

def smoothing(dim, eta):
    "least standard deviation (width / sqrt(2 pi)) at which the dual theta sum of Z^dim is below 1 + eta"
    lo, hi = .5, 10.
    for _ in range(60):
        s = (lo + hi) / 2
        one = 2 * sum(exp(-2 * pi * pi * s * s * k * k) for k in range(1, 6))
        lo, hi = (lo, s) if dim * one * (1 + dim * one) <= eta else (s, hi)
    return hi

def chernoff(values, count, limit):
    "log2 of the Chernoff bound on Pr[sum of count independent draws from values > limit]"
    top = max(values)
    f = lambda l: count * (l * top + log(sum(exp(l * (v - top)) for v in values) / len(values))) - l * limit
    lo, hi = 0., 50. / top
    for _ in range(80):
        a, b = lo + (hi - lo) / 3, hi - (hi - lo) / 3
        lo, hi = (lo, b) if f(a) < f(b) else (a, hi)
    return f(lo) / log(2)

if __name__ == '__main__':
    print('== checked pass')
    n, j = 2 ** 18.3, 64
    th, s0, se, sz = theta(n, j), 3.2, 11.7, 2 ** 19.8
    print('theta at 2^18.3 entries and 64 blocks: %.4g' % th)
    print('widths 3.2, 11.7, 2^19.8 at theta = 1.85e5: s0^-2 = %.5f, 2 (se^-2 + theta^2 sz^-2) = %.5f' % (s0 ** -2, 2 * (se ** -2 + (1.85e5 / sz) ** 2)))
    print('sqrt(2) times the smoothing parameter of Z^(2^21 + 12 phi) at 2^-121, as a deviation: %.3f' % (sqrt(2) * smoothing(2 ** 21 + 12 * PHI, 2. ** -121)))
    print('honest reply rejected, those widths, largest table, m = 8: 2^%.1f' % rejected(n, j, 8, se, sz))
    for name, n, j, m, p in (('epoch tree', 160001, 46, 4, 256), ('note tree', 300000, 33, 4, 256), ('index', 120434, 34, 8, 256), ('largest table', 2 ** 18.3, 64, 8, 256),
                             ('2^21 entries', 2 ** 21, 64, 8, 256), ('2^21 entries, p = 128', 2 ** 21, 64, 8, 128)):
        n = ceil(n / PHI) * PHI if n < 2 ** 18.3 else n
        se, sz = fitted(n, j, p=p)
        print('%s: N %d, J %d, theta %.3g, fitted widths %.1f and 2^%.2f, rejected 2^%.1f' % (name, n, j, theta(n, j, p), se, log2(sz), min(0, rejected(n, j, m, se, sz, p))))
    print('(the first three are the shapes of read_costs.out at 100 payments a second)')
    room = 2 ** 18.3 * (64 * PHI / 8 - 1250)   # entries overlap by 1,250 bytes and words are packed, as in read_costs.py
    print('largest load whose epoch tree fits 64 blocks with eight slots: %d payments a second' % max(t for t in range(1, 655) if 4 * 4096 * 75 * t * (258 - log2(4 * 4096 * 75 * t)) / 8 <= room))
    print('== default pass: a candidate for the online block, with a full cover of 2,048 columns')
    digits = [x * x for x in range(-128, 128)]
    rounding = [((i + .5) / 2000 - .5) ** 2 for i in range(2000)]
    mask = chernoff(rounding, PHI, 190)
    gauss = lambda count, mean, limit: -count / 2 * (limit / mean - 1 - log(limit / mean)) / log(2)   # squared norm of count Gaussian entries
    var = lambda bits: (4 ** bits - 1) / 12
    for form, rows, steps, keys, bits, low, n2, n0 in (('long', 2048, 2046, 3, 8, 8, 8e10, 2.9e10), ('short', 256, 255, 2, 10, 12, 1.1e11, 9e11)):
        terms = [log2(rows) + chernoff(digits, PHI, 6100 * PHI), mask,
                 log2(rows) + gauss(keys * PHI, keys * PHI * steps * var(bits), n2), log2(rows) + gauss(PHI, PHI * steps * var(low), n0)]
        total = log2(sum(2 ** t for t in terms))
        print('%s form: table rows 2^%.1f, mask 2^%.1f, key digits 2^%.1f, dropped digits 2^%.1f; one candidate 2^%.1f, four 2^%.1f' % (form, *terms, total, 4 * total))
