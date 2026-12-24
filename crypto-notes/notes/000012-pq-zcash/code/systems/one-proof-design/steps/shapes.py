#!/usr/bin/env python3
"""shapes.py units g masked [mu ...]: levels of the commitment for 2^g runs of the given number of units.

Lists, for each price mu of a millisecond of proving in hash calls of the verifier, the shape that minimises
calls + mu * work. Agreement thresholds follow Lemma B8 as in proof-node's pc_init; work and calls are modelled.
A level is (variables folded, rate, ground bits at the queries, ground bits at pins and folds; +100: unique decoding)."""
import sys, functools
from math import log2, ceil, isqrt
EXTRA = 4   # round errors of 2^-(128 + EXTRA)
HASH, ROW0, ROW16 = 12e-6, 200e-6, 70e-6   # ms for a hash call, a point of level 0, a point with 16-element leaves


@functools.lru_cache(None)
def johnson(n, k, lists):
    lo, hi = isqrt(n * (k - 1)), n
    while hi - lo > 1:
        a = (lo + hi) // 2
        de = a * a - n * (k - 1)
        lo, hi = (lo, a) if de > 0 and n * (a - k + 1) // de <= lists else (a, hi)
    return hi


@functools.lru_cache(None)
def agreement(n, k, R, nv, gf):
    if gf > 99:
        return (n + k) // 2 + 1 + R * ceil(n / (2 ** (gf - 100) - 2))
    B, best = 2 ** gf, n
    for f in range(2, 9):
        for lL in range(2, 41):
            D, lists = B >> f, int(2 ** (lL / 2))
            lp = 3 * (128 + log2(lists) - log2(D)) - (R + 3) * (128 - log2(nv))
            r = B - D - 2 - sum(2 ** (128 + lp / i) for i in range(1, R + 1))
            if r < 1:
                continue
            d = ceil(n / r)
            a = johnson(n, k, lists) + R * d
            if a < best and a - 2 * R * d >= k:
                best = a
    return best


def level(l, fb, nco, lk, k, gq, gf, rest, mask):
    n, R = nco << lk, fb + (6 + mask) * (l == 0)
    a = agreement(n, k, R, R - 1 + lk + 4, gf)
    if a >= n:
        return None
    t = ceil((128 + EXTRA - gq + .01) / -log2((a - 1) / n))
    pins = 0 if gf > 99 else R + 3 + 3 * (l == 0)
    depth, w = n.bit_length() - 1, (8 + 2 * mask if l == 0 else max(1, 2 ** fb // 4))
    calls = sum((t >> i & 1) * 2 ** i * (w + depth - i) for i in range(11)) + 2 ** (t.bit_length() - 1) \
        + R * (1 + (pins + 2) // 4) + pins * rest / 4 + pins / 2 + (t * 1.25 + pins) / 4 + 2 + (t + pins) * rest * 2 / 95
    work = n * ((w + 1) * HASH + ((ROW0 + mask * 150e-6) if l == 0 else ROW16 if fb == 4 else HASH * 2 ** fb)) \
        + HASH * (2 ** gq + (R + 1) * 2 ** (gf % 100 + EXTRA))
    return work, calls, t


def pareto(x):
    x.sort()
    o = []
    for a in x:
        if not o or a[1] < o[-1][1] - 4:
            o.append(a)
    return o


def front(units, g, mask):
    kb, LN = units << g, 8
    while kb > 2 << LN:
        LN += 1
    k0, ch = LN + 5, -(-kb >> LN - 3)

    def tails(k, d):
        for fb in (2, 3, 4, 5):
            if 2 <= k - fb <= 9 and -(-(kb << 8) >> (k0 - k + fb)) <= 1000:
                yield [fb]
            if d < 4 and k - fb > 5 and fb > 2 and (fb == 4 or k < 15):
                for t in tails(k - fb, d + 1):
                    yield [fb] + t
    best = []
    for fbs in tails(k0, 1):
        F, kf = [(0, 0, '')], k0 - sum(fbs)
        KQ = -(-(kb << 8) >> k0 - kf)
        for l in range(len(fbs) + 1):
            lk, fb, O = k0 - sum(fbs[:l]), fbs[l - 1] if l else 1, []
            for z in range(0, 12):
                nco = 16 << z if l else 2 << z
                if nco << lk > 1 << (23 if l else 25) or not l and (nco < 1.5 * ch or nco > 2048):
                    continue
                for gq in range(14, 24):
                    for gf in (9, 11, 13, 15, 17) + ((111, 113, 115) if not l and not mask else ()):
                        x = level(l, fb, nco, lk, KQ << lk - kf, gq, gf, lk + 4 + (fb if l else 7), mask)
                        if x and x[2] < (256 if l else 1000):
                            O.append((x[0], x[1], '(%d,%d,%d,%d)' % (fb, z if l else nco, gq, gf)))
            P = pareto(O)
            F = pareto([(a[0] + b[0], a[1] + b[1], a[2] + b[2]) for a in F for b in P])
        best += [(a[0], a[1] + KQ / 4 + kf + 4, a[2]) for a in F]
    return best


def pick(units, g, mask, mu):
    return min(front(units, g, mask), key=lambda a: a[1] + mu * a[0])


if __name__ == '__main__':
    u, g, m = map(int, sys.argv[1:4])
    f = front(u, g, m)
    for mu in map(float, sys.argv[4:] or (30, 10, 3, 1, .3, .1)):
        print(mu, 'work %.0f calls %.0f %s' % min(f, key=lambda a: a[1] + mu * a[0]))
