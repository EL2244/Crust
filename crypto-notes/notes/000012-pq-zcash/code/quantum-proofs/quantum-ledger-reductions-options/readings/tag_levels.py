#!/usr/bin/env python3
# Section S5: the bound of Theorem S5.3 on the base set, with pairs of shares and R = 7, beside the other two ledgers of
# Section S3.
# An entry a (b) is log2 of the queries at which the bound reaches the target, for hash bound Y and then R, rounded
# down;
# '-' means that it stays above the target down to about 2^30 queries.
import os, sys

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from math import comb, floor
import six_round as lib
from six_round import LOADS, SETS, TAGS, P, lg, show

# opened columns, all columns, and the degree bound of the wallet proof
t, columns, degree = 128, 2**16, 13312


def luck(R, a):
    "The number e of Lemma S5.2"
    return 1.003 * comb(R + a - 1, R) / comb(t, R) / (columns // t) ** R


def tags(x, load, h):
    "Theorem S5.3 with the two collision terms. The library's route T is one Fill with no Cut; it allows 32 calls an entry for the 28 of Lemma S5.1."
    rest = sum(lib.rest(TAGS['base'], x, load, h, 'T'))
    return rest if rest > 1 else rest + lib.opt(TAGS['base'], x, load, h, 'n', 'T')[0]


def reach(bound, target):
    hi = 58.0
    while hi > 30 and bound(hi) > target:
        hi -= 1
    if hi <= 30:
        return '-'
    lo, hi = hi, hi + 1
    for _ in range(7):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if bound(mid) > target else (mid, hi)
    return floor(10 * lo) / 10


def ceiling(S, load):
    "The limit that the round errors set: the bound with the hash terms left out"
    N = P(load[0])
    error = max(e * P(-b) for e, b in zip(S['ep'], S['b']))
    grinding = N * sum(P(b) for b in S['b'])
    return reach(
        lambda x: 1.03 * (2 * P(x) + (grinding + 6 * N) ** 0.5) ** 2 * error + (2 * P(x)) ** 2 * P(-S['kap']), 0.5
    )


TARGETS = (0.5, P(-5), P(-10))


def line(job):
    name, route, engine, load = job
    f = (
        (lambda h, s: reach(lambda x: tags(x, LOADS[load], h), s))
        if route == 'T'
        else (lambda h, s: lib.level('base', LOADS[load], h, engine, s, rt=route))
    )
    return '%s, N = 2^%d: %s' % (name, LOADS[load][0], '; '.join('%s (%s)' % (f('Y', s), f('R', s)) for s in TARGETS))


if __name__ == '__main__':
    print(
        '-log2 e for R = 5 to 9, single shares:',
        *('%.1f' % -lg(luck(R, 1)) for R in range(5, 10)),
        '; pairs:',
        *('%.1f' % -lg(luck(R, 2)) for R in range(5, 10)),
    )
    print(
        '-log2 of the last round error: %.2f without tags, %.2f with them'
        % (-lg(SETS['base']['ep'][-1]), -lg(TAGS['base']['ep'][-1]))
    )
    print('bits fixed to zero in the 8 polynomials of shares:', 8 * 16 * (degree - t) - 256)
    print(
        'limit set by the round errors, at 1/2: %s without tags, %s with them'
        % (ceiling(SETS['base'], LOADS['caps']), ceiling(TAGS['base'], LOADS['caps']))
    )
    print('log2 q at 1/2; 2^-5; 2^-10', flush=True)
    show(
        [
            (line, (name, route, engine, load))
            for load in ('caps', 'time')
            for name, route, engine in (
                ('tags', 'T', 'n'),
                ('pins, Section 4', 'N', 'n'),
                ('key, Section 4', 'K', 'n'),
                ('pins, clock', 'N', 'nc'),
                ('key, clock', 'K', 'nc'),
            )
        ]
    )
