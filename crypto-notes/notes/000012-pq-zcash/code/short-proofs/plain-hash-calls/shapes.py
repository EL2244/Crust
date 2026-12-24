#!/usr/bin/env python3
"""shapes.py VARIANT : mergeable and block shapes on plain calls with Lemmas L1 to L4, the short switch and cubic constraints.

VARIANT is 3 (128 kB) or 1 (81 kB). The search is that of ../proof-codecs-split-merge/pairs.py, at the model time of
the original shapes, with the calls of schedule.py. Each line is  name shape , which sizes.py reads.
"""

import os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [os.path.join(HERE, '../proof-codecs-split-merge')]
from functools import lru_cache
from itertools import product
from math import ceil, log2
from search import per, pinth, merge, iid, lc, WORD, NONCE, BLOCK, CALL, T
from schedule import *
from circuits import room_needed, seal_blocks

variant = int(sys.argv[1])
name = {3: '128 kB', 1: '81 kB'}[variant]
CUBIC = (1.0, 1.25, 1.5)  # assumed cost of a cubic block's zero check, over that of a quadratic one


@lru_cache(None)
def sibling_bytes(t, s, e, d):
    """Mean bytes of siblings, for groups of 2^e strata, or for one tree (e < 0)."""
    if e < 0:
        return 32 * iid(t, log2(s << d))
    G = s >> e
    met = lambda n: n * (1 - (1 - 1 / n) ** (t // G))
    n = 2 << e
    x = n - met(n)
    for _ in range(d - 1):
        x += 2 * met(n) - met(2 * n)
        n *= 2
    return 32 * G * x


@lru_cache(None)
def options(k, ka, first, last, weight, W, zk, mm):
    """Pareto options (time, bytes + weight * calls) of one level."""
    out, pin, lg = [], variant == 1 and last, k.bit_length()
    for e, d, g in product((0, 1, 2) if zk else (-1,), range(max(8, lg - 3), min(19, lg + 8)), range(14, 24)):
        for q, Gs in (
            [(q, range(1, 64)) for q in range(1, (2 << e) + 3)] if zk else [(0, [s]) for s in range(16, 32, 2)]
        ):
            for G in Gs:
                s = G << max(e, 0)
                n = s << d
                if n < 4 * k:
                    continue
                if pin:
                    ts = [q * G] if zk else range(9, 21)
                else:
                    x = per(n, k, variant, first, k << ka, 0)
                    if x < 1 or zk and g + q * G * x < T:
                        continue
                    ts = [q * G if zk else ceil((T - g) / x + 1e-9)]
                for t in ts:
                    p = None
                    if zk and (t > 63 or s > 64 and first and d < 13):
                        continue
                    if pin:
                        th, lo = int(n * 2 ** (-(T - g) / t)), int(lc(n, k) / 64)
                        if th < k + 60 or t > 20:
                            continue
                        c = next(
                            (
                                r
                                for r in range(max(2, lo - 12), lo + 45)
                                if (x := pinth(n, k, W, r, mm, 1)) and x[0] <= th
                            ),
                            0,
                        )
                        if not c:
                            continue
                        p = (c, pinth(n, k, W, c, mm, 1)[1], mm)
                    calls = (
                        t * (ceil_div(W, 8) + d - 1)
                        + plain_hash(8 * s)
                        + ceil_div(g + t * (d + e), 256)
                        + (p[0] * 5 / 8 if p else 0)
                    )
                    time = (
                        n * (W + 16 + 40 * first * zk - (W % 8 == 0) * 3.5) * WORD
                        + NONCE * 2**g
                        + CALL * calls * zk * (variant > 1)
                    )
                    size = t * 8 * W + sibling_bytes(t, s, e, d) - t * last * (16 if p else 24) + (8 * p[0] if p else 0)
                    out.append(((time, size + weight * calls), ((ka, d, t, g), n, p, s, e, size)))
                if zk and not pin:
                    break
    front, least = [], 1e18
    for x in sorted(out):
        if x[0][1] < least:
            front.append(x)
            least = x[0][1]
    return front


def model_time(s, lengths, block):
    code = sum(
        n * ((s['R'] + 51 * s['zk'] if l == 0 else (3 << v[0]) - 3.5) + 16)
        for l, (v, n) in enumerate(zip(s['levels'], lengths))
    )
    return WORD * code + NONCE * sum(2 ** v[3] for v in s['levels']) + block * BLOCK * blocks(s)


def blocks(s):
    return (s['k'] << sum(v[0] for v in s['levels'][1:])) >> 8 - s['levels'][0][0]


def original_time(s):
    code = sum(
        (v[2] << v[1]) * ((s['R'] + 51 * s['zk'] if l == 0 else 3 << v[0]) + 16) for l, v in enumerate(s['levels'])
    )
    return WORD * code + NONCE * sum(2 ** v[3] for v in s['levels']) + BLOCK * blocks(s)


def text(s, x):
    a = [s['b'], s['R'], 1, s['zk'], s['salt'], 1, s['k']] + [z for v in s['levels'] for z in v]
    return (
        ','.join(map(str, a))
        + ('/%d,%d,%d' % s['last'] if s['last'] else '')
        + '~'
        + ','.join(str(y[3]) for y in x)
        + ('!' + ','.join(str(y[4]) for y in x) if s['zk'] else '')
    )


def best(base, R, folds, dims, need, short, cubic, block, slower=1.0):
    """The shortest shape within the time of base whose table has room for need(calls) blocks."""
    zk, cap, found = base['zk'], original_time(base) * slower * 1.004, []
    for ks in folds:
        for k, weight, mm in product(
            dims(sum(ks[1:])), (0, 6, 12, 20, 30, 45, 70) if zk else (0,), (3, 4) if variant == 1 else (0,)
        ):
            if k % (1 << mm):
                continue
            L = [
                options(
                    k << sum(ks[i + 1 :]),
                    ka,
                    i == 0,
                    i == len(ks) - 1,
                    weight,
                    R + 11 * zk if i == 0 else 3 << ka,
                    zk,
                    mm,
                )
                for i, ka in enumerate(ks)
            ]
            for x in merge(L, cap):
                s = dict(base, R=R, k=k, levels=[y[0] for y in x], last=x[-1][2])
                s['b'] = (blocks(s) - 1).bit_length()
                if model_time(s, [y[1] for y in x], block) <= cap:
                    s = parse(text(s, x))
                    words = sum(
                        p[0] if isinstance(p, tuple) else p for parts, _ in proof_rounds(s, short, cubic) for p in parts
                    )
                    found.append((8 * words + sum(y[5] - (8 * y[2][0] if y[2] else 0) for y in x), text(s, x)))
    for _, t in sorted(set(found)):
        s = parse(t)
        c = proof_calls_plain(s, short, cubic)
        if need(c) <= blocks(s):
            return t, c


pool, seal = parse(SHAPES[name]['Pool']), parse(SHAPES[name]['Seal'])
rows, align = (50, 1) if variant == 3 else (51, 16)
runs = [('plain', 0, 0, 1.0, None), ('switch', 1, 0, 1.0, None)] + [('cubic-%.2f' % c, 1, 1, c, None) for c in CUBIC]
if variant == 1:
    runs += [('switch-reach65', 1, 0, 1.0, 65), ('cubic-1.00-reach65', 1, 1, 1.0, 65), ('plain-reach65', 0, 0, 1.0, 65)]
for label, short, cubic, block, reach in runs:
    R = rows - 14 * cubic
    if variant == 3:
        dims = lambda m: range(pool['k'] - 24, pool['k'] + 1)
    else:
        dims = lambda m: (592, 600, 608) if reach else (496, 504, 512)
    t, c = next(
        filter(
            None,
            (
                best(
                    pool,
                    R,
                    [[v[0] for v in pool['levels']]],
                    dims,
                    lambda c: room_needed(name, c, reach),
                    short,
                    cubic,
                    block,
                    x,
                )
                for x in (1.0, 1.1, 1.2, 1.3)
            ),
        )
    )  # a larger table may need more time
    print(
        '%s-%s.upload 3:%s' % (name[:-3], label, t) if variant == 3 else '%s-%s.upload %s' % (name[:-3], label, t),
        flush=True,
    )
    n = seal_blocks(c)
    dims = lambda m: {ceil_div(ceil_div(n << 2, 1 << m), a) * a for a in (align, max(1, align // 2))}
    t, _ = best(
        seal,
        R,
        [(6, 4), (6, 5)] + [(6, 3, 3), (6, 4, 2), (6, 3, 2)] * (variant > 1),
        dims,
        lambda c: 0,
        short,
        cubic,
        block,
    )
    print(
        '%s-%s.block 3:%s' % (name[:-3], label, t) if variant == 3 else '%s-%s.block %s' % (name[:-3], label, t),
        flush=True,
    )
