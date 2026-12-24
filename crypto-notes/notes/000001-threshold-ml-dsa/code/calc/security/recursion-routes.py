#!/usr/bin/env python3
"""What stored collisions cost and buy against an aggregate whose hash calls take no salt from the keys.

Command: python3 recursion-routes.py
Hashes are uniform functions, or sponges on a uniform permutation where a line says so. Logarithms are to base 2.
A call of the inner hash is priced at 2^16.2 gates and a call of the outer hash at 2^17.2."""
import random
from collections import Counter
from itertools import combinations
from math import ceil, log2, pi, sqrt

from _recursion_fields import CB, Span, cm, eq_table, kmul, mul4, power
from _recursion_sites import CLAW, hit, met, plan, sites

# Inner proof for unregistered keys with 2^nu slots: (array, words of a row, queries), from the specification.
INNER = {6: [('first', 119, 104), ('fold 0', 64, 72), ('second', 7, 72), ('third', 60, 72), ('fold 1', 64, 52)],
         8: [('first', 119, 104), ('fold 0', 128, 72), ('second', 14, 72), ('third', 60, 72), ('fold 1', 64, 52)],
         10: [('first', 119, 104), ('fold 0', 128, 64), ('second', 14, 72), ('third', 34, 72), ('fold 1', 128, 44)]}
SHAPE = {6: (16, 12, [(4, 6), (4, 8)]), 8: (18, 13, [(5, 6), (4, 8)]), 10: (20, 15, [(5, 7), (5, 10)])}
SEARCH = log2(sqrt(pi / 2))  # a memoryless collision search takes sqrt(pi/2) 2^(bits/2) trials


def free_index_bits(nu, bend=0):
    """The most index bits that a query draws. A draw has 21 bits, which the schedule must respect."""
    m0, m1, levels = SHAPE[nu]
    size, depth = m0, {'first': m0 + 4, 'second': m1 + 6, 'third': m1 + 6}
    for l, (fold, rate) in enumerate(levels):
        size += (size == m1) - fold
        depth['fold %d' % l] = size + rate
        assert [w for a, w, _ in INNER[nu] if a == 'fold %d' % l] == [4 << fold]
    return max(depth[a] - (((q + bend) & -(q + bend)).bit_length() - 1) for a, _, q in INNER[nu])


def inner():
    print('A. Inner trees: 448-bit digests, one last test over GF(2^256)')
    got, bent = ([free_index_bits(nu, b) for nu in INNER] for b in (0, 1))
    assert got == [17, 19, 21] and max(bent) > 21
    print('  schedule check', got, 'fits 21 bits; control with one query more', bent, 'fails')
    calls = lambda w: 1 if w - 16 * ((w - 1) // 16) >= 7 else 2  # 448 free bits lie in the last block, or in two
    for nu in INNER:
        by = Counter()
        for _, w, t in INNER[nu]:
            by[w] += t
        for k in (1, 2, 3):
            best = max(combinations(by, k), key=lambda s: (sum(by[x] for x in s), -sum(calls(x) for x in s)))
            f = sum(by[x] for x in best)
            once = log2(sum(calls(x) for x in best)) + SEARCH + 224
            print('  %4d slots, %d collisions: row lengths %s, free bits %d, once 2^%.1f calls = 2^%.1f gates, online 2^%d calls, %d bytes'
                  % (2 ** nu, k, best, f, once, once + 16.2, max(0, 256 - f), 112 * k))
    print('  284 vectors miss the field with chance at most 7 * 2^(256-284) = 2^%.1f' % (log2(7) - 28))
    print('  shortest descriptions: a pair among 2^226 rows takes %d bytes, so 2 pairs %d and 3 pairs %d' % (ceil(452 / 8), 2 * ceil(452 / 8), 3 * ceil(452 / 8)))
    print('  four forged inner proofs with two collisions: 2^%d calls' % (44 + 2))


def rows(trees, field, trial, extra, rnd, keep):
    seen = set()
    for s in range(70):
        Vs = [plan(t, d, 2 ** (-s / 3) / extra, extra) for t, d in trees]
        ben, cost, cnt = (sum(V(0, 0)[i] for V in Vs) for i in (1, 2, 3))
        if not cnt or cnt in seen or not keep(cnt):
            continue
        seen.add(cnt)
        Ss = [sites(V) for V in Vs]
        assert cnt == sum(2 ** a for S in Ss for _, _, a, _ in S)
        fs = sorted(sum(met(S, t, d, rnd) for S, (t, d) in zip(Ss, trees)) for _ in range(1000))
        assert abs(sum(fs) / 1000 - ben) < 1.5
        print('    claws %6d, once 2^%.1f calls = 2^%.1f gates, free bits %.1f (5%%: %d, 95%%: %d), search 2^%d calls at the mean count, %.0f kB'
              % (cnt, CLAW + log2(cost), CLAW + log2(cost) + 17.2, ben, fs[50], fs[950], trial + field - min(field, round(ben)), cnt * 0.064))
    return seen


def grinding():
    g = [(471, 1), (85, 1), (150, 1), (465, 1), (19, 2), (17, 6), (16, 94), (15, 121), (14, 11)]  # the schedule of system 171
    thr = [256, 234, 215, 197, 181, 165, 152, 139]
    return log2(sum(n * 2 ** (v % 64) * 256 / thr[v // 64] for v, n in g))


def with_new_nonces(Ss, base):
    """Mean online cost if the forger may draw the two query rounds again, each at the price of its nonce."""
    r, n = random.Random(2), 4000
    c0, c1 = (Counter(met(S, t, 23, r) for _ in range(n)) for S, t in zip(Ss, (34, 22)))
    t0, t1 = 2 ** 23.88, 2 ** 21.13

    def best(counts, price, value):
        out = 1e300
        for th in range(130):
            p = sum(v for k, v in counts.items() if k >= th) / n
            if p == 0:
                break
            out = min(out, price * (1 / p - 1) + sum(v * value(k) for k, v in counts.items() if k >= th) / n / p)
        return out
    second = {a: best(c1, t1, lambda k: 2.0 ** max(15, 143 - a - k)) for a in c0}
    return log2(2 ** base + best(c0, t0, second.get))


def outer():
    rnd = random.Random(1)
    print('B. Outer trees: 256-bit digests, a claw takes 2^%.1f trials of 7 calls or more' % CLAW)
    print('  four inner proofs of 1,024 slots, fast (34 and 22 queries), last test over GF(2^128), a trial 2^15 calls')
    rows([(34, 23), (22, 23)], 128, 15, 7, rnd, lambda c: c in (16, 240, 1008, 2064, 4080))
    print('  the same with tables of 2^64 digests, 3 calls a trial')
    rows([(34, 23), (22, 23)], 128, 15, 3, rnd, lambda c: c == 2064)
    print('  registered keys, four inner proofs, fast (30 and 24 queries)')
    rows([(30, 24), (24, 22)], 128, 15, 7, rnd, lambda c: c in (2064, 4080))
    print('  tree, fast, one level before the last: four middle proofs (30 queries), two (27) and one (24)')
    rows([(30, 22)], 128, 15, 7, rnd, lambda c: c == 42464)
    rows([(27, 22)], 128, 15, 7, random.Random(3), lambda c: c == 140656)
    rows([(24, 22)], 128, 15, 7, random.Random(4), lambda c: c == 269680)
    print('  flat form at category 1, 1,024 slots, fast (34 and 22 queries)')
    rows([(34, 24), (22, 23)], 128, 15, 7, rnd, lambda c: c in (2064, 4080))
    base = grinding()
    print('  grinding of one outer proof: 2^%.1f calls; with a search of 2^23: 2^%.1f; of 2^27: 2^%.1f'
          % (base, log2(2 ** base + 2 ** 23), log2(2 ** base + 2 ** 27)))
    for s in range(46):
        Ss = [sites(plan(t, 23, 2 ** (-s / 3) / 7, 7)) for t in (34, 22)]
        if sum(2 ** a for S in Ss for _, _, a, _ in S) == 2064:
            break
    expand = 0
    for S in Ss:
        P = {(d, i) for d, i, _, _ in S}
        expand += 2 * sum(2 ** sum((u, x >> 14 - u) in P for u in range(15)) * 2 ** 9 for x in range(1 << 14))
    fs = [sum(met(S, t, 23, rnd) for S, t in zip(Ss, (34, 22))) for _ in range(20000)]
    print('  2,064 claws: 2^%.1f calls expand the seeds once; mean online cost 2^%.1f with no new nonce, 2^%.1f with new nonces'
          % (log2(expand), log2(sum(2.0 ** max(15, 143 - x) for x in fs) / len(fs)), with_new_nonces(Ss, base)))
    first = lambda price: min(log2(k * 2 ** (price - 120) + 2 ** (23 - k)) + 120 for k in range(1, 30))
    print('  first forgery: 2^142 calls by the round error alone, 2^%.1f with a few claws and no memory, 2^%.1f with unbounded memory'
          % (first(CLAW + log2(7)), first(128 + SEARCH)))
    print('  all later forgeries cost %d times the first with no memory' % round(2 ** (143.24 - first(CLAW + log2(7))), -1))
    V = plan(34, 23, 0.001, 7)
    a, b = (sum(met(sites(V), t, 23, rnd) for _ in range(500)) / 500 for t in (34, 17))
    assert abs(a - V(0, 0)[1]) < 1.5 and abs(b - V(0, 0)[1]) > 5
    print('  check: planned %.1f sites, met %.1f; control with half the queries meets %.1f and fails' % (V(0, 0)[1], a, b))


def key_digests():
    rnd = random.Random(2)
    print('C. Kept key digests: rank over GF(2) of the weights eq(cs, j), cs = (v, v^2, v^4, ...), on k slots')
    for k in (239, 256, 264):
        ranks = []
        for _ in range(10):
            cs = [rnd.getrandbits(256)]
            for _ in range(9):
                cs.append(mul4(cs[-1], cs[-1]))
            table, span = eq_table(mul4, cs), Span()
            for j in range(16, 16 + k):
                span.add(table[j], 0)
            ranks.append(span.rank())
        assert (min(ranks) == 256) == (k >= 256)
        print('  k = %d: ranks %s%s' % (k, sorted(set(ranks)), ' (control: under 256, fails)' if k == 239 else ''))


def dearer():
    print('D. Dearer strings')
    print('  two keys with one key digest: 2^%.1f calls; two message prefixes with one state of capacity 512: 2^%.1f; %d bytes'
          % (1 + SEARCH + 224, 1 + SEARCH + 256, 2 * 1952 + 2 * 208))
    print('  two keys with one tr and one key digest: 2^%d calls on functions; on a permutation one search from capacity 0 back to 0, used seven times, 2^%.1f with memory; %d bytes'
          % ((512 + 448) // 2, 1 + 256 + 32 / 2, 2 * 1952))
    print('  270 chained collisions of the capacity in a list digest, each value kept in its place of the sorted list: 2^%.1f calls with no memory, 2^%.1f with one pool of values'
          % (log2(270) + SEARCH + 256 + 8, log2(270 * 2.25) + SEARCH + 256))
    print('  second preimage of the table\'s top digest: 2^448 trials; 2^452 candidates miss with chance e^-16; %d bytes' % ceil(452 / 8))
    print('  the same if the point follows the position: 127 collisions more, %.1f kB; 34 queries give %d bits against %.0f'
          % ((57 + 127 * 112) / 1e3, 34 * 7, 9 * log2(8380417)))
    print('  second preimages at all 2^22 rows on a permutation: 2^299 forward, 2^22 * 2^213 * 2^64 backward, 2^%d calls, %.1f GB'
          % (300, (299 + 277) / 8 * 2 ** 22 / 1e9))


def absorbing():
    print('E. Absorbing what is opened, for one inner proof of 1,024 slots')
    words = sum(w * t for _, w, t in INNER[10])
    folded = 4 * (104 + 64 + 72 + 44)
    print('  all rows: %d words, %d calls; one folded value per query: %d words, %d calls' % (words, ceil(words / 16), folded, folded // 16))

    miss = 2.0 ** -230 + sum(7 * 2.0 ** (x - 256) for x in (32, 64, 128, 192)) + 7 * 2.0 ** (256 - 384)
    print('  rows on one line: five doublings of the span, to 32, 64, 128, 192 and 256, miss with chance at most 2^%.1f' % log2(miss))
    assert all(power(kmul, cm(x), 1 << 16) == cm(x) for x in (random.Random(k).getrandbits(16) for k in range(200)))
    assert power(kmul, cm(1 << 16), 1 << 16) != cm(1 << 16)
    for seed in range(3):
        r = random.Random(seed)
        g = lambda k: eq_table(mul4, [r.getrandbits(256) for _ in range(k)])
        delta, pc, ps = [r.getrandbits(64) for _ in range(119)], g(7), g(6)

        def psi(row):
            total = 0
            for c, w in enumerate(row):
                s = 0
                for b in range(64):
                    if w >> b & 1:
                        s ^= ps[b]
                total ^= mul4(pc[c], s)
            return total
        base, e, ranks = [psi([kmul(CB[i], d) for d in delta]) for i in range(16)], g(5), []
        for entries, bits in ((32, 16), (16, 8)):
            span = Span()
            for x in e[:entries]:
                for y in base[:bits]:
                    span.add(mul4(x, y), 0)
            ranks.append(span.rank())
        assert ranks == [256, 128]
        print('  rows on one line over GF(2^16), 32 entries: rank %d; control, a line over GF(2^8), 16 entries: rank %d' % tuple(ranks))


def yardsticks():
    print('F. Yardsticks')
    print('  AES-128 key search at 2^143 gates buys 2^%.1f calls of the outer hash' % (143 - 17.2))
    print('  tables with T M^2 = N^2: T = M = 2^%.1f at N = 2^128, and 2^%.1f at N = 2^256' % (256 / 3, 512 / 3))
    print('  quantum collisions in time 2^(2n/5): n = 256 gives 2^%.1f, n = 448 gives 2^%.1f' % (2 * 256 / 5, 2 * 448 / 5))
    print('  generic discrete logarithm at 255 bits with m Q^2 = 2^255: m = Q = 2^%d' % (255 // 3))


if __name__ == '__main__':
    inner(); outer(); key_digests(); dearer(); absorbing(); yardsticks()
