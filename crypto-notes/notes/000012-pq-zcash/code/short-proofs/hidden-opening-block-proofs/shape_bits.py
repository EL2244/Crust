#!/usr/bin/env python3
"""Bytes, hash calls and round errors of protocol K, beside the block proof R."""

from math import log2
import shape
import levels, rounds  # the level lists and the count of R, in ../flat-block-proof

front = lambda slots: 13021 + 485 * (shape.cl(slots) - 4)  # R's front, as in levels.py
R = {
    (lam, n, t): levels.count(lam, k0, S)[0]
    for lam, pl, n, t, k0, S, _ in levels.shapes()
    if pl == 72411 and n in (80, 912) and t == levels.bud(n)
}

for n, key in shape.KEYS:
    s = shape.Shape(shape.line('search.out', key))
    p = s.parts()
    print(
        '## %d payments, %d slots, %.2f million calls in the wallet proofs'
        % (n, s.slots, n * shape.counts()['calls'] / 1e6)
    )
    a, b = front(s.slots), R[134, s.slots, levels.bud(s.slots)]
    print(
        '  R, kB: front %.1f, opening %.1f, total %.1f; per payment %.0f B'
        % (a / 1e3, b / 1e3, (a + b) / 1e3, 673 + (a + b) / n)
    )
    c = R.get((132, s.slots, levels.bud(s.slots)))
    if c:
        print('  R at 2^-132: opening %.1f kB, which is %.1f kB less' % (c / 1e3, (b - c) / 1e3))
    print(
        '  K, kB:',
        ', '.join('%s %.2f' % (x, y / 1e3) for x, y in p.items()),
        'total %.2f; per payment %.0f B' % (s.size / 1e3, 673 + s.size / n),
    )
    print(
        '  calls to check layer 0, 1, 2:',
        *(v['in'] for v in s.nodes),
        s.body_calls,
        '; last layer',
        s.last['calls'],
        'calls, level',
        s.last['level'],
    )
    print(
        '  rounds below the last layer',
        len(s.rounds),
        '; tags 2^%.2f' % log2(s.tags),
        '; columns opened by layer 0:',
        sum(x[3] for x in s.levels),
    )
    print('  rounds in all %d; longest proof %.1f kB' % (s.count, s.longest / 1e3))
    bits, cells = {}, {}
    for r in s.rounds:
        bits[r.name] = min(bits.get(r.name, 999), r.g - r.err)
        cells[r.layer] = max(cells.get(r.layer, -99), log2(max(r.cells, 1)) - r.g)
    bits['last layer'] = s.last['bits']
    print('  least bits after grinding:', ', '.join('%s %.2f' % (x, int(100 * y) / 100) for x, y in bits.items()))
    print(
        '  largest lg l_j 2^-g by layer:',
        ', '.join('%.2f' % x for x in cells.values()),
        '; lg 2 n_d 2^-g:',
        ', '.join('%.2f' % (log2(2 * v['get']) - v['gp']) for v in s.nodes),
    )
print('## other sizes: slots, kB, least bits, bytes per payment in a full list')
for s in shape.plain(shape.OTHERS + shape.BATCHES):
    print(
        '  %d: %.1f, %.2f, %.0f'
        % (s.slots, s.size / 1e3, min(min(r.g - r.err for r in s.rounds), s.last['bits']), 673 + s.size / s.slots)
    )
