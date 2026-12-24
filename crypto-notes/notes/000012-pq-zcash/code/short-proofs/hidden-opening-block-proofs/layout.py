#!/usr/bin/env python3
"""Condition (layout) at the parameters of the page: every clause with its value, and the counts n_d.

Then each of several parameters is changed in turn, and the changed set must fail.
"""

from math import log2
import shape

total, page = 0, shape.entries()
for n, s in page:
    print('## %d payments, %s' % (n, 'chain, listing %d' % s.listed if s.chain else 'protocol K'))
    seen = {}
    for clause, text, ok in s.tests:
        seen.setdefault((clause, text), []).append(ok)
    for (clause, text), oks in sorted(seen.items(), key=lambda x: x[0][0]):
        print(
            '  %-6s %-4s %s%s'
            % (clause, 'ok' if all(oks) else 'FAIL', text, ' (%d times)' % len(oks) if len(oks) > 1 else '')
        )
    for d, v in enumerate(s.nodes, 1):
        print(
            '  node %d: %d openings, each in at most %d of the 64 rows; lg n_%d = %.2f, or %.2f on the whole matrix'
            % (d, v['openings'], v['rows'], d, log2(v['get']), log2(v['whole']))
        )
    total += sum(not ok for _, _, ok in s.tests)
print('## other sizes of list, protocol K')
for s in shape.plain(shape.OTHERS + shape.BATCHES):
    bad = [c + ': ' + t for c, t, ok in s.tests if not ok]
    print(
        '  %d slots: %d clauses, %s; lg n_d = %s'
        % (
            s.slots,
            len(s.tests),
            'FAIL ' + '; '.join(bad) if bad else 'all ok',
            ', '.join('%.2f' % log2(v['get']) for v in s.nodes),
        )
    )
    total += len(bad)
every = [s for _, s in page] + shape.plain(shape.OTHERS + shape.BATCHES)
print('largest number k of entries that Get reads for one opening:', max(v['entries'] for s in every for v in s.nodes))
L = {tuple(s.nodes[-1][a] for a in 'u G w mu n r D t h s g'.split()) for n, s in page if s.chain}
print('failed clauses:', total, '; shapes of layer L in the chain:', len(L))

FAULTS = (
    ('a narrower node 1', ',G10,', ',G9,'),
    ('no wide cell in node 2', ',w1,', ',w0,'),
    ('a lower threshold', ',D2202,', ',D2201,'),
    ('a smaller image', '|N4,5275648,', '|N4,5244928,'),
    ('a broken link', '|L2,2637827,19', '|L2,2637827,18'),
)
text = shape.line('search.out', shape.KEYS[0][1])
for name, a, b in FAULTS:
    assert text.count(a) == 1, name
    bad = [c + ': ' + t for c, t, ok in shape.Shape(text.replace(a, b)).tests if not ok]
    print('fault, %s: %s' % (name, 'refused by ' + bad[0] if bad else 'ACCEPTED'))
