#!/usr/bin/env python3
"""schedules.py CHECKER DIR < layouts: writes a schedule file for each layout of c/layouts.c, as programs 0 layouts lists
them, and has the layout checker in the directory CHECKER look for exceptional scalars. It follows fastp_sum in c/comb.c.
Three controls have to fail: no offset, an offset of half the size, and too few spare places."""
import json, sys
sys.path.insert(0, sys.argv[1])
from schedule import Builder, Schedule

FROM_TOP, TWO_SUMS = 1, 2
N = {384: 2**384 - 0x389cb27e0bc8d220a7e5f24db74f58851313e695333ad68d,
     521: 2**521 - 0x5ae79787c40d069948033feb708f65a2fc44a36477663b851449048e16ec79bf7}

def schedule(bits, c, count, join, shift):
    """The code halves k first, so its point stands for G/2."""
    teeth = -(-bits // c)
    name = 'p%d_%dx%d_%s' % (bits, c, count, 'sums' if join == TWO_SUMS else 'top')
    offset = (2**(c * teeth) - 1 - N[bits]) // 2 - (2**shift // 2 if shift else 0)
    b = Builder(name, 'p%d' % bits, {'kind': 'offset', 'c': offset}, doc='A layout of code/small/c/layouts.c.')
    rows = []
    for m in range(count):
        every, more = teeth + (shift > 0), shift and m == count - 1
        mine = range(m * every // count, (m + 1) * every // count - more)
        table = b.table(['2^%d/2' % (c * v) for v in mine] + ['2^%d/2' % shift] * more)
        rows.append([b.look(table, [c * v + j for v in mine] + ['+' if j == c - 1 else '-'] * more) for j in range(c)])
    while len(rows) > (2 if join == TWO_SUMS else 1):
        k = len(rows) // 2
        rows = [[b.add(x, y) for x, y in zip(rows[i], rows[i - k])] for i in range(k)] + rows[k:len(rows) - k]
    r = rows[0][-1] if join == FROM_TOP else b.add(rows[0][-1], rows[1][-1])
    for j in range(c - 2, -1, -1):
        r = b.step('dbladd', r, rows[0][j], 'opp') if join == FROM_TOP else b.col(r, rows[0][j], rows[1][j])
    return b.done()

for layout in sorted({tuple(map(int, line.split())) for line in sys.stdin}):
    s = schedule(*layout)
    json.dump(s, open('%s/%s.json' % (sys.argv[2], s['name']), 'w'))
    found = Schedule(s).check()
    print(s['name'], len(found), 'exceptions')
    assert not found
for control in (384, 8, 8, FROM_TOP, 0), (384, 8, 8, FROM_TOP, 6), (521, 6, 16, FROM_TOP, 0):
    assert Schedule(schedule(*control)).check(), control
