#!/usr/bin/env python3
"""Every byte count of Sections 6 and 8: python3 daily.py > daily.out.  With the argument svg, it prints the figure instead."""

import sys
from math import log10

sys.dont_write_bytecode = True
import fixed as F, free

scan = lambda r: r * 86400 * F.PAYMENT + F.DAY * F.HEADER
W = {r: F.wallet(*F.load(r)) for r in (1, 3, 10)}
mb = lambda x: '%.1f' % (x / 1e6) if x < 1e8 else '%.0f' % (x / 1e6)
row = lambda name, xs: print('%-46s' % name, ' / '.join(xs))


def table():
    print(
        'tie: %(range)d bytes for a range, %(tree)d for an epoch tree, %(joined)d for each further range of a send'
        % F.TIE
    )
    print('MB a day at 1 / 3 / 10 / 100 payments a second')
    row('scan', [mb(scan(r)) for r in (1, 3, 10, 100)])
    row('tags, on schedule, fixed shapes', [mb(F.day(W[r])) for r in W])
    row('tags, on schedule, free shapes, at 100', [mb(free.tagged(100))])
    row('baseline, on schedule, free shapes', [mb(free.baseline(r)) for r in (1, 3, 10, 100)])
    print('at 1 / 3 / 10 payments a second, fixed shapes')
    row('scan over tags', ['%.0f' % (scan(r) / F.day(W[r])) for r in W])
    row('shape', [W[r]['name'] for r in W])
    row('filter item, bits', ['%.1f' % W[r]['bits'] for r in W])
    row('window or look, MB', [mb(sum(W[r]['window'].values())) for r in W])
    for part in W[1]['window']:
        row('   ' + part + ', MB', ['%.2f' % (W[r]['window'][part] / 1e6) for r in W])
    row('epoch tree, MB', [mb(W[r]['tree']) for r in W])
    row('send, MB', [mb(W[r]['send']) for r in W])
    row('   more if its ties are not joined, MB', ['%.2f' % (4.5 * (F.TIE['range'] - F.TIE['joined']) / 1e6)] * 3)
    row('   more if headers are not kept, MB', ['%.2f' % (4.5 * F.WINDOW * F.HEADER / 1e6)] * 3)
    # a day has 2 windows (3 days in 4) or 3, padded to 4; a look is one more
    row('opened once a day, with a look, MB', [mb(F.day(W[r], 0.75 * 2 + 0.25 * 4 + 1)) for r in W])
    row('restoring a year, GB', ['%.1f' % (F.year(W[r]) / 1e9) for r in W])
    row('scanning a year, GB', ['%.0f' % (365 * scan(r) / 1e9) for r in W])
    row(
        'archive of a year, TB (U + rows)',
        ['%.1f (%.1f + %.1f)' % (sum(a) / 1e12, a[0] / 1e12, a[1] / 1e12) for a in map(F.archive, W.values())],
    )
    row('AES trials a day, billions', ['%.2f' % (r * 86400 * 4096 / 1e9) for r in W])
    print('blocks filled with junk, MB a day (shape) at 1 / 3 / 10')
    for kind in F.JUNK:
        row('tags: ' + kind, ['%s (%s)' % (mb(F.day(w)), w['name']) for w in (F.junk(r, kind) for r in W)])
    row('baseline: long memos', [mb(free.baseline(r, True)) for r in W])
    row('scan', [mb(F.DAY * (F.BLOCK + F.HEADER))])
    print(
        'largest load of a shape, payments a second:',
        ', '.join('%s %.1f' % (c, min(t[4] << t[0], b[2] << b[0]) / 38400) for c, (t, b) in F.SHAPES.items()),
    )
    print('rows, rows in a slot and panels of a pass at 3 / 10')
    for name, x in (
        ('Tags', lambda w: w['tags']),
        ('Bodies', lambda w: w['bodies'](4)),
        ('Words', lambda w: w['words']),
        ('Files', lambda w: w['files']),
    ):
        row(name, ['%(R)d, %(per_slot)d, %(panels)d' % x(W[r]) for r in (3, 10)])


def figure():
    x = lambda r: 70 + 255 * log10(r)
    y = lambda b: 330 - 75 * log10(b / 1e6)
    line = lambda pts, c, dash='': '<polyline fill="none" stroke="%s" stroke-width="2.5"%s points="%s"/>' % (
        c,
        ' stroke-dasharray="6 5"' if dash else '',
        ' '.join('%.1f,%.1f' % (x(r), y(b)) for r, b in pts),
    )
    o = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 740 390" font-family="Helvetica, Arial, sans-serif" font-size="13">',
        '<title>Daily traffic of three wallets against load</title>',
        '<rect width="740" height="390" fill="#fff"/>',
    ]
    for e in range(5):
        o.append(
            '<line x1="70" x2="580" y1="%d" y2="%d" stroke="#ddd"/><text x="62" y="%d" text-anchor="end" fill="#333">%s</text>'
            % (330 - 75 * e, 330 - 75 * e, 334 - 75 * e, format(10**e, ','))
        )
    for r in (1, 3, 10, 30, 100):
        o.append(
            '<line x1="%.1f" x2="%.1f" y1="330" y2="335" stroke="#333"/><text x="%.1f" y="351" text-anchor="middle" fill="#333">%d</text>'
            % (x(r), x(r), x(r), r)
        )
    o.append(
        '<line x1="70" x2="580" y1="330" y2="330" stroke="#333"/><line x1="70" x2="70" y1="30" y2="330" stroke="#333"/>'
    )
    o.append('<text x="325" y="378" text-anchor="middle" fill="#333">Payments per second</text>')
    o.append('<text transform="translate(16 180) rotate(-90)" text-anchor="middle" fill="#333">MB per day</text>')
    low = [1, 1.5, 2, 3, 3.6, 3.7, 5, 7, 10]
    tags = [(r, F.day(F.wallet(*F.load(r)))) for r in low]
    base = [(r, free.baseline(r)) for r in (1, 3, 10, 100)]
    top = 10**4 * 1e6 / (86400 * F.PAYMENT)
    for pts, more, c, name, at in (
        ([(r, scan(r)) for r in low], [(10, scan(10)), (top, 1e10)], '#D55E00', 'Scanning wallet', (top, 1e10)),
        (tags, [tags[-1], (100, free.tagged(100))], '#0072B2', 'Wallet with tags', (100, free.tagged(100))),
        (base[:3], base[2:], '#009E73', 'Baseline wallet', base[-1]),
    ):
        o += [
            line(pts, c),
            line(more, c, 1),
            '<text x="%.1f" y="%.1f" fill="%s" font-weight="bold">%s</text>'
            % (x(at[0]) + 8, y(at[1]) + (16 if at[1] > 1e9 else 4), c, name),
        ]
    o.append('</svg>')
    print('\n'.join(o))


figure() if sys.argv[1:] == ['svg'] else table()
