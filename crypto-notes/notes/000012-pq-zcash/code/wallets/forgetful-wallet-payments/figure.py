# Writes the figure of the page: lines from costs.py's model, dots from shared/wallet-reads/run_day.out.
import os, re, sys

HERE = os.path.dirname(os.path.abspath(__file__))
READS = os.path.join(HERE, '../../shared/wallet-reads')
sys.path.insert(0, READS)
from wallets import *
from math import log10

X = lambda r: 65 + (log10(r) + 1) / 4 * 470
Y = lambda m: 290 - log10(m) / 3 * 262
rates = [10 ** (i / 8 - 1) for i in range(33)]
o = []
text = lambda x, y, s, a='middle', more='': o.append(
    '<text x="%.1f" y="%.1f" text-anchor="%s" %s>%s</text>' % (x, y, a, more, s)
)
line = lambda p, c, more='': o.append(
    '<polyline points="%s" fill="none" stroke="%s" %s/>' % (' '.join('%.1f,%.1f' % q for q in p), c, more)
)
for k in range(-1, 4):
    line([(X(10**k), 28), (X(10**k), 290)], '#dddddd')
    text(X(10**k), 306, '{:,g}'.format(10**k))
for k in range(4):
    line([(65, Y(10**k)), (535, Y(10**k))], '#dddddd')
    text(59, Y(10**k) + 4, '{:,g}'.format(10**k), 'end')
line([(65, Y(30)), (535, Y(30))], '#777777', 'stroke-dasharray="2 3"')
text(531, Y(30) + 13, '30 MB', 'end', 'fill="#555555"')
curves = (
    ('Scan', '#000000', '', lambda r: scan(r, 2272)),
    ('Without STEP', '#e69f00', 'stroke-dasharray="6 3"', lambda r: two_action(r, step=False)),
    ('This protocol', '#0072b2', '', two_action),
    ('Baseline, tag index', '#009e73', '', baseline),
    ('Baseline, tag filter', '#009e73', 'stroke-dasharray="6 3"', lambda r: baseline(r, 'filter')),
)
for i, (name, c, dash, f) in enumerate(curves):
    line([(X(r), Y(m)) for r in rates for m in [MB(f(r))] if m <= 1000], c, 'stroke-width="2" ' + dash)
    x, y = 100 + 150 * (i % 3), 346 + 17 * (i // 3)
    line([(x, y), (x + 22, y)], c, 'stroke-width="2" ' + dash)
    text(x + 27, y + 4, name, 'start')
for l in open(os.path.join(READS, 'run_day.out')):
    if l.startswith('payments'):
        r = float(l.split()[-1])
    for key, c in (('two-action', '#0072b2'), ('baseline', '#009e73')):
        m = re.match(key + r'.*: ([\d.]+) MB a day on the wire', l)
        if m:
            o.append('<circle cx="%.1f" cy="%.1f" r="4" fill="%s" stroke="white"/>' % (X(r), Y(float(m[1])), c))
text(300, 326, 'Payments per second on the network')
text(18, 160, 'MB per day', more='transform="rotate(-90 18 160)"')
text(300, 16, 'Daily traffic of one light wallet', more='font-size="13"')
open(os.path.join(HERE, '../../../notes/wallets/figures/forgetful-wallet-payments-1.svg'), 'w').write(
    '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 576 376" font-family="DejaVu Sans,Verdana,Arial,sans-serif" font-size="11"><rect width="576" height="376" fill="white"/>\n'
    + '\n'.join(o)
    + '\n</svg>\n'
)
