# Node sizes, round errors and bits of the extraction bound, optimised over read parameters, by digest length.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import *

for n in six():
    print(
        n['nm'],
        'calls',
        n['calls'],
        'room',
        n['room'],
        'body',
        n['body'],
        'col',
        n['col'],
        n['colc'],
        'words',
        n['wc'],
        'l',
        n['l'],
        't',
        n['t'],
        'm2',
        n['m2'],
        'k2',
        n['k2'],
        'a*',
        n['a'],
        'Theta',
        n['Th'],
        'bits',
        ['%.1f' % y for y in n['e']],
        n['b'],
    )
A = six()
B = six() + eight()
f = lambda b: '%.2f (a0 %.3g, delta %.4f, %s %s)' % (b[0], b[1], b[2], b[3], b[4])
for sig in (32, 56, 60, 62, 64):
    print(sig, 'log B a node', 6 * sig + 49)
    for lab, nd, kw in (
        ('payments, no seal', A, {}),
        ('seal', A, dict(use=64, seal=1)),
        ('seal, truncated', A, dict(use=sig, seal=1)),
        ('seal, truncated, sizes only', A, dict(use=sig, seal=1, h=0)),
        ('seal, truncated, error 2^-20', A, dict(use=sig, seal=1, goal=2.0**-20)),
        ('seal, sizes only', A, dict(use=64, seal=1, h=0)),
        ('seal, truncated, with four slots', B, dict(use=sig, seal=1)),
        ('one type, no seal', A[1:2], dict(own=1)),
        ('one type, W*=W', A[1:2], dict(own=1, use=64)),
    ):
        print('  ', lab, f(best(nd, sig, **kw)), flush=True)
print(64, 'seal, anchors truncated to 62 bytes', f(best(A, 64, use=62, seal=1)), flush=True)
for lab, kw in (
    ('h256', dict(h=256)),
    ('N65535,h256', dict(N=65535, h=256)),
    ('Delta2^11', dict(Delta=2**11)),
    ('Delta2^13', dict(Delta=2**13)),
    ('Delta2^23', dict(Delta=2**23)),
    ('Delta=T', dict(Delta=-1)),
):
    print(
        62,
        lab,
        'no seal',
        f(best(A, 62, **kw)),
        'W*=W',
        f(best(A, 62, use=64, seal=1, **kw)),
        'W*=W\'',
        f(best(A, 62, use=62, seal=1, **kw)),
        flush=True,
    )
for lab, T, par, kw in (
    ('payments, no seal', 115.9, (2**-10, 2**-7, (16, 8, 2), (0.16, 0.2, 0.64)), {}),
    ('seal, truncated', 114.0, (2**-8, 2**-8, (8, 4, 2), (0.08, 0.12, 0.8)), dict(use=62, seal=1)),
):
    p = {}
    e = err(2.0**T, A, 62, *par, 8190, 64, parts=p, **kw)
    print(lab, T, 'error %.3f wbar %.2f' % (e, p['wb']), {a: round(float(c), 2) for a, c in p['any two'].items()})
    print(sorted(((round(float(v), 3), a) for a, v in p['ch'].items()), reverse=True)[:10])
