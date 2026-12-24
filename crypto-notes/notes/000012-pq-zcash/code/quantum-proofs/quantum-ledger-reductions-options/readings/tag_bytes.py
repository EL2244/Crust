#!/usr/bin/env python3
# Kept bytes, body and calls with tags on key shares, two inputs.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from math import ceil
import classical as D


def leaf(t, s, be, port, col):
    L = D.leaf(t, s, be)
    dc = ceil((17536 + port + 64 * t + 8) / 136) - ceil((17536 + 64 * t + 8) / 136)
    dl = ceil((76 + 2 * s + col) / 8) - ceil((76 + 2 * s) / 8)
    assert 76 + 2 * s + col <= 128
    return L['body'] + port + t * col, L['calls'] + dc, L['lanes'] + 25 * dc + t * dl


for nm, P, t, mul, cv in (('112', D.SETS['112'], 128, 1, 46), ('128', D.SETS['128'], 152, 2.5, 52)):
    Z = dict(P, t=t)
    print(
        nm,
        'classical bits',
        D.bits(Z, 'L'),
        D.bits(Z, 'L', 2**-20),
        'names 30 B',
        D.bits(dict(Z, nm=238), 'L'),
        D.bits(dict(Z, nm=238), 'L', 2**-20),
    )
    R = 7 if nm == '112' else 8
    cut = 2 * (ceil(P['om'] / 8) - (32 if nm == '112' else 34))
    for v, port, col, kept in (('none', 0, 0, 0), ('pairs', 728, 20, 16 * R), ('singles', 632, 36, 32 * R - cut)):
        x = [leaf(t, P['s'], b, port, col) for b in (17, 21, 29)]
        y = [D.seal('U', x[1][2], n, P['lam'], P['nb'], 16, mul) for n in (1024, 128)]
        b = D.form(P) + 6 * P['d'] + kept
        print(
            ' ',
            v,
            [(round(a[0] / 1e3, 1), a[1]) for a in x],
            'block proof KB',
            [round(a[0] / 1e3, 1) for a in y],
            'kept L',
            round(b + y[0][0] / 910),
            'C',
            round(b + y[0][0] / 910 - 6 * (P['d'] - cv)),
            'at 75',
            round(b + y[1][0] / 75),
            flush=True,
        )
