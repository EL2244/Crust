"""Bars of two curves side by side, for the figures that compare backends."""
import csv, os
from kit import *
RESULTS = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../bench/results')
CURVES = ('P-384', 'P-521')
HUE = {'ref': P['g3'], 'scalar': P['g1'], '128': P['blue'], '256': P['orange']}      # by register width
def builds(processor):
    """microseconds of back-to-back calls in the run builds of small.csv: value(library, curve, operation)"""
    D = {(r['library'], r['curve']): r for r in csv.DictReader(open(RESULTS + '/small.csv')) if (r['run'], r['processor'], r['scenario']) == ('builds', processor, 'warm') and r['compiler'] in ('', 'gcc')}
    return lambda lib, curve, op: float(D[lib, curve][op])
def panel(s, y, name, rows, value, scale, show, x=(150, 312)):
    """rows: label, library, width; returns the next y and the words for the alt text"""
    s.rule(y); s.text(24, y + 25, name, size=17, bold=True)
    for xx, curve in zip((max(x[0], 24 + 9.2 * len(name) + 12), x[1]), CURVES): s.text(xx, y + 25, curve, size=15.5, color=P['sub'])
    for i, (label, lib, width) in enumerate(rows):
        yy = y + 36 + 24 * i
        s.text(24, yy + 15, label, size=15.5, color=P['sub'] if width == 'ref' else P['ink'])
        for xx, curve in zip(x, CURVES):
            v = value(lib, curve); s.rect(xx, yy + 3, v * scale, 14, fill=HUE[width]); s.text(xx + v * scale + 5, yy + 15, show(v), size=15.5, color=P['sub'])
    return y + 44 + 24 * len(rows), name + ": " + ", ".join(f"{label} {' and '.join(show(value(lib, c)) for c in CURVES)}" for label, lib, _ in rows)
micro = lambda v: f"{v:.0f}" if v >= 99.95 else f"{v:.1f}"
