#!/usr/bin/env python3
"""Rime's attempts with and without a centred row (ideas/test-hidden/fewer-attempts.md, A centred row beyond Rime; ideas/test-split/rime-shorter.md, A reduced basis).
Run: python3 centred_rime.py

The count is rime() of capped_level.py, from Lemma 10 of proofs/rime.md at 2^64 sessions and 0.63 bit lost, with the widths that send least
in eight rounds after the message. A plain row takes the hint curve of rime/_fit.py. A centred row takes the measured pass of Glaze's rule
(_centred.py) and cells of 10 or 11 bits. It is as wide as the other rows, or it has a width of its own, with 2% on the squared shift for a key check at three widths.
No suite of Rime has such rows and no key check ran on them, so the figures are estimates. The rows of the suites (rime/_table.py) are the control.
"""
import importlib
import sys
from math import comb

import capped_level as C

table = importlib.import_module("_table")
SH = C.SH
# the table, T, N and the law of a rest in _capped_local_keys.json, as capped_level.py takes it
SIZES = [("STOCK_65", 2, 3, "u2_3_2"), ("STOCK_65", 3, 5, "u3_5_3"), ("STOCK_65", 5, 5, "u1")] + [(r.name, r.t, r.n, None) for r in table.rows("ESTIMATES_65")]


def attempts(name, t, n, law, centred, longer=1.0):
    """With estimates, the squared length of a rest is in units of the variance that a piece keeps."""
    r = table.row(name, t, n)
    var = r.var if law else [SH.Pieces(t, n).kept(r.var[b], r.more[b] / s or None, r.more[4 + b] / s or None) for b, s in ((0, 1), (1, 16))]
    m = SH.even(t, n) if law else SH.with_estimates(r)
    return C.rime(t, m * longer**2, t * comb(n, t), law, 64, 0.63, [v**0.5 for v in var], centred=centred)[3]


print("pieces, T of N | mean attempts: the suite's row; this count, plain; with a centred row; with a third width | saved against the plain count")
gaps, longer, saved = [], [], []
for size in SIZES:
    r = table.row(*size[:3])
    row, plain, even, third = r.M**r.t / r.c, attempts(*size, False), attempts(*size, "even"), attempts(*size, True)
    gaps.append(plain / row - 1), longer.append(attempts(*size, False, 1.1) / row - 1), saved.append((100 - 100 * even / plain, 100 - 100 * third / plain))
    print("%s, %s | %.1f; %.1f; %.1f; %.1f | %.0f%%; %.0f%%" % ("stock" if size[3] else "with share estimates", r.cell, row, plain, even, third, *saved[-1]))
print("a centred row saves %.0f to %.0f%% of the attempts, and %.0f to %.0f%% with a third width" % tuple(f(x[j] for x in saved) for j in (0, 1) for f in (min, max)))
C.check("the plain count lies within 15%% of each row: %+.0f to %+.0f%%" % (100 * min(gaps), 100 * max(gaps)), max(map(abs, gaps)) < 0.15)
C.check("control: on shares longer by a tenth it leaves this range, up to %+.0f%%" % (100 * max(longer)), max(longer) > 0.15)
sys.exit(0 if all(C.checks) else 1)
