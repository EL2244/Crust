#!/usr/bin/env python3
"""What shorter fixed point costs in Lemma 11 of proofs/glaze.md (the last paragraph on samplers), over Q_a = 2^72 attempts at the order 2^14.
Run: python3 glaze_samplers_short.py   (from code/calc/variants; needs mpmath and numpy; under a minute)

Part 1 splits the last column of glaze_samplers.out, whose forward bounds on errors it loads, into score and centre, on the rows of Tables 3, 3b and 3e. These are worst cases of the
analysis, and the inverse of kappa and phi keep their 96 bits in them. Part 2 rounds the sum of score and dither to a grid of 2^-b nat, with all else exact. A cell of one unit then holds
N or N + 1 points of the grid, and the divergence follows from the share of each kind, which a count over a million cells in a row confirms.
Controls: the split returns the stored column, the programs of Table 9 stay under 0.016 nat, and the grid that Table 9 asks for stays under the price of the dither.
"""
import contextlib
import io
import os
import re
import sys
from math import log2

from mpmath import mp, mpf

HERE = os.path.dirname(os.path.abspath(__file__))
ok = []
def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text)


def load(old=None, new=None):
    text = open(os.path.join(HERE, "glaze_samplers.py")).read()
    assert old is None or text.count(old) == 1
    text = text.replace(old, new) if old else text
    env = {"__name__": "loaded", "__file__": os.path.join(HERE, "glaze_samplers.py")}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text[:text.index("bound = errors(")], env)
    return env


g, kept = load(), load("(2.0 ** -96 if wide else u64) / KAPPA_MIN", "2.0 ** -96 / KAPPA_MIN")
A, QA, gr = g["A"], g["QA"], g["gr"]
split = lambda env, row, wide: [row.honest[-1] * QA * d for d in env["shifts"](*env["errors"](row, wide)[1:3])]
span = lambda xs: "%.3g to %.3g" % (min(xs), max(xs))

print("1. Nats for score; centre | with 64 bits after the point | the same, with 96 bits kept for X^T Sigma_0^-1 n_0 | the programs of Table 9")
stored = open(os.path.join(HERE, "glaze_samplers.out")).read()
column = [float(x) for x in re.findall(r"^ +\d+ of \d+ +\d .* (\S+)$", stored, re.M)] + [float(x) for x in re.findall(r"^ +(?:65|87).* sign \|.* \| (\S+) \| \S+$", stored, re.M)]
rows, whole = g["ROWS"] + gr.TABLE_3B + gr.TABLE_3E, []
for name, table in (("Table 3", g["ROWS"]), ("Table 3b", gr.TABLE_3B), ("Table 3e", gr.TABLE_3E)):
    cells = [[split(env, r, wide) for r in table] for env, wide in ((g, False), (kept, False), (g, True))]
    whole += [sum(x) for x in cells[0]]
    print("   %s | %s" % (name, " | ".join("%s; %s" % (span([x[0] for x in c]), span([x[1] for x in c])) for c in cells)))
print("   score and centre together at 64 bits, over all %d rows: %s" % (len(rows), span(whole)))
check(len(column) == len(rows) and all(abs(a / b - 1) < 0.006 for a, b in zip(whole, column)), "control: the sums at 64 bits return the column of glaze_samplers.out")
check(max(sum(split(g, r, True)) for r in rows) < 0.016 < 1 < min(whole), "control: the programs of Table 9 stay under 0.016 nat, and 64 bits pass one nat on each row")

print("2. Bits of the sum after the point | points in a cell | share of cells with one more: by the fraction; counted | log2 divergence of a score: exact; by fact (ii) | log2 nats over 2^72 scores")
mp.prec = 400
unit, price = mp.log(2) / (3 * 2 ** 37), {}
for bits in (64, 72, 80, 88, 96):
    x = unit * 2 ** bits
    n, f, fixed = int(mp.floor(x)), x - mp.floor(x), int(mp.floor(x * 2 ** 200))
    counted = sum(((i + 1) * fixed >> 200) - (i * fixed >> 200) - n for i in range(10 ** 6)) / 10 ** 6
    exact = mp.log(f * ((n + 1) / x) ** A + (1 - f) * (n / x) ** A) / (A - 1)
    price[bits] = float(mp.log(exact, 2))
    print("   %d | 2^%.1f | %.4f; %.4f | %.1f; %.1f | %.1f" % (bits, mp.log(x, 2), f, counted, price[bits], log2(g["second_order"](A, float(1 / x))), price[bits] + 72))
    ok.append(abs(counted - f) < 1e-4)
check(price[96] < log2(g["d_dither"]) < price[80], "control: at 96 bits, within the 2^-56 of a unit that Table 9 asks, a score stays under the dither's 2^%.1f, and at 80 bits it does not" % log2(g["d_dither"]))
print("all controls hold" if all(ok) else "A CONTROL FAILS")
sys.exit(0 if all(ok) else 1)
