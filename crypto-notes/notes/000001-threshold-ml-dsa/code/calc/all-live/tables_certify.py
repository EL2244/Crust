"""Certified bounds on what the accept tables of code/all-live leak: Xi of proofs/all-live.md, Lemma 3, for each row.

Run: python3 tables_certify.py   (about two minutes)

tables.py computes Xi in double precision, with norms by quadrature and safety factors on its grids. This script takes
the same tables through the certificate of proofs/rime-wider-tables.md (variants/_table_certificate.py), in which the
main term is an interval of integers and each value on a grid is raised by a proved bound on its error. The two share
the masked-sum theorem and the reader of the rows, and no other code. The score lies within 2^-44, as in Lemma 2, and
600 Hermite coefficients are summed. Each logarithm is to the base 2 and is an upper bound, rounded up. The orders are
fractions at or just above those of tables.py, which they also serve, since Xi does not fall as the order grows. The
bits that Games 3, 6 and 9 lose at an advantage of 2^-128 take these bounds for Game 9, at the best of the orders, and
the caps 1.03 and exp(0.08) of Table 2, which this script does not certify. The controls move one entry of a table,
take one hidden party away, coarsen the score and drop the sharper damping.
"""
import importlib
import re
import sys
from fractions import Fraction as Fr
from pathlib import Path

import numpy as np

from _rows import RESERVE, rows

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parent / "variants"))
C = importlib.import_module("_table_certificate")
ORDERS = {91: Fr(9051, 100), 128: Fr(128), 152: Fr(15222, 100), 181: Fr(18102, 100), 256: Fr(256)}
first = {(k, int(t)): (x.split(), int(a), round(float(w), 1)) for k, t, x, a, w in re.findall(
    r"^(\w+) (\d+) of .*\| Xi ([-\d. ]+) \| loss [\d.]+ at order (\d+), whole ([\d.]+)", (HERE / "tables.out").read_text(), re.M)}
bad, gaps = 0, []


def check(text, holds):
    global bad
    bad += not holds
    print(("ok   " if holds else "FAIL ") + text, flush=True)


def table(row, entries=None, eta=44):
    return C.Table(Fr(row["b"], 10**4), row["cells"], entries or row["table"], bits=63, eta=Fr(1, 2**eta), terms=600)


for row in rows():
    T, h, n, gamma = table(row), row["h"], row["n"], 1 - Fr(RESERVE, row["V"])
    printed, order, whole = first[row["kind"], row["t"]]
    each = [T.xi(g, ORDERS.values(), gamma) for g in range(h, n + 1)]
    x = dict(zip(ORDERS, map(C.log2_up, each[0][0])))
    most = {a: max(C.log2_up(v[0][k]) for v in each[1:]) for k, a in enumerate(ORDERS)}
    bits = {a: T.flag(v) * (n * row["K"] * 2**64) for a, v in ORDERS.items()}
    flags = bits[order].up()
    # Lambda is 2^65 Xi + N Q_a f_F at most, ln 2 > 0.6931 and log2(1.03) < 0.0427.
    lost = min((((max((v[0][k] for v in each), key=lambda u: u.hi) * 2**65 + bits[a]) / alpha + Fr(8, 100)) / Fr(6931, 10**4)
                + 128 / alpha + Fr(427, 10**4) + Fr(128, 2**14)).up() for k, (a, alpha) in enumerate(ORDERS.items()))
    gap = float(printed[list(ORDERS).index(order)]) - x[order]
    gaps.append(gap)
    print("%s %d of %d: log2 Xi(%d) %s | at order %d it lies %.2f under the figure of tables.py | %d to %d parties %.2f at most"
          % (row["kind"], row["t"], n, h, " ".join("%.2f" % v for v in x.values()), order, gap, h + 1, n, most[order]))
    sizes = [v[1] for v in each]
    check("log2 D_0 %.2f; log2 (L + L_D / 2) %.2f at most, for %d to %d parties; N Q_a f_F under %.3f"
          % (C.log2_up(T.D0), max(map(C.log2_up, sizes)), h, n, np.ceil(1000 * flags) / 1000),
          5 * T.D0.hi <= 2 * C.ONE and all(v.hi <= C.ONE for v in sizes) and flags < 0.4)
    check("at all five orders the bound is at or under the figure of tables.py, and the bounds for more parties are under it",
          len(printed) == len(ORDERS) and all(most[a] < x[a] <= float(p) for a, p in zip(ORDERS, printed)))
    check("Games 3, 6 and 9 lose %.2f bits at most, where tables.py gives %.1f to one place" % (np.ceil(100 * lost) / 100, whole), lost <= whole)
    if (row["kind"], row["t"]) == ("narrow", 5):
        moved = [v + 2**33 * (k == 201) for k, v in enumerate(row["table"])]
        tried = [C.log2_up(U.xi(g, [Fr(128)], gamma)[0][0]) for U, g in ((table(row, moved), h), (T, 4), (table(row, eta=40), h))]
        check("controls at order 128 rise above the figure %s: an entry moved by 2^-30 %.2f; four hidden parties %.2f; score within 2^-40 %.2f"
              % (printed[1], *tried), min(tried) > float(printed[1]))
    if (row["kind"], row["t"]) == ("stock", 3):
        plain = C.log2_up(T.xi(h, [Fr(128)], 1)[0][0])
        check("control at order 128 rises above the figure %s: with no sharper damping %.2f" % (printed[1], plain), plain > float(printed[1]))
print("orders:", " ".join(str(float(a)) for a in ORDERS.values()))
print("at the orders of Table 1 the bounds lie %.2f to %.2f under the figures of tables.py" % (min(gaps), max(gaps)))
sys.exit(bad > 0)
