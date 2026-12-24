#!/usr/bin/env python3
"""The constants in the proof of Lemma N4 of proofs/glaze-centred.md that the third width brings: its two truncations, and the ties of Sample1.
Run: python3 glaze_centred_third.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

Rows and the count of errors are those of glaze_centred_rows.py, which prints the price of an attempt on each row, and glaze_samplers.py prints the chance that a
nonce is drawn again. The term of w is the difference of two runs of that count, with three terms in w and with two. The layout of Sample1 is read from
specs/glaze-centred.md. All three figures are bounds by exact counts. Each has a control that must fail.
"""
import math
import os
import re

import glaze_centred_rows as G

lg, good = math.log2, True


def check(text, holds, control):
    global good
    good = good and holds and not control
    print(("ok   " if holds and not control else "FAIL ") + text)


# A self-adjoint error with entries under one unit is real at a root, so only the real parts of the powers count.
real = [sum(abs(math.cos(math.pi * (2 * k + 1) * t / 256)) for t in range(256)) for k in range(128)]
check("one truncation of a self-adjoint sum: %.2f to %.2f units over the roots, cot(pi/512) = %.2f, three take %.1f of 512; control, 256 units each: %d"
      % (min(real), max(real), G.COT, 3 * max(real), 3 * 256), abs(max(real) - G.COT) < 1e-9 and max(real) < 163 and 3 * max(real) < 489, 3 * 256 < 512)

three, two, wide = G.count(3 * G.COT, 48), G.count(3 * G.COT, 32), G.count(3 * G.COT, 32 + 16 * 2 ** 8)
added = {}
for no, (r, d0) in G.MINE.items():
    if no < 100:
        v1, v2 = r.draw_variances
        for e in (three, two, wide):
            e["info"][r] = (math.sqrt(v1), math.sqrt(v2), math.sqrt(r.omega2), r.b / 10000)
        added[no] = [e["errors"](r)[2] - two["errors"](r)[2] for e in (three, wide)]
top, low = max(added, key=lambda n: added[n][0]), min(x[1] for x in added.values())
check("the third term of w adds at most 2^%.2f to eta_2 on the %d centred rows (row %d); control, this term cut at 88 bits: 2^%.2f or more"
      % (lg(added[top][0]), len(added), top, lg(low)), added[top][0] < 2.0 ** -66, low < 2.0 ** -66)

text = open(os.path.join(G.HERE, "..", "..", "..", "specs", "glaze-centred.md")).read()
text = text[text.index("Sample1(D, V):"):]
strings, lanes, high = (1 + int(re.search(p, text).group(1)) for p in (r"for i = 0\.\.(\d+)", r"for lane p = 0\.\.(\d+)", r"hi = bits [^\n]*r = 0\.\.(\d+)"))
fail = lambda ties: strings * math.comb(lanes, ties) * 2.0 ** (-ties * high)  # a lane ties if its high bits equal those of one threshold
cost = lambda p: p / (1 - p) * 2 ** 14 / (2 ** 14 - 1)  # the condition of no failure, at order 2^14, for which the count of n_0 allows 2^-118.1
check("Sample1: %d strings, %d lanes, %d high bits; four ties in a string 2^%.1f a draw, under the 2^-118.1 that n_0 allows; control, a draw that fails at three: 2^%.1f"
      % (strings, lanes, high, lg(fail(4)), lg(fail(3))), cost(fail(4)) < 2.0 ** -118.1, cost(fail(3)) < 2.0 ** -118.1)
print("all checks and controls hold" if good else "A CHECK OR A CONTROL FAILS")
