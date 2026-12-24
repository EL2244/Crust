#!/usr/bin/env python3
"""The weight w of Lemma 3 in proofs/glaze-joined-quantum.md, with all totals far, on the rows for small groups (proofs/glaze-lasting-quantum.md),
with rows 157 and 158.
Run: python3 lasting_quantum_far.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes)

Controls: the count returns the stored value of row 221, and a level that is lower by 0.05 passes the bound.
"""
import glaze_wide_cut as wide
from _glaze_groups import *
from lasting_falls_middle import NEW


def weight(r, less=0.0):
    return wide.heavy(wide.Cut(r).cases(r.level / 1000 - less, r.chain, r.big_b * sqrt(r.t - 1) / 40), 0)


if __name__ == "__main__":
    text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "glaze_wide_cut.out")).read()
    stored = float(next(x for x in text[text.index("1. Printed level"):].split("\n") if x.startswith("221 ")).split(" | ")[3])
    own, low = weight(next(r for r in wide.NARROWER if r.no == 221)), weight(next(r for r in ROWS if r.no == 142), 0.05)
    found = {r.no: weight(r) for r in [*ROWS, *NEW]}
    ok = ceil(1000 * own - 1e-9) / 1000 == stored and low > 0.35 and max(found.values()) <= 0.34 and max(found[r.no] for r in NEW) < 0.33
    print("controls: row 221 gives %.3f (stored %.3f, rounded up); row 142 at a level lower by 0.05 gives %.2f" % (own, stored, low))
    print("w with all totals far: " + ", ".join("%d %.3f" % x for x in found.items()))
    sys.exit(0 if ok else 1)
