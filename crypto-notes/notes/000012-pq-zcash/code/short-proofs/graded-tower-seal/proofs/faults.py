#!/usr/bin/env python3
"""faults.py GRADED CIRCUITS WORK [JOBS] : plants one fault in the graded tower's circuit file, lets the compiler and the advice adapt,
and lists the parts of relSpread that refuse the result. GRADED is the compiled Graded.lean. The comparison with the digest is off."""

import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + "/../../../systems/proof-tower-machine-checks")
import mutants as m
from mutants import (
    FOLD_BITS,
    LINEAR,
    POINT_BITS,
    PRODUCTS,
    QUERIES,
    at,
    batch_format,
    drop_row,
    env,
    single,
    text,
    top_level,
)

m.TEXT = HERE + "/graded.txt"
m.PARTS = [p for p in m.PARTS if p not in ("checkP", "checkAsk", "words")] + ["margins", "gapped"]
m.MUTANTS = {
    "nothing": {},
    "V opens 25 columns": text("V cb=1 t=26", "V cb=1 t=25"),
    "S opens 26 columns": text("S cb=1 t=27", "S cb=1 t=26"),
    "V grinds one bit less at the points": text("gq=17", "gq=16"),
    "S grinds one bit less at the points": text("gq=15", "gq=14"),
    "V has margin 7": text("id=8 margin=8", "id=8 margin=7"),
    "V's program skips grinding": env(SKIP_V="grinding"),
    "the batch has margin 7": text("tiles=25 margin=8", "tiles=25 margin=7"),
    "the batch opens one column fewer at level 0": at("batch", batch_format, 4 * (26 + QUERIES), lambda x: x - 1),
    "the batch opens one column fewer at level 3": at("batch", batch_format, 4 * (26 + 24 + QUERIES), lambda x: x - 1),
    "the batch grinds one bit less at the points of level 0": at(
        "batch", batch_format, 4 * (26 + POINT_BITS), lambda x: x - 1
    ),
    "the batch grinds one bit less at the folds of level 1": at(
        "batch", batch_format, 4 * (26 + 8 + FOLD_BITS), lambda x: x - 1
    ),
    "format 0 opens one column fewer": at("top", top_level, 0, 0, QUERIES, lambda x: x - 1),
    "format 6 opens one column fewer": at("top", top_level, 6, 3, QUERIES, lambda x: x - 1),
    "format 0 grinds one bit less at the folds of level 1": at("top", top_level, 0, 1, FOLD_BITS, lambda x: x - 1),
    "no bounds on anchors": env(BOUND=""),
    "bounds without their constraints": env(DEL="41"),
    "no check of the item hash": env(DEL="40"),
    "S without one linear constraint": at("circuits", drop_row, "S.circ", single(LINEAR), 0.5),
    "S without one repeated product": at("circuits", drop_row, "S.circ", PRODUCTS, 0.5),
    "other branch": text("branch 1", "branch 2"),
}

if __name__ == "__main__":
    os.environ["BOUND"] = "1"
    m.main(*sys.argv[1:])
