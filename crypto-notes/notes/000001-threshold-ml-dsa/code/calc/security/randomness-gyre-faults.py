"""Faults in Gyre under the dealt sharing of zero (security/randomness-faults.md: the dealt form, and the rows on Gyre).

Run:  python3 randomness-gyre-faults.py   (a few seconds)

The parties are those of variants/gyre_options_inputs.py, whose head says what is real and what is ideal. They deal the zeros of Table A in proofs/gyre.md from the keys that links carry.
Its field and vectors are small, and no move here depends on their size. The record has N = 7, T = 5 and f = 2, and party 7 is corrupt.
Once a batch has locked, a fault shows the values that a row names from the memory of one member, and no others. These members also keep the stored share, the zeros and the dealt keys, so no row stands for a fault that shows all memory. The judge compares the value at 0 with the key that honest holders share.
"""
import importlib
import sys
from pathlib import Path

import numpy as np  # noqa: F401  (the modules of ../variants need it)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_gyre_options_plays")).items() if not k.startswith("_")})


def play(form, link, same_batch=False):
    """Members 1 and 2 show the share that they sign with, and their link seed if link is set. The seed and the recorded dealing give the member's points of the zeros."""
    g = Game(World(1), form, (7, 5, 2), (7,))
    pts = dict(g.stolen(g.make()))
    b = g.signing()
    for l in (1, 2):
        b = b if same_batch or l == 1 else g.signing()
        assert b.x[l].stage == "locked"
        pts[l] = b.x[l].fresh_share
        if link:
            b.log[l] = [x for x in b.log[l] if x[0] in ("listed", "test")]
            pts[l] = (pts[l] - b.shadow(l, b.x[l].e["link"]).zeta) % p
    if same_batch:
        pts[7] = b.x[7].fresh_share
    return same(at0(pts), g.truth())


bad = False
for kind, text, got in (("event", "no dealt zero, faults in two batches show the share", play((), False)),
                        ("control", "dealt zero, faults in two batches show the share of the batch alone", play(("zero",), False)),
                        ("event", "dealt zero, these faults also show the link seed", play(("zero",), True)),
                        ("event", "dealt zero, both faults in one batch show the share of the batch", play(("zero",), False, True))):
    bad |= got != (kind == "event")
    print("%-7s | %s | %s%s" % (kind, text, "the key" if got else "no key", "" if got == (kind == "event") else " | UNEXPECTED"))
sys.exit(bad)
