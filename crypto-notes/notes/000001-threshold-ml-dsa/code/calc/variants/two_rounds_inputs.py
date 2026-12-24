"""Moulin in two rounds on messages (proofs/moulin-two-rounds.md, Table 1 and the runs that section 2 counts).
Beside the plain form it also plays, on shared code, a form with helpers (its steps H1 to H5), any T of N and a scaled window.
A label begins with A for a rule on preparing a batch, B for a rule of the rounds, and scaled or e = 2 for the plays named so.

Run:  python3 two_rounds_inputs.py   (about seven minutes)

Parties sign under an ML-DSA-65 key at the widths, noise, window and Pick of majority Moulin. Real: deals in small fields with packing, both expanded coins, the tests of fit and of lanes,
the switch, the link at 768 repetitions, tags and echoes, H3 and H5, the true opening of D, P5 to P7, both rounds, locks, the walk, reclaim, End with the replay, and the verifier of the
package cryptography. Ideal: the key with its shares, the batch of majority Moulin with its check and outputs (the scaled coin among them), the entry of the key and the opening of w.
M has seven primes with prime fields, H5 multiplies in the field of five values modulo P, a label has 8 lanes for each prime, a seed two values, and the coin of the true opening one value.
The digest holds no dealt point, but in the lines that say so, where it holds a hash of each private part of P1, H1 and P5.
The rules that show only in extensions of the fields of M run in a small world of linear forms. Sets that prepare have no gaps, so ranks are indices, and counts of attempts are free.
"""
import math
import os
import sys

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")

import _two_rounds_fields as fields
import _two_rounds_more as more
import _two_rounds_moves as moves
import _two_rounds_online as online
import _two_rounds_scaled as scaled
from _two_rounds_lead import World, controls

bad, parts = [], (moves, fields, scaled, online, more)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


table, idle = sum((x.TABLE for x in parts), ()), sum((x.IDLE for x in parts), ())
controls(check, table, idle, sum((list(x.HONEST) for x in parts), []), World)
print("rows with a play: %d, with %d plays; idle rows: %d" % (len(table), sum(len(x[2]) for x in table), len(idle)), flush=True)
check("in %(lists)d honest lists %(opened)d attempts opened, %(freed)d of them freed before; %(accepted)d were accepted, and the stock verifier took %(verified)d signatures" % online.COUNT, online.COUNT["verified"] > 0 and online.COUNT["freed"] > 0)
check("scaled window: %(opened)d attempts opened, %(accepted)d were accepted, the stock verifier took %(signed)d, and %(void)d were void" % scaled.COUNT, scaled.COUNT["signed"] > 0)
check("scaled window: the law lies within 2^-41 of a multiple of e^theta in all %d settings, with a largest gap of 2^%.1f on a grid of theta and of places in a cell" % (len(scaled.GAP), math.log2(max(scaled.GAP))), max(scaled.GAP) < 2**-41)
sys.exit(bool(bad))
