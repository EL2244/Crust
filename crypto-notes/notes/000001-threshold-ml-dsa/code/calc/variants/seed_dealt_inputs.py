"""Tables of inputs of proofs/seed-engine-dealt.md and proofs/wedge-dealing.md, on residues.

Run:  python3 seed_dealt_inputs.py

Holders, dealers of keys, a publisher and a coordinator take messages only. Points, values and checks lie in one prime field of 32,003 elements.
Runs for pair keys are one ideal step, ties are rows, and the link is not run. Each move is made under all rules, and with the rules of its row dropped.
The key is two residues s1 and s2, and an item is one residue x, so a sum over its places is one value. After the message x - c s2 opens, with c from the last digest and the message. Top and approvals are not run.
"The key" means that the view fixes s2. The solver is sound and not complete, so a move that fails is no evidence of secrecy.
Where a row drops the test that a key or wire is held, a party reads what it lacks as zero. Past a bound on g a deal has no sharing, and runs at the degree M - g.
Callers admit and name what the play gives them, under the tests of Table A. Two rows run apart, on the true moduli q and q' (_dealt_inputs_rings.py).
"""
import sys

import _dealt_inputs_plays as A
import _dealt_inputs_rows as B
import _dealt_inputs_wedge as W
from _dealt_inputs_values import World
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


rows, idle = A.ROWS + B.ROWS + W.ROWS, A.IDLE + B.IDLE + W.IDLE
controls(check, rows, idle, B.HONEST + W.HONEST, World)
print("%d rows with %d plays, and %d idle rows with %d plays" % (len(rows), sum(len(r[2]) for r in rows), len(idle), sum(len(r[2]) for r in idle)))
sys.exit(1 if bad else 0)
