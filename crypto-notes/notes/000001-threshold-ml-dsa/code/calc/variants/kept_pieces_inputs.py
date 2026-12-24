"""Tables A and B of proofs/kept-pieces.md, as messages between parties, for a stock ML-DSA-65 verifier.

Run: python3 kept_pieces_inputs.py

Parties take messages only and make the tests of the tables. Keys are dealt, hashes are logged, trees and paths are real, and a proof is an ideal check of opened rule leaves against a block of masks.
Each play is a move of a lying coordinator beside T - 1 cheaters (one cheater where masks are at stake). It must show nothing under all rules, and its event with the rule of its row dropped.
The game reads the true values of the honest party. It finds the choice of the proof from the log, as it stood when the honest piece opened.
"""
import sys

import _kept_inputs_host_plays as host
from _kept_inputs import World, controls

if __name__ == "__main__":
    ok = []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    for name, part, line in (("the host goes first (Tables A and B)", host, "%s, %d of %d: %d of %d signatures pass the stock verifier"),):
        print(name)
        got = []
        table, idle = part.rows()
        controls(check, table, idle, part.runs(got), World)
        print("   " + "; ".join(line % x for x in got))
        print("   %d rows with %d plays, and %d idle rows" % (len(table), sum(len(x[2]) for x in table), len(idle)))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(0 if all(ok) else 1)
