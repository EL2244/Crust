"""Pingo in two rounds (proofs/pingo-two-rounds.md), with parties that take messages and make the tests of Tables A to C.

Run: python3 two_round_pingo_inputs.py   (about five minutes)

Real: seeds of groups, pads, integer masks, all equations with their folding, toss, verdict, fields for the primes 3 and 5, tables, rows, nonces on a class, commitments, coin, chain, locks, marks and showings.
Ideal: key generation, the set-up of group keys and the engine for the bits. Rows lie in the prime field. The first honest run and the plays marked (true size) are ML-DSA-65 on the row for four sets, under
the stock verifier. The others run at degree 16.
"""
import os
import sys

os.environ["OMP_NUM_THREADS"] = os.environ["OPENBLAS_NUM_THREADS"] = "1"
from _inputs_kit import controls
from _two_round_lead import World, signs
from _two_round_plays_lists import list_idle, list_table
from _two_round_plays_more import more_idle, more_table
from _two_round_plays_pool import pool_idle, pool_table

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def anew(n): return signs(n, 3, (8,), 3) and n.K[1].restart() and n.K[4].restart() and signs(n, 3, (8,), 3)


honest = [lambda n: signs(n.start("true"), 8, (8, 8), 5), lambda n: signs(n.start("four"), 8, (4,) * 6, 3), lambda n: signs(n.start("turns"), 8, (6, 6), 4), lambda n: signs(n.start("all"), 8, (6, 6), 4),
          lambda n: signs(n.start("helped"), 8, (10,), 4), lambda n: anew(n.start("four"))]
print("Honest runs: 8 signatures at the true size; at degree 16 8 on six active sets, 8 with three active of five among seven, 8 with all active, 8 with helpers, and 6 around a restart")
table, idle = pool_table + list_table + more_table, pool_idle + more_idle + list_idle
controls(check, table, idle, honest, World)
further = {"list in the name": "verdict", "indices in the toss": "list in the name", "own early entries": "verdict", "own late messages": "verdict", "entries in the view": "late entries in the first call",
           "new first digest": "new seeds for each listing", "one answer of another signer": "new seeds for each listing",
           "attempt in the shift": "step 9 once", "second digest in the accept stream": "locks", "an answered list": "place of the seed"}
kept = {"entries in the toss": "verdict"}      # lst stops split lists at Verdict only
for rules, text, plays in idle:
    seed = len(plays) - 1
    if rules in further:
        more = further[rules].split(", ")
        check("control: the last play without %s works once these are dropped too, and fails with them alone: %s" % (text, further[rules]), plays[-1](World(seed, rules.split(", ") + more)) and not plays[-1](World(seed, more)))
    elif rules in kept:
        check("no control for %s: the last play works with this rule kept and these dropped: %s" % (text, kept[rules]), plays[-1](World(seed, kept[rules].split(", "))))
    else:
        check("no control for %s (see the row on locks)" % text, rules in ("step 7 once", "length of the list"))
print("%d rows with %d plays, and %d idle rows with %d plays" % (len(table), sum(len(x[2]) for x in table), len(idle), sum(len(x[2]) for x in idle)))
sys.exit(1 if bad else 0)
