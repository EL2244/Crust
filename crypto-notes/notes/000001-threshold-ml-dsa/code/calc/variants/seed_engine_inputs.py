"""Plays on Tables A to C of proofs/seed-engine.md (the forms of the engine on seeds that have no crate), on the order of the two coins of the link and on reports, with parties that take messages.

Run: python3 seed_engine_inputs.py

Set-ups, name, Join, pads, chain, link, folds, Verdict and step 8 by blinds are real, over GF(2^320), GR(16, 260) and F_(q^11), with SHAKE256 for F. Runs for pair keys, seeds for coins and links of dealers and reports are ideal.
Key generation for reports and the honest runs that sign have the full size of ML-DSA-65. Other programs are small: on cores and for leaders the key has twelve values and the challenge is a number, and a coin has four bits.
Of the base rows only the tests on salts, approvals, order, marks, roles, forms and carried wires run, and no address is tested. A profile with no sum runs no link.
Each play fails under all rules, and at least one play of a row works with the rules of this row dropped. Idle rows are rules whose drop showed nothing.
"""
import sys

import _seed_inputs_coins as D
import _seed_inputs_cores as C
import _seed_inputs_leaders as E
import _seed_inputs_plays as A
import _seed_inputs_reports as R
from _inputs_kit import Net, controls

bad, parts = [], [A, C, D, E, R]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


table, idle, honest = ([x for m in parts for x in getattr(m, name)] for name in ("table", "idle", "honest"))
controls(check, table, idle, honest)
C9, NAME = C.C9.split(", "), C.NAME.split(", ")


def refusals(play, seed, drop):
    net = Net(seed, drop)
    return bool(play(net)), {r for _, _, r in net.refused}


check("with C9 and its copy on cores dropped, a block from another admitted set-up meets no refusal, and s2 shows only if the adversary is handed the seeds under it",
      all(refusals(C.moved(how, handed), i, C9) == (handed, set()) for i, how in enumerate(("out", "into")) for handed in (False, True)))
check("the block of a dealt key is refused if either test stays", all(refusals(C.moved("dealt"), i, a) == (False, {b[0]}) for i in range(2) for a, b in ((C9, NAME), (NAME, C9))))
check("limit: the seeds in f + 1 stores give the block of a recorded batch and then s2, and those in f stores do not", C.stores(Net(0), (1,)) and not C.stores(Net(0), ()))
check("limit: the seeds in f + 1 stores give each blind, and 40 false products pass Verdict, and those in f stores do not", C.blinds(Net(0), (1,)) and not C.blinds(Net(0), ()))
check("limit: under all rules one cheater fails a batch, burns the block that it carries, and fails a set-up", C.spoils(Net(0)))
check("limit: under all rules the coordinator alone lets one holder of five pass key generation", [j for j, kid in R.one_passes(Net(0))[1].items() if kid] == [1])
print("signatures that OpenSSL accepted, of attempts: " + ", ".join("%d of %d signers %d of %d" % x for x in A.SIGNED))
print("%d rows with %d plays, %d idle rows with %d plays; %d checks fail" % (len(table), sum(len(r[2]) for r in table), len(idle), sum(len(r[2]) for r in idle), len(bad)))
sys.exit(1 if bad else 0)
