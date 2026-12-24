"""Seeds from hashes for larger groups: parties that take messages, and plays on four sets of rules, named A to D here.

Run:  python3 larger_seeds_inputs.py   (about two minutes)

Set A is on coverings, sets B and C on a bound on delay, and set D on the side agreement. The parties run the steps and tests of the sets.
Hashes, signatures, ML-KEM, finality on the chain and the test of a value are ideal, a written schedule carries the messages, and one prime field holds all values.
A seed opens if it follows, by rank, from what the adversary has seen. Each play must fail under all rules and work with the rules of its row dropped.
Idle rows hold moves that fail in both cases. A limit is a move outside the model that works under all rules. The rows after set D are on three limits, with reads of records, keys and secrets in _larger_seeds_leaks.py.
"""
import sys

import _larger_seeds_cover as cover
import _larger_seeds_delay_plays as delay
import _larger_seeds_side_plays as side
from _hash_seeds_parts import SeedNet, controls, limits, report

check, bad = report()
for part, make in ((cover, cover.CoverNet), (delay, SeedNet), (side, SeedNet)):
    controls(check, part.TABLE, part.IDLE, part.HONEST, make)
    limits(check, getattr(part, "LIMITS", ()), make)
    print("%d rows with %d plays, %d idle rows with %d plays" % (len(part.TABLE), sum(len(r[2]) for r in part.TABLE), len(part.IDLE), sum(len(r[2]) for r in part.IDLE)))
sys.exit(1 if bad else 0)
