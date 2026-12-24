#!/usr/bin/env python3
"""The values that unit tests of the crate hold as literals, formed again by this reference.

Run: python3 pins.py narrow    src/narrow.rs, the least bounds that pass
     python3 pins.py shaped    src/shaped/tests.rs, five thresholds of the test, and the verdicts of the key check in pairs
     python3 pins.py clear     src/clear/tests.rs, the greatest private coins that respond
Each printed line lists words that stand in a row in the file, and tools/reference.py looks for them there. The inputs
are those of the tests, written here again. test_shaped.py holds the single verdicts of the key check.
"""
import sys
from bisect import bisect
from hashlib import shake_256
from types import SimpleNamespace

import numpy as np

import core
import open_form
import shaped
import stamped
from suites import SUITES, params
from test_shaped import clauses, row


def narrow():
    for seed, k, name, bases in (1, 3, "mixed", [7, 7, 9] * 8), (2, 9, "mixed", [7, 7, 9] * 8), (3, 5, "threes", [3] * 48):
        base = np.array(bases).reshape(1, -1, 1)
        u = np.frombuffer(shake_256(bytes([seed])).digest(256 * k * len(bases)), np.uint8).reshape(k, -1, 256) % base - base // 2
        print(seed, k, name, bisect(range(2**17), False, key=lambda bound: stamped.narrow(SimpleNamespace(K=k, tilt=bound), u)))


def shaped_values():
    P = row("shaped-65", 2, 2)
    t = core.powers(P.places[0].Z << shaped.shift(P), 70, 192)
    print("pinned", *(t[j] for j in (0, 40, 63, 66, 69)))
    check, s, zero, wide, (order, b2, *_) = clauses()
    for why, pair in (("the cap", [("s", "order 116", s, order, 116), ("s", "order 117", s, order, 117)]),
                      ("LogMGF fails", [("s", "order b2", s, order, b2), ("s", "500 b2", s, 500, b2)]),
                      ("the inverse", [("zero 0", "1000 b2", zero, 1000, b2), ("zero 0", "2000 b2", zero, 2000, b2)])):
        print(*(f"check {x[0]} 5 wide {x[1]}" for x in pair), *(str(check(x[2], 5, wide(*x[3:]))).lower() for x in pair), why)


def clear():
    place = params(SUITES["clear-65"], 2, 3).places[0]
    for e, q, blur in (60000000000, 40000000, -300000000), (45000000000, 90000001, 200000000):
        rule = lambda v: open_form.outcome(place, e, q, blur, 0, v, True)
        low, high = 0, 2**64 - 1
        while high - low > 1:
            middle = (low + high) // 2
            low, high = (middle, high) if rule(middle) == open_form.RESPOND else (low, middle)
        print(e, q, blur, low)
        print("rule v rule v 1", rule(low), rule(high))


{"narrow": narrow, "shaped": shaped_values, "clear": clear}[sys.argv[1]]()
