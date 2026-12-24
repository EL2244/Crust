#!/usr/bin/env python3
"""A play for the second and one for the third row of Table 1 of proofs/glaze-sized-samples.md, on the parties of lasting_samples_toy.py.
Run: python3 sized_samples_toy.py   (from code/calc/variants; needs numpy; a few seconds)

A key whose records name the allowance must refuse these sessions, since no step there takes a charge. The constant of a score must come from the record and not from a message.
Real and ideal parts are those of lasting_samples_toy.py. A field of the net stands for the variant in the records, four attempts stand for the allowance after a start, and one added constant stands for C_t.
"""
import sys

import _lasting_samples_session as session
import lasting_samples_toy as toy
from lasting_samples_toy import *

START, plain, less = 4, session.relation, [0]  # the allowance after a start, in attempts
session.relation = lambda v, rot, score, *more: plain(v, rot, (score - less[0]) % P, *more)


def lowered(by, f):
    less[0] = by
    try:
        return f()
    finally:
        less[0] = 0


class Sized(Holder):
    constant, lie = {}, 0

    @step("S", "form", "opened?")
    def start(s, **msg):
        s.need(no_allowance=not getattr(s.net, "allowance", False))
        return Holder.start(s, **msg)

    def proof_to(s, h, **more): return lowered(s.lie, lambda: Holder.proof_to(s, h, **more))

    @step("group", "hand", "proofs?", "constant?")
    def accept(s, constant=None, **msg):
        s.constant = {} if s.uses("numbers of the record") else constant or {}
        return Holder.accept(s, **msg)

    def form_of(s, j, pub, hand):
        test = Holder.form_of(s, j, pub, hand)
        return lambda: lowered(s.constant.get(j, 0), test)


toy.Holder = Sized


def listed(n):
    """Four sessions with no approved message. Party 0 counts two attempts in each session where it opens its secret."""
    n.allowance = True
    return 2 * sum(Run(n, [0, 4, 5], until="toss1").sent("toss1") is not None for _ in range(4)) > START


def other_constant(n):
    """Party 4 raises its score and proves it under a constant that the call names."""
    def score(r, out):
        raise_score(r, out)
        r.p[4].lie = 1
    return called(n, score=score, **{"to accept": lambda r, i, m: dict(m, constant={4: 1})})[1]


if __name__ == "__main__":
    ok = all(honest(S)(base.Strict(i)) for i, S in enumerate(([0, 1, 2], [0, 4, 5])))
    print("honest runs on a key with no allowance end well: %s" % ok)
    for rule, text, play in (("no allowance", "attempts pass the allowance with no approved message", listed), ("numbers of the record", "a false score passes under a constant from the message", other_constant)):
        net = base.Strict(1)
        kept, gone = play(net), play(base.Strict(1, (rule,)))
        ok = ok and gone and not kept
        print("%s: %s under the rule, refused at the test %s, and %s with it dropped" % (text, bool(kept), ", ".join(sorted({r for _, _, r in net.refused})), bool(gone)))
    print("all checks and controls hold" if ok else "FAILED")
    sys.exit(0 if ok else 1)
