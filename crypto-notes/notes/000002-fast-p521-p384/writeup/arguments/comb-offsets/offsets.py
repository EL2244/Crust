#!/usr/bin/env python3
"""The eight-lane comb of the layout file p384_ifma512_base with its offset 128 replaced by each even number from 0 to 256, put to the layout checker.
For a rejected offset the checker names a scalar; the steps are then run on integers to confirm that this scalar makes R = A."""
import copy, json, os, sys
sys.dont_write_bytecode = True
tools = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "proofs", "tools-schedule")
sys.path.insert(0, tools)
from schedule import Schedule
from catalogue import values
base = json.load(open(os.path.join(tools, "schedules", "p384_ifma512_base.json")))
accepted = []
for w in range(0, 257, 2):
    d = copy.deepcopy(base)
    d["tables"][0]["top"] = "%d/2" % w              # multiples of G/2
    d["recoding"]["c"] += (128 - w) // 2            # the offset is taken off the scalar
    S = Schedule(d)
    found = S.decide(16)
    bad = [(i, rel, x) for i, rel, v, xs in found for x in xs if S.scalars(x)]
    if not bad:
        assert all(v == "exact" for _, _, v, _ in found)
        accepted.append(w); continue
    i, rel, x = bad[0]
    assert [a for a, _ in rel] == [1, -1] and values(S, x, i, rel) % S.n == 0      # R - A
    if w % 64 == 0: print("offset %d: rejected, step %d %s, k = %#x" % (w, i, d["steps"][i][0], min(S.scalars(x))))
print("accepted:", *accepted)
