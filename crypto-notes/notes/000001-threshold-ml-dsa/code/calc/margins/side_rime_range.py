"""Rime's margin at 3 of 5 with quantum queries, if step F of proofs/rime-quantum.md takes Small range by the cube, with
no depth: pi^2 (2kQ + n)^3 / (3 * 2^512) behind a program of k calls (proofs/quantum-lift.md, Table 1 and the text under
it). All other terms are the paper's. The sum over the N - f honest parties is that of proofs/rime.md, section 7.

Run: python3 side_rime_range.py
"""
import copy
import os

import _margins as margins

HERE = os.path.dirname(os.path.abspath(__file__))
instances, designs = margins.load([os.path.join(HERE, "_data", f + ".json") for f in ("yardstick", "hidden", "rime-gyre")])
pricers = {name: margins.Pricer(instances, designs, m) for name, m in margins.models().items()}
ENTRY = next(d for d in designs if d["id"] == "rime" and d["model"] == "QROM" and d["setting"]["T"] == 3)


def show(d):
    return ", ".join("%+.2f" % r["margin"] for r in margins.row(d, pricers, None, False).values())


def cube(calls, uses, summed):
    d = copy.deepcopy(ENTRY)
    term = next(h for h in d["hash"] if h["why"].startswith("Pads and corrupt coins"))
    term["log2"] = "log2(%d*9.8697/3) + 3*log2(2*%d*2**Qh + 2**Hn) - 512" % (uses, calls)
    term["root"] = False
    if summed:
        for part in [t["loss"] for t in d["terms"]] + [h["under"] for h in d["hash"]]:
            part["parties"] = "log2(N - f)"
    return d


print("margins at depth 2^40, 2^64")
print("control, the paper's terms (Table 7):", show(ENTRY))
for calls, uses in ((1, 1), (2, 1), (5, 1), (5, 2)):
    print("calls %d, uses %d: %s | summed over honest parties: %s" % (calls, uses, show(cube(calls, uses, False)), show(cube(calls, uses, True))))
