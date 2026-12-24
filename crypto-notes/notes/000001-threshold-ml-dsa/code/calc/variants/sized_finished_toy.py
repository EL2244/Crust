#!/usr/bin/env python3
"""One play for the row on the variant in Table 1a of proofs/glaze-sized-forms.md, on the parties of glaze_finished_toy.py.
Run: python3 sized_finished_toy.py   (from code/calc/variants; needs numpy; about a minute)

A key whose records name the allowance must refuse finished coins, since no step there takes a charge. The play lists the quartets of one pool again and again, under new numbers and with no approved
message, until the attempts pass the cap of 2^17 on the allowance (section 1 of proofs/glaze-sized.md). The caller approves row and set once, and this approval stands for all lists.
Real and ideal parts are those of glaze_finished_toy.py, on numbers in place of forms. The allowance is only the number that the count is held against.
"""
from glaze_finished_toy import *

CAP, QUARTETS = 2 ** 17, 64


class Numbers(Forms):
    def new(n, v, hidden=True): return v % n.p
    def stream(n, key, count, *label): return np.random.default_rng(list(flow(16, key, label))).integers(0, n.p, count).astype(object)
    def show(n, x): return x


class Charged(Signer):
    allowance = True  # the records of the list name the allowance

    @step("makers", "form", "rows", "quartets")
    def task(s, **msg):
        s.need(variant=not s.allowance)
        return Signer.task(s, **msg)


class Bare(Charged):
    allowance = False


def lists(n):
    """The attempts of lists on which honest party 3 opened its secret and all members tossed, and the count of approved messages."""
    w, count = World(n, kind=Charged), 0
    if w.pool(quartets=QUARTETS):
        for i in range(CAP // (4 * QUARTETS) + 1):
            head = w.listed(w.ask("big", BIG, [[g] for g in range(QUARTETS)], approve=not i))
            count += 4 * len(w.ps[3].lists[head[0]]["r"]["blocks"]) if head else 0
            n.leaves.clear()
            [p.lists.clear() for p in w.ps]
    return count, sum(len(p.messages) for p in w.ps)


def signed(n):
    w = World(n, kind=Bare)
    w.pool()
    g, k = w.coin(True)
    r = w.ask("big", BIG, [[g]])
    return w.block(r, w.listed(r), k=k)


if __name__ == "__main__":
    net = Numbers(1)
    (kept, _), (gone, approved), honest = lists(net), lists(Numbers(1, ("variant",))), signed(Numbers(1))
    ok = kept == 0 and {x[1:] for x in net.refused} == {("task", "variant")} and gone > CAP and not approved and honest
    print("attempts on complete lists under the rule: %d; with it dropped: %d, past the cap of %d, on %d approved messages; a key with no allowance releases: %s" % (kept, gone, CAP, approved, honest))
    print("all checks and controls hold" if ok else "FAILED")
    sys.exit(0 if ok else 1)
