"""Helped Gyre with reuse of nonces: three clauses of rule 4 (proofs/gyre-helped.md, section 7), each dropped alone, at the sizes of ML-DSA-65.

Run: python3 attacks-gyre-helped-reuse.py
The parties are those of variants/gyre_variants_inputs.py, with the same real and ideal parts: five helpers that also hold the key, at 2 of 5 with two slots. Party 0 and the coordinator are corrupt.
These parties strike the mark of a donor before their first message. The script adds the late form, in which a helper does so once rid is fixed.
The coordinator claims a central psi' in round 2, which passes (T1) to (T3), so that psi opens in each attempt that it picks. The first two plays take two approved messages.
A slot told as void stands for all its squares and cubes told as zero, which makes its fresh xi and l, R, the masks and u public. One zero alone voids a slot and leaves them secret.
The refusals listed are those of honest helpers. The test named form is the missing mark at start, and the echo or the check at done.
"""
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need it)
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
toy, lead = importlib.import_module("_gyre_variants_plays"), importlib.import_module("_gyre_variants_lead")
Q = toy.Q


class Run(toy.Run):
    def start(s, donors):
        late = not s.keeps("strike first")
        held = {d: s.host.marks[d] for _, _, d in donors if d in s.host.marks}
        out = super().start(donors=donors)
        if late and out is not None:
            s.host.marks.update(held)
        s.late = list(held) if late else []
        return out

    def names(s, nonces):
        for d in s.late:
            s.host.marks.pop(d, None)
        return super().names(nonces=nonces)


class Paused(toy.Batch):
    """A batch whose first messages have been asked for. between runs before the nonces return to the helpers."""

    def __init__(b, K, donors, between):
        first = Run.names

        def names(s, nonces):
            Run.names = first
            between()
            return first(s, nonces)
        Run.names = names
        try:
            super().__init__(K, 1, donors)
        finally:
            Run.names = first


lead.Run = Run


def answer(attempts, msg, slot=0):
    a = next((x for x in attempts if x.name[2] == slot), None)
    return a if a and a.one(msg) and a.two() and a.half(np.full(a.r.nw, Q // 2)) else None


def start(net):
    """A key, and a batch whose attempt in slot 0 is closed and freed."""
    net.ring = toy.FULL
    K = toy.Key(net, "reuse")
    b = toy.Batch(K)
    a, side = b.hand()
    assert toy.freed(a)
    return K, b, (0, 0, a.mark), side


def two_tasks(net):
    """Two tasks name one donor. The second starts after the first messages of the first, and before its rid."""
    K, _, d, _ = start(net)
    inner = []
    outer = Paused(K, [d], lambda: inner.append(toy.Batch(K, 1, [d])))
    return toy.pair(K, answer(outer.hand(), b"first"), answer(inner[0].hand(), b"second"))


def one_task(net):
    """One task names a donor for two groups."""
    K, _, d, _ = start(net)
    got = toy.Batch(K, 2, [d, (1,) + d[1:]]).hand(groups=(0, 1))
    return toy.pair(K, answer(got[:2], b"first"), answer(got[2:], b"second"))


def unlike(net):
    """Slot 1 has shown its psi. Helpers 3 and 4 are told of no donor, and all are told that both slots are void, so D shows two sums of the old points of helpers 0, 1 and 2.
    The batch then fails its check. The point of helper 0 and these sums fix the old polynomial, and with it the nonce of slot 1. Under the rule the names of the batch differ, so its covers do not cancel."""
    K, b, d, side = start(net)
    side = answer([side], b"first", 1)
    c = toy.Batch(K, 1, [d], np.ones((1, 2), np.int64), {3: dict(donors=[]), 4: dict(donors=[])})
    lag, at, slots = toy.lag, toy.at, toy.slots
    w = [[sum(lag(at(range(5)), -z)[j] * lag(slots(2), j + 1)[0] % Q * lag((1, 0, -1), j + 1)[n] for j in (0, 1, 2)) % Q for n in range(3)] for z in (0, 1)]
    own = (b.p[0].out[0, "xi"] - b.p[0].out[0, "l"]) * toy.I8 % Q
    A = K.r.A(K.rho)[:5].transpose(2, 0, 1)
    high = lambda z: K.r.back(np.stack([toy.solve(A[p], v) for p, v in enumerate(K.r.fwd((c.told[1][z][:1280] * toy.inv(16) - toy.G2) % Q).T)], 1)) + toy.Y0
    y = [(high(z) - w[z][0] * own) % Q for z in (0, 1)]
    return toy.cut(K, side, toy.mix(toy.solve(np.array([x[1:] for x in w]).T, np.array([0, 1])), y))


bad = False
for rule, play in (("strike first", two_tasks), ("donors distinct", one_task), ("donors in rid", unlike)):
    for drop in ((), (rule,)):
        net = toy.World(1, drop)
        won = bool(play(net))
        bad |= won != bool(drop)
        print("%-15s | %-9s | %s | refusals: %s" % (rule, "dropped" if drop else "all rules", "the key" if won else "no key", ", ".join(sorted({"%d: %s at %s" % (who[1], r, step) for who, step, r in net.refused if who[1]})) or "none"), flush=True)
sys.exit(bad)
