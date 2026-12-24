#!/usr/bin/env python3
"""Section 5 of specs/glaze-lasting-samples.md: the set-up, on the insecure engine, keys and seeds of the tests.

Run: python3 stores.py FILE   for setup.txt of ../vectors. It forms each line and exits 0 if all agree.
"""
import os
import sys

GLAZE = os.path.dirname(os.path.abspath(__file__)) + "/../.."
sys.path.append(GLAZE + "/lasting/reference")
from set_up import *
import sampled
from sampled import Q2, S, X


class Form(sampled.Form):
    def __init__(f, *head):
        super().__init__(head)
        f.design, f.hash = b"glaze/ss", S
        f.numbers = pack([N, 132, 10239, 1, 20, LANES, 24, 13, 18, 216, 28, 97, 14, 24, 117, 28], 16) + pack([FACTOR, 47 * 10**9], 64)
        f.numbers += b"".join(bytes([a]) + le(b, 8) for a, b in (X.OWN, X.LEAF, X.ERROR, X.DITHER))

    def __call__(f, *start): return Base(f, *start)
    def weigh(f, s, n): return sampled.Lanes(f, s, n + LANES + 3)
    def lay(f, x): return np.append(x, obj([1, 0, 0]))


class Base(sampled.Base):
    """Steps 6 to 11 at one party. A step is 20 or 22."""

    def __init__(b, form, plan, pairs, draws, sid, dg, tied, Y):
        b.form, b.plan, b.pairs, b.draws, b.sid, b.place = form, plan, pairs, draws, sid, pairs.i
        values = np.concatenate([tied, Y, pairs.pad("mask-pad", 1, Q, dg), draws.mod("mu", 0, 2, Q)])
        b.own, b.tags, b.held = sampled.Own(form, (sid, sid), b.place, draws, draws.chain("os", 0, X.OWN, form.own), values), {}, {}
        b.places, b.listed, b.others = len(values), b.own.samples, pairs.others

    def joined(b, j, side): return X.join_q(side.table).dot(b.on[j])

    def open(b, step, dg):
        """The listed entry, and the hash by partner."""
        if step == 20:
            first, second = b.first.open(b.own)
            entry, sums = pack(first, 176) + pack(second, 132), b.first.sums
        else:
            entry, sums = pack([b.on[b.place].dot(b.own.values) % Q], 132), lambda tags: pack([b.joined(b.place, tags) % Q], 132)
        return entry, {h: sampled.summed(dg, b.place, h, entry, sums(x)) for h, x in b.tags.items()}

    def test(b, step, dg, entries, hashes):
        """The digit tests. Step 22 gives the sum over all parties."""
        if step == 20:
            read = [(unpack(x[:88], 176, 4), unpack(x[88:], 132, 2)) for x in entries]
            assert all(max(x) < Q2 and max(y) < Q for x, y in read)
            due = lambda j: b.first.due(b.held[j], *read[j])
        else:
            read = [unpack(x, 132, 1)[0] for x in entries]
            assert max(read) < Q
            due = lambda j: pack([(b.joined(j, b.held[j][2]) - X.join_q(b.held[j][1]) * read[j]) % Q], 132)
        assert all(hashes[j] == sampled.summed(dg, j, b.place, entries[j], due(j)) for j in b.held)
        return step == 22 and sum(read) % Q


def lines(given):
    forms, ones = (Form(254, 2, 2, 2, 1), Form(254, 1, 1, 6, 5)), "rho_j by party, if each value is 1"
    return whole("glaze-samples", Form(2, 32, 39, 6, 5), forms, ones, [(13, 19, Form(254, 1, 1, 1, 1), 3)])


if __name__ == "__main__":
    judge(dict(setup="__main__"))
