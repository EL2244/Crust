#!/usr/bin/env python3
"""Seeds with dealers in turn, against an adversary that picks its victims once the order is public (proofs/adaptive-other-forms.md, section 4, on Table C of proofs/seed-forms.md).

Run: python3 adaptive-dealers-in-turn.py   (about three minutes on four cores)

The places are those of variants/seed_forms_inputs.py, under all its rules, with m dealers for each of twelve views: ideal hashes, signatures and links, and values as linear forms, so that the rank of
the adversary's view says what it knows. It names views before the order is drawn. Victims fall before they deal, since a dealer erases its pads. The list may leave out up to f dealers.
The views run in order, and a seed counts as known if all values of its window are known before the first vote on its view.
"""
import importlib
import sys
from multiprocessing import get_context
from pathlib import Path

from _adaptive_plays import report

sys.path.append(str(Path(__file__).absolute().parent.parent / "variants"))
Group, Hv, Turns, World, ask, spread, values = (getattr(importlib.import_module("_seed_forms_dealt"), n) for n in "Group Hv Turns World ask spread values".split())


def play(n, m, count, late, omit, spare, seed):
    """count views are named. late: victims are taken among their dealers, and else drawn ahead. omit: the list leaves out up to f of their honest dealers. spare: one dealer is let be."""
    class Few(Turns):
        def turn(s, source, u): return sorted(s.keys, key=lambda i: Hv("turn", s.tag(), source, u, i))[:m]
    w = World(seed)
    w.tell(b"")
    g = Group(w, Few, n, [], V=12)
    named = {int(u) for u in w.rng.choice(g.p[1].views(), count, replace=False)}
    ahead = [int(i) for i in w.rng.choice(g.all, g.f, replace=False)]
    w.prior = w.show(Hv("prior", seed))
    dealers = sorted({d for u in named for d in g.p[1].order(u)})[spare:]
    g.C = set(dealers[:g.f] if late else ahead)
    g.good = [i for i in g.all if i not in g.C]
    for i in g.C:
        g.p[i].corrupt = True
        g.p[i].read_disk()
    listed, out = [], [d for d in dealers if d not in g.C][:g.f * omit]
    for d in g.all:
        ask(g, d, g.all)
        listed.append(spread(g, g.p[d].deal(t=1)))
    assert g.finalize(dict(dealings=[x for x in listed if x[0] not in out], seed=w.prior))
    for u in range(1, max(named) + 1):
        if u in named and not w.knows([values(g, v) for v in range(g.p[g.good[0]].start(u), u + 1)]):
            return False
        g.run(u)
    return True


if __name__ == "__main__":
    with get_context("fork").Pool(4) as pool:
        for n, m in ((7, 1), (13, 2), (13, 4), (25, 4)):
            f = (n - 1) // 3
            for kind, text, count, late, omit, spare in (
                    ("event", "their dealers fall, on a whole list", f // m, True, False, 0), ("control", "one of these dealers is let be", f // m, True, False, 1),
                    ("control", "victims drawn ahead, on a whole list (it can work by chance)", f // m, False, False, 0),
                    ("event", "victims drawn ahead, and the list leaves their dealers out", f // m, False, True, 0),
                    ("event", "f of their dealers fall, and the list leaves the others out", 2 * f // m, True, True, 0)):
                report(kind, f"N = {n}, m = {m}, named views {count}: {text}", sum(pool.starmap(play, [(n, m, count, late, omit, spare, s) for s in range(4)])), 4, "all their seeds are known")
