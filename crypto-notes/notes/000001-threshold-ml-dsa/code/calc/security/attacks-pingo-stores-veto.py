"""Pingo's keys on coverings and on four sets: f + 2 stores give the key, and one cheater spoils a key or keeps a veto.

Run: python3 attacks-pingo-stores-veto.py   (up to three minutes)

The parties are those of variants/shared_keys_toy.py (proofs/pingo-keys.md, Tables A and B), under all rules, with its ideal
parts: the KEM, SHAKE256 for all hashes, rounded normals for Sample and floats for Shape. A short vector signs with wide
nonces and no test, and a stock verifier judges the signature. Part 1 reads stores and solves t = A s1 + s2 modulo q for
the coefficients that they lack. With more unknowns than equations it has no solution to try, and no other way is
tried. In part 2 party 1 adds the image of a vector to its masked contribution.
"""
import importlib
import sys
from itertools import combinations
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need these)
import numba  # noqa: F401
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
toy = importlib.import_module("shared_keys_toy")
ml, Q, N1, ALL, FRAC = toy.ml, toy.Q, toy.N1, toy.ALL, toy.FRAC
bad = []


def report(kind, text, won, wanted, lost="no signature"):
    print(f"{kind:7} | {text} | {'signs' if won else lost}", flush=True)
    bad.extend([text] * (won != wanted))


print("1. Reads of stores on a covering, at the sets of parties that lack the fewest and the most coefficients")
for row in (("covering", 7, 10, 7), ("covering", 9, 13, 9)):
    net = toy.World(1)
    z = toy.Scene(net, row)
    assert z.make()
    r, f = z.runs[0], z.d["f"]
    kept = {u: r.kept(u) for u, _ in r.pieces()}
    lack = lambda read: int(np.count_nonzero(sum(k for u, k in kept.items() if not set(u) & set(read))))
    for count, kind in ((f + 2, "event"), (f + 1, "control")):
        sets = sorted(combinations(r.all, count), key=lack)
        for read in (sets[0], sets[-1]):
            thief = toy.Thief(net, z.d, z.rec, [z.runs[i - 1] for i in read])
            report(kind, f"{row[1]} of {row[2]}, {count} stores that lack {lack(read):,} coefficients, in 1,536 equations", toy.signs(net, thief, thief.key()), kind == "event", "linear algebra gives no key")

print("2. A shifted contribution. The key is certified, with no refusal but at the key check, and an active set of honest parties adds up its shares")
for row in (toy.RAMP5, toy.COVER, toy.FOUR):
    for what in ("no", "a long", "a short"):
        net = toy.World(2)
        v = {"no": toy.zero(), "a long": net.rng.integers(0, Q, ALL), "a short": net.rng.integers(-4, 5, ALL)}[what]

        def shift(z, sent):
            r = z.runs[0]
            at = FRAC * r.ramp
            sent[0] = r.commit(r.op[:at] + ml.pack((toy.unpack(r.op[at:], 23) + toy.image(r.A, v)) % Q, 23))

        z = toy.Scene(net, row, (1,))
        assert z.make(toy.at("four", shift)) and {x[2] for x in net.refused} <= {"V5"}
        who = {r.i: z.start(r.i) for r in z.good}
        p = who[2]
        active = next(a for a in p.actives() if 1 not in a)
        key = ml.centred(sum(w[0].astype(np.int64) % Q * pow(d, -1, Q) for i in active for w, _, d in [who[i].split([active])]) - p.phi * toy.INV)
        name, kind = f"{row[0]} {row[1]} of {row[2]}, {what} shift", "control" if what == "no" else "event"
        report(kind, f"{name}: the set alone", toy.signs(net, p, key), what == "no")
        report(kind, f"{name}: the coordinator adds c times the first part of the shift", toy.signs(net, p, key + v * (np.arange(ALL) < N1)), what != "a long")
        thief = toy.Thief(net, z.d, z.rec, z.good)
        pooled = sum(thief.known().values()) // (1024 if p.ramp else 1)
        report(kind, f"{name}: all honest stores, pooled", thief.have.all() and toy.signs(net, thief, pooled), what == "no")
print("all outcomes are as wanted" if not bad else "FAIL " + "; ".join(bad))
sys.exit(1 if bad else 0)
