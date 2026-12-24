"""Nunatak by three helpers with one lock key for all pieces (proofs/nunatak-helpers.md, section 5, limit 4), beside the form with a key for each piece.

Run: python3 attacks-helpers-one-lock-key.py   (about a minute)

Helpers and signers are those of variants/three_helpers_toy.py, at full size in form P with T = 2. One helper, one signer and the coordinator are corrupt.
In the changed form a signer's share of the lock key is the sum of its three streams, in all three locks. No helper can form this key, so its products are an ideal step.
The coordinator moves the low part of a failing attempt into the window. Each lock then opens off its seed by the same error, and the helper reads this error on a seed that it holds.
"""
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need it)
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
parties, toy = importlib.import_module("_three_helpers"), importlib.import_module("_three_helpers_plays")
F, Q = parties.F, parties.Q


def play(seed, bad, one_key):
    """One attempt that is told a moved low part. Gives whether the hidden seeds open, and whether the signature from them verifies."""
    g = toy.small(toy.World(seed), bad)
    mates = {k: p.seeds.values() for p in g.S.values() for k in p.seeds.values()}
    parties.F = lambda k, rid, use, *n: sum(F(x, rid, use) for x in mates[k]) % Q if one_key and use == "K" else F(k, rid, use, *n)
    assert toy.sign(g, toy.TWO, b"honest")
    while True:
        B = g.batch(toy.TWO, [0, 1, 2, 3])
        for a in range(4):
            t = toy.Attempt(g, B, a, b"m")
            seeds = t.upto(g.approve(toy.TWO, b"m"), low=toy.fake)
            if seeds is not None and not g.stock(t.rid, a, t.w1, t.c):
                i = min(g.H[bad].pair)
                error = seeds[toy.abc(t.req["roles"]).index(i), 0] - sum(F(g.H[bad].list[j][i], t.rid, "Rm", a) for j in toy.TWO)
                seeds = (seeds - error * np.array([1, 2])[:, None]) % Q
                return t.opened(seeds), g.verifies(t.finish(t.psi, seeds), b"m")


good = True
for name, one_key in (("one key for the three locks", True), ("control, a key for each lock", False)):
    got = [play(seed, seed % 3, one_key) for seed in range(30)]
    opened, signed = map(sum, zip(*got))
    print(f"{name}: on 30 attempts whose true values fail, the hidden seeds open in {opened} and a signature on the approved message verifies in {signed}")
    good &= opened == (30 if one_key else 0) and (signed > 0) == one_key
sys.exit(not good)
