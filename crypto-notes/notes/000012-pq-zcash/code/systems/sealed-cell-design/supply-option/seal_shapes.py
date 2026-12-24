"""Shapes of the short seal K0 for one value proof in a slot, by the rules of the short block proof.

Each line gives the set, rounds, log2 of the slots, the compile-time flags and the keel (levels, J, grinding, b, hidden bits, then rate, positions and subroots by level).
"""
import os
import sys
from math import ceil

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../short-proofs/short-block-proof"))
import shapes
from shapes import TARGETS, full_shape, plain_bits

TILES = {(112, 12): 8, (124, 12): 9, (112, 24): 10}  # of 64 calls; values.out has the calls of Check, and a slot has four more
CASES = [(112, 12, a) for a in (6, 7, 8, 10, 11, 12)] + [(124, 12, 10), (112, 24, 10)]
# Small seals take a lower rate at level 0: cosets for the eight tiles, and positions. Above 32 cosets the tiles are padded to 16.
LOWER = {6: (36, 144), 7: (36, 144), 8: (23, 184)}
usual = shapes.level0


def level0(ch, n, err, g):
    if n.bit_length() - 1 not in LOWER:
        return usual(ch, n, err, g)
    cosets, t = LOWER[n.bit_length() - 1]
    return 16 * ch * n, 16 * cosets * n, t, max(g, ceil(err + 1 - t * plain_bits(16 * ch * n, 16 * cosets * n)))


shapes.level0 = level0
for name, rounds, a in CASES:
    target, ch = (128 if name == 124 else name), TILES[name, rounds]
    err, _, g, b, hidden, _ = TARGETS[target]
    s = full_shape(target, 1 << a, ch=ch, single=True)
    fold, k, n, t = s["upper"][0][:4]
    extra = (n // t).bit_length() - 1 - (a + 4 - fold)
    flags = (f"-DSET={name} -DLAM={err} -DNCALL={64 * ch} -DNCO0={ch * s['n0'] // s['k0']} -DTQ0={s['t0']} "
             f"-DFB1={fold} -DTP1={t} -DXR1={extra}" + " -DLCP=4" * (s["n0"] > 4 * s["k0"]))
    levels = [x for k, n, t, _, _, _, top, _ in s["levels"] for x in ((n // k).bit_length() - 1, t, top)]
    print(name, rounds, a, "|", flags, "|", ",".join(map(str, [len(s["levels"]), s["j"], g, b, hidden] + levels)))
