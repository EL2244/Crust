#!/usr/bin/env python3
"""Computed sizes of a two-input payment in the dense variant when nullifiers change with the epoch (clause 2)."""
import os
import sys
from functools import lru_cache
from math import ceil

here = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(here, "..", "..", "short-proofs", "lean-payment-proof"))
import shapes

YEAR, ROOM, TOPS, BITS = 365 * 86_400 // 75, 320, 992, 127
static = next(r for r in open(os.path.join(here, "counts.out")) if r.startswith("n=2 dense"))
static = {a: int(b) for a, b in (f.split("=") for f in static.split()[2:])}
REST = 187 + 240 + 9_458      # version, link and signature, at an anchor whose life lies in one epoch


# Committed words and slot lanes of a call, and layers: two states (6 + 3 + 6 + 3 + 6 rounds) or one (10 + 5 + 9).
LAYOUTS = {"two": (25, 65, 6), "one": (12.5, 40, 10)}


def circuit(blocks, years, state):
    """Calls, witness words and slots for other products, if the circuit reads every epoch up to this age."""
    epochs = years * YEAR // blocks
    leaves = ceil(ROOM * blocks / 4)                  # a leaf adds four new entries
    height = next(h for h in range(1, 20) if epochs * ceil(leaves / 5**h) <= TOPS)
    tops = ceil(leaves / 5**height)
    names = ceil((epochs + 2) / 5) - 1                # further calls for nullifiers, five epochs to a call
    calls = epochs * (1 + height) + names
    words = (epochs * ((10 + state) * (1 + height)             # input and states of each call
                       + 12                           # nullifier, two neighbors, two differences, free entry
                       + (4 * height + 4 + tops + 1) / 128)
             + (1 + state) * names + 8)                        # and the position as an integer
    slots = epochs * (2 * 256 + 4 * height + 4 + tops + 2) + 14 * 33
    return epochs, height, static["calls"] + 2 * calls, ceil(static["words"] - (25 - state) * static["calls"] + 2 * words), static["slots"] + 2 * slots


def front(calls, slots, width, layers):
    """Messages and further array entries of the dense front, and the factors in the masks' weights."""
    lanes = [(width - 3) * calls] + [width * calls] * (layers - 2) + [width * calls + ceil(slots / 64)]
    rounds = [((n + 1) // 2).bit_length() for n in lanes]
    messages = sum(7 + 2 * m + 2 for m in rounds) + 7
    return messages, messages + layers, sum(m + 1 for m in rounds)


@lru_cache(None)
def samples(k, q):
    """The least number of samples, for up to 128 powers."""
    if shapes.test_setup(k, q, BITS) is None or shapes.sample_error(k, q, 600, 128, BITS)[0] > -BITS:
        return None
    lo, hi = k // 16, 600
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if shapes.sample_error(k, q, mid, 128, BITS)[0] <= -BITS else (mid + 1, hi)
    return lo


def shortest(entries, messages):
    options = []
    for q in range(14, 36):
        top = shapes.threshold(q, BITS)
        for k1, k2 in ((a, b) for a in range(16, 129, 8) for b in (8, 11, 13, 16, 19, 22, 26, 28, 32, 38)):
            rows = ceil(entries / (k1 * k2 // 8)) + 5
            if shapes.full_rank(k1, k2, q) and rows <= 1024 and 1.15 * k1 * k2 < top:
                floor = sum(shapes.opening_bytes(k1, k2, q, 0, rows, False).values()) + 16 * messages
                options.append((floor, k1, k2, q, rows))
    best = None
    for floor, k1, k2, q, rows in sorted(options):
        if best and floor + k1 * k2 >= best[0]:
            continue
        l = samples(k1 * k2 + q + 1, q)
        if l and 8 * l <= 2 * (k1 * k2 + 1) and (not best or floor + 16 * l < best[0]):
            best = (floor + 16 * l, k1, k2, q, l, rows)
    return best


assert front(static["calls"], static["slots"], 65, 6) == (
    static["messages"],
    static["entries"] - static["words"],
    static["factors"],
)
for blocks, years in ((2**19, 10), (2**19, 40), (2**15, 10), (2**15, 40), (4_608, 10)):
    found = []
    for layout, (state, width, layers) in LAYOUTS.items():
        epochs, height, calls, words, slots = circuit(blocks, years, state)
        messages, extra, factors = front(calls, slots, width, layers)
        if shape := shortest(words + extra, messages):
            found.append((*shape, layout, factors))
    size, k1, k2, q, l, rows, layout, factors = min(found)
    # The conditions of the stop bound in notes/systems/unmerged-ledger-hiding.md. The samples need no grinding.
    cover, grind = shapes.cover_bound(k1 * k2, l), max(0, ceil(BITS + shapes.fold_error(k1, k2, q)))
    assert l <= 512 and q <= 32 and k1 * k2 <= 2**16 and shapes.full_rank(k1, k2, q) and rows - 5 >= 64
    assert grind <= 8 and factors <= 256 and (cover is None or cover <= -251)
    print(f"epoch={blocks} year={years} epochs={epochs} height={height} calls={calls} states={layout} k1={k1} k2={k2} q={q} l={l}"
          f" rows={rows} factors={factors} fold_grind={grind} proof={size:.0f} payment={size + REST:.0f}", flush=True)
print(f"epochs of 4,608 blocks use up {TOPS} tops in {TOPS * 4_608 / YEAR:.1f} years")
