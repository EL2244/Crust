"""Constants and byte counts of commitments by one sample (proofs/glaze-lasting-samples.md)."""
from dataclasses import dataclass
from math import ceil, comb

import _lasting_pool as engine
import _lasting_setup as pool_setup
from _lasting_setup import add, both, costs, echo, listed, up

P, Q = engine.P, engine.LATE["Q"]
TAG, HASH = 32, 64
# A chain (m, a) is Chain(m; a) of Moulin's signing layer. p is "P" or "Q".
C = dict(Q2=P * Q, w2=176, deg=256, rank=39, trees=(6, 5), columns=20, parties=32, hard=(3.2, 185000), s=(1, 0), leaf=(1, 10), e=(6, 70400), y=(11, 305 * 10**6),
         W=47 * 10**9, cut=dict(P=117, Q=28), chunk=28, shifts=256, stride=97, diff=14, key=24, lanes=4, bar=100, setup_lanes=2, hashed_lanes=5)
COUNTER = dict(P=1.11, Q=1.06)  # mean bits of counters for a value toward one verifier, over all 20 columns (lasting_samples_rows.py)
RES = dict(P=5.5, Q=16.5)
bits = lambda p, c=C: c["w2"] - c["cut"][p]
sample = lambda p, count, c=C: count * bits(p, c) / 8
counters = lambda p, count, c=C: ceil(count * COUNTER[p] * c["columns"] / 20 / 8)


def upload(signers, groups, lanes, rows=48, c=C):
    """Round 1 of a session, beside the engine's samples: listed masks y; handed pad, two masks, and two values for each lane of each group; counters and a tag."""
    o, handed = signers - 1, 3 + 2 * lanes * groups
    pair = sample("Q", handed, c) + counters("Q", rows + handed, c) + TAG
    return sample("Q", rows, c) + o * pair, o * (sample("Q", rows, c) + pair)


early = lambda signers: both((signers - 1) * (3 * RES["Q"] + HASH + TAG))
check = lambda signers, lanes: both((signers - 1) * (lanes * RES["Q"] + HASH + TAG))


def proof(listed_values, degree, field=5, lanes=5, c=C):
    """The part of a proof of a score that this layer sets: bytes that are listed, and bytes that are handed to one verifier."""
    masks = lanes + field * (degree - 1)
    return sample("P", listed_values, c), sample("P", masks, c) + masks * RES["P"] + counters("P", listed_values + masks, c) + HASH + TAG


@dataclass
class Keys:
    """The keys of a store: depths of the trees of a column, columns, rank and the bits of differences, keys and moves."""
    trees: tuple = C["trees"]
    columns: int = C["columns"]
    rank: int = C["rank"]
    diff: int = C["diff"]
    key: int = C["key"]
    seeded: int = 0      # bits of a key after a move to seeded tags; 0 if tags are stored
    draws: int = 2       # draws of Gauss for a residue of a leaf
    n = property(lambda k: k.rank * C["deg"])
    digit = property(lambda k: sum(k.trees))


def parts(f, k=Keys()):
    """The parts of a set-up in the late form f of _lasting_setup.py, with these keys in place of rows."""
    s, h, o, x = f.parties, costs.HASHED, f.parties - 1, pool_setup.parts(f)
    trees, count, values = f.base // 8, len(k.trees) * k.columns, f.tied + f.lanes + 1 + C["setup_lanes"]
    run = trees * (8 * 64 + 128) + (k.columns * k.digit + f.base / 2 + 160) * (trees - 1) / 8 + 20 * (trees + 1) + 3 * TAG      # the mean of two runs, as there
    more = (k.digit - C["trees"][0] - C["trees"][1]) / 8
    out = {a: x[a] for a in ("engine", "hand over", "lift", "deal")}
    out["transfers"] = both(o * (f.base / 2 * 5.5 + run + 32 + 2 * TAG))
    out["trees"] = both(o * (k.columns * k.digit * 64 + count * 128 + TAG))
    out["keys"] = both(o * (count * (k.n * k.diff / 8 + C["lanes"] * 22) + (k.columns * k.n * k.key / 8 + f.tied * f.res if k.seeded else 0)))
    out["samples"] = add(listed(s, sample("Q", values) + more * values), both(o * ceil(values * COUNTER["Q"] * k.columns / 20 / 8)))
    out["tests"] = add(listed(s, 2 * h["toss"]), echo(s, 64), both(f.lanes * f.res), listed(s, C["lanes"] * 22 + C["setup_lanes"] * f.res), both(96 * o), echo(s, 64),
                       listed(s, f.res), both(96 * o), costs.mac_check(s, h))
    return out


def total(f, k=Keys()): return add(*parts(f, k).values())


def store(f, k=Keys()):
    o = f.parties - 1
    pair = k.columns * k.n * (k.seeded or 2 * k.key) / 8 + f.tied * f.res * (1 if k.seeded else 2) + k.columns * k.digit / 8 + 64
    return f.dealt * f.res + k.n * 9 / 8 + o * pair + 128


def streams(f, k=Keys()):
    """Bytes of stream that a party expands from leaves in the set-up."""
    return 2 * (f.parties - 1) * k.columns * sum(2 ** d for d in k.trees) * (k.n * 16 * k.draws + C["lanes"] * 22)


def work(signers, elements, values, c=C):
    """Counts for a session: products of ring elements, transforms of keys, and draws of Gauss under the counters."""
    pairs = 2 * (signers - 1) * c["columns"]
    return pairs * elements * c["rank"], pairs * c["rank"], (signers - 1) * c["columns"] * values * (c["y"][0] + 1)
