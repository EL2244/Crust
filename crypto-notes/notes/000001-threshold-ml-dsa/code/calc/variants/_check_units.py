"""Two units of time for the key check on all signer sets, in ms, from the stored rows of the five rounds (benchmarks/rows/glaze-keygen.jsonl, row 26: 17 of 25 on ML-DSA-87).

DRAW is a signer's time for the keys of one new set, over the vectors that it draws. CHECK is what the check on all sets adds to a key generation for eleven listed sets, for each rest.
It holds the sums over subsets that form the rests from one table of all draws. Each row is one run on replicated pieces, on 32 threads inside a party, and the same difference on row 25
(13 of 19, one thread) gives SMALL, a seventh less. So the units are rough. On small groups they price one table that holds each copy once. The crate glaze-groups keeps no such table and
draws copies again, so it takes longer than this count.
"""
import json
from math import comb
from pathlib import Path


def row(what, sets, no=26):
    lines = (Path(__file__).resolve().parent / "../../../benchmarks/rows/glaze-keygen.jsonl").read_text().splitlines()
    found = [r for r in map(json.loads, lines) if r["what"] == what and r["setting"].get("row") == no and r["setting"].get("sets") == sets and r["unit"] == "ms"]
    assert len(found) == 1
    return found[0]["value"]


VECTORS, RESTS = sum(comb(24, s - 1) for s in range(17, 26)), comb(24, 16)
DRAW = row("cpu-party-set", "all") / VECTORS
CHECK = (row("cpu-party-keygen", "all") - row("cpu-party-keygen", "11")) / RESTS
SMALL = (row("cpu-party-keygen", "all", 25) - row("cpu-party-keygen", "7", 25)) / comb(18, 12)
UNITS = "at %.2f ms a draw and %.2f ms a check" % (DRAW, CHECK)
minutes = lambda draws, rests, check=CHECK: (DRAW * draws + check * rests) / 6e4
