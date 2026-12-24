#!/usr/bin/env python3
"""Figures on committees and light clients, computed from the formats of commonware/core.

    python3 clients.py

Each printed line starts with the name of its row. sizes.py holds the constants equal to the Rust source.
The sizes of aggregates are read from benchmarks/rows/moraine-two-layer.jsonl.
"""
import json
from fractions import Fraction
from math import ceil, comb, log2
from pathlib import Path

SIG, KEY, DIGEST = 3309, 1952, 48      # ML-DSA-65 signature and public key; a digest
ENTRY = DIGEST + KEY                   # one member of a committee
HEADER = 8 + 4 * DIGEST                # height, parent, domain, next, body
VIEWS = 16                             # view and parent view of a finalized proposal
POST = 1 + 4 + KEY + SIG               # tag, index, next key, signature
SIZES = (25, 37, 64, 100)


def faults(n): return (n - 1) // 3
def quorum(n): return n - faults(n)
def lst(n, count): return 2 + ceil(n / 8) + count * SIG          # size, bitmap, signatures
def committee(n): return 2 + n * ENTRY
def path(leaves): return DIGEST * ceil(log2(leaves))             # a Merkle path

def later(n): return HEADER + VIEWS + lst(n, quorum(n))           # a header on its finalization list
def turn(n): return HEADER + lst(n, quorum(n)) + committee(n)     # a turn on T attestations
def first(n): return HEADER + committee(n) + later(n)             # trusted turn, its committee, a header
def later_attested(n): return HEADER + lst(n, faults(n) + 1)
def first_attested(n): return HEADER + committee(n) + later_attested(n)
def with_keys(n, count): return count * (SIG + ENTRY + path(n))   # each key comes with its path
def turn_one(n): return HEADER + lst(n, quorum(n)) + ENTRY        # lasting keys, one member replaced


def openings(n, bits):
    """Fewest draws without repeats from T claimed signers that all fall on f of them with chance 2^-bits at most."""
    f, t = faults(n), quorum(n)
    return next(j for j in range(1, f + 2) if Fraction(comb(f, j), comb(t, j)) <= Fraction(1, 2 ** bits))


def row(name, values, unit):
    print((f"{name:28} " + "; ".join(str(v) for v in values) + f"  {unit}").rstrip())


print("N = " + "; ".join(map(str, SIZES)))
for name, fn in (("lists-first", first), ("lists-later", later), ("lists-turn", turn), ("lists-turn-one-member", turn_one),
                 ("attested-first", first_attested), ("attested-later", later_attested),
                 ("attested-first-by-paths", lambda n: 2 * HEADER + lst(n, 0) + with_keys(n, faults(n) + 1)),
                 ("overlap-hop", lambda n: HEADER + with_keys(n, faults(n) + 1)),
                 ("turn-in-blocks", lambda n: n * (POST + ENTRY)),
                 ("turn-sent-by-member", lambda n: (n - 1) * (POST + 49 + SIG + 61)),   # post and attestation, with their fields, to each peer
                 ("committee", committee),
                 ("freshness-sample", lambda n: (faults(n) + 1) * later(n))):
    row(name, [fn(n) for n in SIZES], "B")
row("faults-after-one-leaver", [faults(n - 1) for n in SIZES], "faults borne, against " + "; ".join(str(faults(n)) for n in SIZES))
row("bridge-item", [lst(n, quorum(n)) + HEADER + VIEWS for n in SIZES], "B")
row("post", [POST], "B")
row("turn-in-blocks-a-member", [POST + ENTRY], "B")
# A dealer's log in BLS resharing: T points of 96 bytes; for each player a key, a tag and an acknowledgement;
# the dealer's key and signature with four bytes of lengths and tags. A quorum of logs is the least that a run needs.
row("dealer-logs-quorum", [quorum(n) * (96 * quorum(n) + (32 + 1 + 64) * n + 100) for n in SIZES], "B")

for name, turns in (("weekly", 52), ("three-hourly", 8 * 365)):
    row(f"year-walk-{name}", [round(turns * turn(n) / 1e6, 1) for n in SIZES], "MB")
    row(f"year-keys-{name}", [turns * n for n in SIZES], "keys")
    row(f"year-loss-{name}", [round(log2(turns * n), 1) for n in SIZES], "bits")

row("old-header-by-root-2^25", [path(2 ** 25)], "B")
row("old-header-by-parents-18000", [HEADER * 18000 // 2], "B, mean over an epoch of 18,000 heights")
row("evolving-key-and-path-2^16", [KEY + path(2 ** 16)], "B")
row("evolving-vote", [SIG + KEY + path(2 ** 16)], "B")
row("blame-bits-a-turn", [round(log2(Fraction(comb(n, faults(n) + 1), comb(quorum(n), faults(n) + 1))), 1) for n in SIZES], "bits")
# A header with its bitmap and an aggregate of two-layer Moraine in place of the signatures: the shortest and the longest run of the small set at 25 and 100 keys.
ROWS = map(json.loads, (Path(__file__).resolve().parents[3] / "benchmarks/rows/moraine-two-layer.jsonl").read_text().splitlines())
sizes = [r["value"] for r in ROWS if r["what"] == "verify-bytes" and r["setting"].get("set") == "small" and r["setting"].get("form") in ("module", "ring") and r["setting"]["n"] <= 100]
for name, listed in (("later", later), ("first", first)):
    row(f"proof-beats-{name}-from-N", [next(n for n in range(4, 200) if listed(n) > HEADER + lst(n, 0) + size) for size in (min(sizes), max(sizes))], "validators")

print("sampled lists: N, f + 1 with keys (kB), then openings (kB) at 64, 128, 192 and 256 bits")
for n in (100, 200, 300, 1000, 10000):
    # A sampled opening has a second path, to the root over the T signatures. All f + 1 in the clear need none.
    def sampled(j):
        return min(with_keys(n, j) + j * 48 * ceil(log2(quorum(n))), with_keys(n, faults(n) + 1))
    cells = [f"{openings(n, b)} ({round(sampled(openings(n, b)) / 1e3)})" for b in (64, 128, 192, 256)]
    row(f"sample-{n}", [round(with_keys(n, faults(n) + 1) / 1e3)] + cells, "")

print("a follower of a chain with blocks every 0.6 s and epochs of three hours")
row("follower-rate", [round(8 * later(n) / 0.6 / 1e6, 2) for n in SIZES], "Mbit/s")
row("follower-later-15", [later(15)], "B")
row("walk-200-fresh-keys", [round((first(n) + 200 * turn(n)) / 1e6, 1) for n in SIZES], "MB")
row("walk-200-one-member", [round((first(n) + 200 * turn_one(n)) / 1e6, 1) for n in SIZES], "MB")
