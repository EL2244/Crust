"""Streams under set seeds in Pingo's work for a signature, beside the times of its crate (proofs/pingo.md, section 7, Tables 6a and 8).

Run: python3 pingo_work.py
The streams are those of Table 5 and section 6 of specs/pingo.md, in whole blocks of 136 bytes, each read as often as code/glaze/shared reads it.
Blocks, calls and pools for a signature come from the stored rows of the base form, and times of units from _unit_times.py.
The crate runs four streams side by side. What its time leaves after the bare permutations is the rest: cutting and weighing pieces, rotations, nonces and proofs.
The time for one stream at a time, on a library's SHAKE256, is an estimate that keeps this rest.
A signer is active in its mean share of the blocks, and times are those of the busiest party.
"""
import json
import sys
from math import ceil, comb
from pathlib import Path

from _pingo import ENTRIES, KAPPA, coin_bits, engine_check, width
from _unit_times import BLOCK, TIME

HERE = Path(__file__).resolve().parent
CHAIN = {tuple(map(int, k.split()[1:])): v[2] for k, v in json.loads((HERE / "_pingo_rows.json").read_text()).items() if k.startswith("ramp")}
LEAF, FOLD = ("direction", "rank"), 19
rows = {}
for r in map(json.loads, (HERE / "../../../benchmarks/rows/pingo.jsonl").read_text().splitlines()):
    if "form" not in r["setting"]:
        rows.setdefault(tuple(r["setting"][k] for k in ("t", "n", "f", "active", "block", "pool")), {})[r["what"]] = r


def streams(t, n, f, a, K, pool, blocks, calls):
    """For one signature: (streams, bytes of each, pieces that take a weight modulo P in each)."""
    held, shared, share, pools = comb(t - 1, f), comb(t - 2, f), a / t, blocks * K / pool
    masks = lambda sizes: sum(k * (32 + 2 * (m + width(t, f, a))) for m, k in sizes) / 8
    early = masks(ENTRIES[x] for x in LEAF), sum(ENTRIES[x][1] for x in LEAF)
    late = 8 * ceil(masks(v for x, v in ENTRIES.items() if x not in LEAF) / 8) + 32 * FOLD, sum(v[1] for x, v in ENTRIES.items() if x not in LEAF) + FOLD
    turns, chain = (1 if a == t else t), CHAIN[t, n, a]
    draw = 8 * ceil(pool / 64) * (94 + chain + coin_bits(a, chain) - 13) + 32 * engine_check(a, chain, pool)[0]
    return [(blocks * share * held, *early), (calls * (a - share) * shared, *early),
            (calls * (share * held + (a - share) * shared), *late),
            (2 * calls * held, 32 * (f + 1), f + 1),  # keys and blinds
            (blocks * (1 + share) * held, 2 * a * K, 0),  # bits, in the engine and at Commit
            *((calls / K * held, 2 * a * (k + 1), 0) for k in range(K)),  # bits at Answer, up to the called attempt
            (pools * turns * (share * held + (a - share) * shared), masks([KAPPA]), KAPPA[1]),
            (pools * held, draw, 0), (pools * held, 32 * t, 0), (pools * held, 32, 1)]


print("T of N; T' | blocks, calls | MB read, in whole blocks; thousands of streams; millions of permutations; of pieces | s for the streams: four lanes, one lane"
      " | s measured; rest | s in all on one lane")
found = {}
for (t, n, f, a, K, pool), row in rows.items():
    blocks, calls = row["attempts-used"]["value"] / K, 1 / row["format-success"]["value"]
    s = streams(t, n, f, a, K, pool, blocks, calls)
    count, size, turns, pieces = (sum(g(*x) for x in s) for g in (lambda c, b, p: c, lambda c, b, p: c * b, lambda c, b, p: c * ceil(b / BLOCK), lambda c, b, p: c * p))
    four, one = turns * TIME["keccak-24-four"], turns * TIME["shake-shake256"]
    took = row["cpu-party"]["value"] / 1e3
    found[t] = four, one, took, pieces; found[t, n, f, a, K, pool] = found[t]
    print(f"{t} of {n}; {a} | {blocks:.2f}, {calls:.2f} | {size / 1e6:.3g}, {turns * BLOCK / 1e6:.3g}; {count / 1e3:.3g}; {turns / 1e6:.3g}; {pieces / 1e6:.3g} | {four:.2g}, {one:.2g}"
          f" | {took:.3g}; {took - four:.2g} | {took - four + one:.2g}")
four, one, took, pieces = found[17]
fits = all(x[0] < x[2] for x in found.values()) and four > took / 2 and not one < took
print("ok  " if fits else "FAIL", "on four lanes the streams fit in the measured time of each row, and take over half of it at 17 of 25; control: on one lane they do not fit there")
table = {tuple(map(int, x[0].split(","))): list(map(float, x[3].split(","))) for x in (line.split("|") for line in (HERE / "pingo_costs.out").read_text().split("\n4. ")[1].splitlines()[1:8])}


def meets(less):
    """Whether a call, a block and the kappa of a pool read the MB of Table 8, where a call reads the own leaf once more. less names a stream that is left out."""
    out = []
    for t, n, f, a, K, pool in rows:
        mb = [c * b / 1e6 * (i != less) for i, (c, b, p) in enumerate(streams(t, n, f, a, K, pool, pool / K, 1))]
        block = mb[0] * K / pool
        out += [x / y for x, y in zip((block + sum(mb[1:4]), block * t / a, mb[-4]), (table[t, f, a][i] for i in (0, 1, 3)))]
    return all(abs(x - 1) < 0.01 for x in out)


tied = meets(None) and not any(meets(i) for i in (0, 1, 2, 3))
print("ok  " if tied else "FAIL", "calls, blocks and kappa meet part 4 of pingo_costs.py within 1%; control: not with the leaves, the later entries or the keys left out")
ok = fits and tied
print(f"At 17 of 25 the weights on the pieces would take {pieces * TIME['product-p25519']:.2f} s as products modulo P, each reduced. The crate multiplies words, at {TIME['product-words'] * 1e9:.1f} ns each")
load = rows[17, 25, 8, 17, 10, 1000]["cpu-party-load"]["value"] / 1e3
size = comb(24, 16) * 320 * BLOCK  # a piece of the key reads 320 blocks (specs/rime-wider.md, section 2)
print(f"Share and rest for a new set at 17 of 25: {size / 1e9:.0f} GB of streams, which take {size / BLOCK * TIME['keccak-24-four']:.0f} s on four lanes and {size / BLOCK * TIME['shake-shake256']:.0f} on one; the crate took {load:.0f} s, with its sampler")
sys.exit(not ok)
