"""Work after the message in Frazil's three rounds on streams from Keccak, over all sets of signers (ideas/test-hidden/frazil.md and code/frazil/README.md, Limits).

Run: python3 frazil_signer_sets.py      (under a minute)
From each seed a signer reads the values of one coin for each list, and those of three kits at each release, at the blocks of specs/frazil.md, section 4.
Neighbouring values join to runs (sources::runs in code/frazil), and each run starts pages of 68 blocks anew. One call permutes four pages side by side,
as often as the fullest of them needs (Reader::pour in code/seed-engine). The count of calls is exact for a release whose kits lie in one batch.
Times are estimates. The stored rows at 13 of 19 give the time of a call, and all other work after the message is taken from the rows on AES,
which counts the cipher too. Lists, releases and attempts for a signature are the means over all stored rows in three rounds.
"""
import json
import sys
from itertools import combinations
from math import comb
from pathlib import Path

from _unit_times import TIME

PAGE, LANES, WORDS, WIDTH = 68, 4, 17, 3
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def calls(first, count):
    """Calls of the permutation for count blocks from block first of an item, which starts at a page."""
    done = total = 0
    while done < count:
        skip = (first + done) % PAGE
        here = min(count - done, PAGE * LANES - skip)
        total += -(-2 * min(skip + here, PAGE) // WORDS)
        done += here
    return total


def arcs(holders):
    """The runs of neighbours, as (first, number)."""
    out = []
    for i in holders:
        if out and sum(out[-1]) == i:
            out[-1][1] += 1
        else:
            out.append([i, 1])
    return out


class Count:
    """Calls for one seed: for a coin, and for a release. The keepers are the first f + 1 signers."""

    def __init__(s, n, f, calls=calls):
        table = lambda start, step: {(a, k): calls(start + step * a, step * k) for a in range(n) for k in range(1, n - a + 1)}
        s.f, s.coin, s.seed, s.key, s.blind = f, table(4, 6), table(1, 4), table(128, 3), table(224, 3)
        for a, k in s.coin:
            s.coin[a, k] = calls(0, 4 + 6 * k) if a == 0 else s.coin[a, k]  # the two elements of the coin stand before holder 0
        s.head = calls(0, 4)

    def __call__(s, signers):
        every, keepers = [tuple(x) for x in arcs(signers)], [tuple(x) for x in arcs(signers[:s.f + 1])]
        coin = sum(s.coin[x] for x in every) + (s.head if signers[0] else 0)
        return coin, WIDTH * sum(s.seed[x] for x in every) + sum(WIDTH * s.blind[x] + s.key[x] for x in keepers)


rows = {}
for r in map(json.loads, (Path(__file__).resolve().parent / "../../../benchmarks/rows/frazil.jsonl").read_text().splitlines()):
    s = r["setting"]
    if s["rounds"] == 3 and s["circuits"] == "deep":
        assert s["width"] == s["ahead"] == WIDTH
        rows.setdefault((s["t"], s["n"], s["streams"], s.get("degree")), {})[r["what"]] = r
value = lambda row, what: row[what]["value"] / (1e3 if row[what]["unit"] == "ms" else 1)
signed = sum(row["lists"]["runs"] for row in rows.values())
mean = {w: sum(value(row, w) * row[w]["runs"] for row in rows.values()) / signed for w in ("lists", "bodies", "attempts-used")}
print(f"1. Means over {signed:,} signatures in {len(rows)} rows: {mean['lists']:.3f} lists, {mean['bodies'] / WIDTH:.3f} releases, {mean['attempts-used']:.2f} attempts")
weigh = lambda c, lists=mean["lists"], bodies=mean["bodies"]: lists * c[0] + bodies / WIDTH * c[1]
passes = lambda lists, bodies: lists + bodies / WIDTH
small = min(value(row, "cpu-party-online") for row in rows.values())  # work after the message that reads no seed


def other(row, lists=mean["lists"], bodies=mean["bodies"]):
    """Seconds after the message on AES, brought to these lists and bodies."""
    return small + (value(row, "cpu-party-online") - small) * passes(lists, bodies) / passes(value(row, "lists"), value(row, "bodies"))


aes, keccak, large = rows[13, 19, "aes", None], rows[13, 19, "keccak", None], rows[17, 25, "aes", None]
ran = value(keccak, "lists"), value(keccak, "bodies")
arc = weigh(Count(19, 6)(list(range(13))), *ran)
call = (value(keccak, "cpu-party-online") - other(aes, *ran)) / (arc * comb(18, 6))
four = LANES * TIME["keccak-24-four"]
print(f"2. At 13 of 19 the run on Keccak took {value(keccak, 'cpu-party-online'):.3f} s after the message, and {other(aes, *ran):.3f} s on AES at its lists and releases. "
      f"It made {arc:.1f} calls for each of {comb(18, 6):,} seeds, so a call took {call * 1e9:.0f} ns; four permutations side by side take {four * 1e9:.0f} ns alone")
dense = weigh(Count(19, 6, lambda first, count: 2 * count / WORDS / LANES)(list(range(13))), *ran)
check("a call takes 0.9 to 1.2 times four bare permutations; control: not if all lanes were full and no page started anew", 0.9 <= call / four <= 1.2 < call * arc / dense / four)

print("3. T of N | seeds | calls for a seed and signature: first T holders; mean, largest | over the first: mean, largest; share under 1.5 | seconds after the message: first, mean, largest; on AES")
found = {}
for t, n, f, row in ((13, 19, 6, aes), (17, 25, 8, large)):
    count, seeds = Count(n, f), comb(n - 1, f)
    every = [weigh(count(x)) for x in combinations(range(n), t)]
    first, middle, most = every[0], sum(every) / len(every), max(every)
    found[n] = [other(row) + x * seeds * call for x in (first, middle, most)]
    print(f"{t} of {n} | {seeds:,} | {first:.1f}; {middle:.1f}, {most:.1f} | {middle / first:.2f}, {most / first:.2f}; {sum(x < 1.5 * first for x in every) / len(every):.2%} | "
          + ", ".join(f"{x:.3g}" for x in found[n]) + f"; {other(row):.2g}")
    out = lambda to: sorted(set(range(n)) - set(min(zip(every, combinations(range(n), t)), key=lambda x: abs(x[0] - to))[1]))
    print(f"   holders left out by a set at the mean: {out(middle)}; by a worst set: {out(most)}")
count = Count(19, 6)
first = weigh(count(list(range(13))))
six = [weigh(count(x)) / first for x in combinations(range(19), 13) if len(arcs(x)) == 7]
wrap = [weigh(count(sorted((a + i) % 19 for i in range(13)))) / first for a in range(7, 19)]
print(f"4. Calls at 13 of 19 over those of the first holders: {len(six)} sets with six gaps {min(six):.2f} to {max(six):.2f}, mean {sum(six) / len(six):.2f}; arcs that wrap round {min(wrap):.2f} to {max(wrap):.2f}")
print("   the sets of code/frazil/examples/gaps.rs: holders left out | calls for a coin, for a release | over the first set")
for n, f, sets in ((19, 6, ((13, 14, 15, 16, 17, 18), (11, 12, 13, 14, 15, 16), (5, 6, 7, 8, 9, 10), (3, 4, 8, 9, 13, 14), (1, 3, 5, 7, 9, 11), (7, 9, 11, 13, 15, 17), (2, 5, 8, 11, 14, 17))),
                   (25, 8, (tuple(range(17, 25)), (7, 8, 9, 10, 11, 13, 15, 23), tuple(range(1, 16, 2))))):
    each = [Count(n, f)([i for i in range(n) if i not in out]) for out in sets]
    for out, x in zip(sets, each):
        print(f"   {list(out)} | {x[0]}, {x[1]} | {sum(x) / sum(each[0]):.2f}")

ahead = lambda row: value(row, "cpu-party-offline") * row["lists"]["runs"] / (row["rounds-offline"]["runs"] * row["lists"]["setting"]["batch"])  # seconds for an attempt
factor = ahead(keccak) / ahead(aes)
print(f"5. At 13 of 19 a batch took {factor:.1f} times as long on Keccak as on AES. A whole signature with this factor: T of N | s on AES | s on Keccak (times AES) for the first, a mean and the worst set")
for t, n, row in ((13, 19, aes), (17, 25, large)):
    batch = ahead(row) * mean["attempts-used"]
    print(f"   {t} of {n} | {batch + other(row):.3g} | " + ", ".join(f"{batch * factor + x:.3g} ({(batch * factor + x) / (batch + other(row)):.1f})" for x in found[n]))
sys.exit(bool(bad))
