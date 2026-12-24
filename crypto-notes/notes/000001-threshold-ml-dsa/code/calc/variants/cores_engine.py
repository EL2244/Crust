"""The engine of proofs/cores.md: controls, matrices and the table of costs.

Run:  python3 cores_engine.py

Section 1 prices the rows of nunatak_leaders_costs.out in the same units. Section 2 finds the distance of each matrix modulo q, over all hyperplanes
through k - 1 kinds of column. Section 3 gives one party's load when all preparers share it evenly, at b = 18, r = 11 and r2 = 9.
Section 4 sets the rate of streams in these counts beside the rows of benchmarks/rows/seed-engine.jsonl.
"""
import json
import sys
from itertools import combinations
from math import comb
from pathlib import Path

from _cores import AES, MATRICES, Q, Engine, adders, column_shows, cut, depth, noise, shows
from _leaders_rows import TABLE

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


def leaders(f, b, bp, ur, uy, fy, attempts, nonces, more=0):
    """Nunatak with leaders: its own circuit, attempts and tags, in batches of 32."""
    e = Engine(2 * f + 1, f, f + 1, exact=False)
    c, y = e.core(bp + more, e.matrices()[0]), e.nonce(b + more, e.matrices()[0])
    y["show"] -= 2 * (f + 1)
    c["deal"] += f * (24 + ur + uy * 1280 / 1536)
    on = attempts * (768 + 32 * f + 4416) + nonces * (3680 + 32 * f) + (uy + fy + 3) * 160 * (f / 2 + 1)
    fx = e.batch(32 * 1536 * c["rows"] * 1.3, 32 * 1536 * 40 * f, key_tags=11)
    fx["sent"] += (nonces + 2 * attempts) * (f + 1) * 1024 / attempts
    return e.total([(c, attempts, 1536), (y, nonces, 1280)], on, fx, attempts / 32)[0]


print("1. Controls")
ROWS = [(*r, *(TABLE[r[0]][i] for i in (0, 3, 1))) for r in ((2, 19, 15, 4, 4, 5), (3, 19, 14, 5, 5, 3), (4, 19, 14, 5, 6, 2), (6, 20, 14, 4, 4, 4), (8, 17, 14, 4, 6, 1))]
got = [leaders(*r[:-1]) for r in ROWS]
print("   Nunatak with leaders:", [round(x) for x in got], "against", [round(r[-1]) for r in ROWS])
check("within 2% of the rows of nunatak_leaders_costs.out", all(abs(x / r[-1] - 1) < 0.02 for x, r in zip(got, ROWS)))
check("with two more places in each adder every row misses by more than 2%", all(leaders(*r[:-1], more=2) / r[-1] > 1.02 for r in ROWS))


def det(rows):
    rows, d = [r[:] for r in rows], 1
    for c in range(len(rows)):
        p = next((i for i in range(c, len(rows)) if rows[i][c] % Q), None)
        if p is None:
            return 0
        rows[c], rows[p], d = rows[p], rows[c], d * rows[p][c] * (1 if p == c else -1) % Q
        for i in range(c + 1, len(rows)):
            t = rows[i][c] * pow(rows[c][c], -1, Q) % Q
            rows[i] = [(x - t * y) % Q for x, y in zip(rows[i], rows[c])]
    return d


def distance(cols, k):
    best = sum(c for _, c in cols)
    for vs in combinations([p for p, _ in cols], k - 1):
        normal = [(-1) ** j * det([v[:j] + v[j + 1:] for v in vs]) for j in range(k)]
        if any(x % Q for x in normal):
            best = min(best, sum(c for p, c in cols if sum(x * y for x, y in zip(p, normal)) % Q))
    return best


print("\n2. Matrices: f, outputs, dealers, additions, weight, distance, Shows for an output on 22 places")
good = True
for m in sorted(MATRICES, key=lambda m: (m["f"], m["k"], m["dealers"])):
    d, inner = distance(m["cols"], m["k"]), adders(m)
    good &= d > m["f"] and m["dealers"] == sum(c for _, c in m["cols"]) and m["weight"] == max(sum(abs(p[r]) * c for p, c in m["cols"]) for r in range(m["k"]))
    print("  ", m["f"], m["k"], m["dealers"], sum(len(x) - 1 for x in inner[0] + inner[1]), m["weight"], d, round(shows(m, 22), 1))
check("each matrix keeps its rank after any f columns are removed", good)
five = next(m for m in MATRICES if (m["f"], m["k"], m["weight"]) == (12, 5, 14))
check("control: with one dealer of each kind removed in turn, the matrix of 33 additions loses its distance of 13 in some case",
      min(distance([[p, c - (i == j)] for j, (p, c) in enumerate(five["cols"])], 5) for i in range(len(five["cols"]))) == 12)
print(f"   leaders at f = 12: {shows(dict(k=1, dealers=13), 22):.0f} Shows; binary top at f = 12 and 8: {column_shows([14, 13, 13, 13]) + 0}, {column_shows([10, 9, 9, 9])} Shows beside the carry")
print(f"   cut at weight 14 and b = 18: {cut(14, 18)} points and 16 for the cells, {1 - (1 - (cut(14, 18) + 16) / Q) ** 1536:.3f} of the passes; noise at 25 signers {noise(25, 11, 9):.0f}")

SIX = 6 * len((Path(__file__).resolve().parent / "_cores_six_sets.txt").read_text().splitlines()[1].split())      # keys of six parties at one party, for packed rows (cores_six_sets.py)
print("\n3. kB and core-seconds; a batch has 128 attempts and 24 new cores")
for name, e in ([("f 12 of 25, all seeds", Engine(25, 12, 25))] + [(f"   keys of {g}", Engine(25, 12, 25, g)) for g in (7, 5, 3, 2)]
                + [("f 8 of 17, all seeds", Engine(17, 8, 17)), ("f 8 of 25, all seeds", Engine(25, 8, 25)), ("   packed", Engine(25, 8, 25, k=5)),
                   ("   packed by 3, blocks of 10", Engine(25, 8, 25, k=3, u=10))] + [(f"   packed, keys of {g}", Engine(25, 8, 25, g, 5)) for g in (5, 3, 2)]):
    one, (pre, low, mk) = lambda l, n=1536: e.total([(l, 1, n)]), e.digits(9)[-1]
    m = min(e.matrices(), key=lambda m: one(e.core(18, m, "ring", pre))[0] * (1 + cut(m["weight"], 18) * 1536 / Q))
    c, ring, binary = e.core(18, m, "ring", pre), e.attempt(11, 9, "ring", low, mk), e.attempt(11, 9, "binary", low, mk)
    fx = e.batch(1536 * (24 * c["rows"] + 128 * low), 1536 * 24 * c["leaves"], 1536 * (72 + 128))
    print("%-29s keys %9s, AND %.2f bits, %d outputs | core %.0f sent, %.0f received, %.2g s (binary %.0f; leaders %.0f) | attempt %.1f ring, %.1f binary | nonce %.0f | batch %.0f, %.2g s | adders %d rounds" % (
        name, f"{round(e.keys + (SIX if e.g and e.k > 1 else 0)):,}", e.show * e.win / e.M + e.mask, m["k"], *one(c), one(e.core(18, m, "binary", pre))[0], one(e.core(18, e.matrices()[0], "ring", pre))[0],
        one(ring)[0], one(binary)[0], one(e.nonce(20, m), 1280)[0], fx["sent"] / 1e3, e.total([], 0, fx)[2], depth(m, 22)))
print("seeds: MB sent at set-up and stored,", [(round(comb(N, f) * (N - f - 2) * 32 / N / 1e6, 1), round(comb(N - 1, f) * 32 / 1e6, 1)) for N, f in ((25, 12), (25, 8), (17, 8))])
e = Engine(25, 12, 25)
print("check after the message, bytes and rounds: 25 signers", e.check("binary"), e.check("ring"), "| 17", Engine(17, 8, 17).check("binary"), Engine(17, 8, 17).check("ring"),
      "| tags at 13:", Engine(25, 12, 13).check("binary"), Engine(25, 12, 13).check("ring"), "and ahead", Engine(25, 12, 13).tags_ahead("binary"), Engine(25, 12, 13).tags_ahead("ring"))
print("deviation that a joint dither adds to w at f = 12 and 8 among 25:", [round((comb(25, f) * 255 / 12) ** 0.5 / 16) for f in (12, 8)])

print("\n4. Streams with their sums, GB a second. The crate's batch of gates draws 17 sources and 16 masks of 2^16 bits from each seed, and all added time is charged to them")
BENCH = map(json.loads, (Path(__file__).resolve().parent / "../../../benchmarks/rows/seed-engine.jsonl").read_text().splitlines())
secs = {(r["setting"]["streams"], r["setting"]["n"]): r["value"] / 1e3 for r in BENCH if r["what"] == "cpu-party-batch" and r["setting"]["batch"] == "gates"}
rate = lambda form, a, b: 33 * 2 ** 16 * (comb(b - 1, b // 2) - comb(a - 1, a // 2)) / (secs[form, b] - secs[form, a])
aes, keccak = ([rate(form, *x) for x in ((9, 13), (13, 17))] for form in ("aes", "keccak"))
print("   in the counts %.1f; in the rows from 9 to 13 holders %.1f, and from 13 to 17 %.1f; in the rows on Keccak %.2f and %.2f" % tuple(x / 8e9 for x in (AES, *aes, *keccak)))
check("the rows on AES give 2.3 to 2.7 times the rate of the counts; control: the rows on Keccak give about a sixth of it", all(2.3 < x / AES < 2.7 for x in aes) and all(0.15 < x / AES < 0.18 for x in keccak))
sys.exit(1 if bad else 0)
