"""The count of work of the engine on seeds beside the runs of its crate (proofs/seed-engine.md, section 9: the paragraph Work and the core-seconds of Table 4).

Run:  python3 seed_engine_work.py

The units are those that seed_engine_costs.py and _cores.py set. The runs are the rows cpu-party-batch on AES of benchmarks/rows/seed-engine.jsonl, for the
busiest of 2f + 1 parties, on the two batches of code/seed-engine/benches/rows.rs. Gates: 2^20 products of bits in 16 layers. Ties: f dealers with 2^15
residues each, their bits, an adder and the link, where the busiest party is a dealer. Unlike Table 4, both sides hold the streams of the places too.
The count leaves out pads, the chain and the tags of the batch of ties. Part 3 is a rough fit. Its times hold all that a party does beside its streams,
pads and the chain too, and it takes a product to cost the same in both batches. These batches have no values modulo 2^n, so they do not test the unit
for a row in such a ring. For the signers that check there, see part 7 of moulin_cores_costs.py and frazil_work.py.
"""
import contextlib
import io
import json
import sys
from math import comb
from pathlib import Path

from _cores import AES

HERE, bad = Path(__file__).resolve().parent, []
space = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "x"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_engine_costs.py").read_text().split("class Cores")[0], space)
batch, tree = space["batch"], space["tree"]
T256, TRING, LEAF, TREE, FOLD, WIDE = (space[x] for x in ("T256", "TRING", "LEAF", "TREE", "FOLD", "WIDE"))
ROWS = [json.loads(x) for x in (HERE / "../../../benchmarks/rows/seed-engine.jsonl").read_text().splitlines()]
RUN = {(r["setting"]["batch"], r["setting"]["n"]): (r["value"] / 1e3, r["setting"]["rows"]) for r in ROWS if r["what"] == "cpu-party-batch" and r["setting"]["streams"] == "aes"}
SIZES, LANES = sorted({n for _, n in RUN}), 2 ** 15
OWN = 23 * LANES + 66 * 9      # leaves of one dealer: the bits of its numbers, and those of N_t and k_t for nine sums


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    bad.extend([] if holds else [name])


def carries(columns):
    """Kept carries of an adder on columns of these heights, which drops the carries out of the last one."""
    carry = total = 0
    for height in columns[:-1]:
        carry = (height + carry) // 2
        total += carry
    return total


def gates(M):
    """Bits of stream, products of bits, leaves of all dealers and of this party, and seconds for the keys of labels."""
    x = batch(M, M // 2, 2 ** 20)
    return 33 * 2 ** 16 * comb(M - 1, M // 2) + x["stream"], 2 ** 20, 0, 0, x["labels"]


def ties(M, first=2):
    """The same for a dealer. Each of its seeds gives one residue a lane. The adder has five columns of f + 1 bits, and f + 1 more in the first."""
    f = M // 2
    keys, known, kept = comb(M - 1, f), comb(M - 2, f), carries([first * (f + 1)] + [f + 1] * 4) + 1
    products = (kept + f) * LANES      # and an own claim for each dealer
    x = batch(M, f, products, M * OWN)
    inputs = 24 * LANES + 256 * tree(x["d"])[0] + 89 * 9
    return (32 + kept) * LANES * keys + inputs * (keys + (f - 1) * known) + x["stream"] - x["masks"], products, f * OWN, OWN, x["labels"]


def count(x, scale=1):
    return x[0] / AES, scale * T256 * (x[1] * FOLD + x[2] * LEAF + x[3] * TREE), x[4]


print("1. Units, ns: a product in K %.0f, and %.0f at 260 bits; a product of bits %.0f; a leaf %.0f at each party and %.0f more at its dealer; a row in the ring of four bits %.0f"
      % tuple(1e9 * x for x in (T256, batch(3, 1, 2 ** 20, l=260)["secs"] / batch(3, 1, 2 ** 20)["secs"] * T256, FOLD * T256, LEAF * T256, TREE * T256, WIDE * TRING)))
fits = lambda first: [RUN["ties", M][1] == ties(M, first)[1] + LANES for M in SIZES]      # one open place has a row and no product
check("the products and one open place give the rows that the batch of ties reports; control: not with f + 1 bits in the first column", all(fits(2)) and not any(fits(1)))

print("2. Core-seconds of a batch: holders | count (streams, products, labels) | run | count over run")
FORMS, ratio = (("gates", gates), ("ties", ties)), {}
for name, form in FORMS:
    for M in SIZES:
        c, run = count(form(M)), RUN[name, M][0]
        ratio[name, M] = sum(c) / run
        print("   %s, %d | %.3g (%.2g, %.2g, %.2g) | %.3g | %.1f" % (name, M, sum(c), *c, run, ratio[name, M]))
print("   the count is %.1f to %.1f times the run on gates, and %.1f to %.1f on ties" % tuple(f(v for (b, _), v in ratio.items() if b == name) for name, _ in FORMS for f in (min, max)))
check("the count lies above each run; control: with products at a tenth of their units it lies under some",
      min(ratio.values()) > 1 and any(sum(count(form(M), 0.1)) < RUN[name, M][0] for name, form in FORMS for M in SIZES))
check("products lead in the count up to 13 holders, and streams among 17", all((count(form(M))[1] > count(form(M))[0]) == (M < 17) for _, form in FORMS for M in SIZES))

print("3. A fit on points of four bits (5 to 13 holders): streams from the gates among 9 and 13, a product from the gates among 5 or 9, leaves from the ties among 5 and 9")
rate = (gates(13)[0] - gates(9)[0]) / (RUN["gates", 13][0] - RUN["gates", 9][0])
print("   streams %.1f GB a second, where the unit is %.1f" % (rate / 8e9, AES / 8e9))
fit = {}
for at in (5, 9):
    bit = (RUN["gates", at][0] - gates(at)[0] / rate) / 2 ** 20
    rest = lambda M: RUN["ties", M][0] - ties(M)[0] / rate - ties(M)[1] * bit
    leaf = (rest(9) - rest(5)) / (ties(9)[2] - ties(5)[2])
    fit[at] = bit, leaf, (rest(5) - ties(5)[2] * leaf) / OWN
    print("   from the gates among %d, ns: a product of bits %.1f; a leaf %.1f at each party and %.0f more at its dealer" % (at, *(1e9 * x for x in fit[at])))
check("the two times of a product lie within 15% of each other and under a sixth of the unit", fit[5][0] < fit[9][0] < 1.15 * fit[5][0] and fit[9][0] < FOLD * T256 / 6)
at13 = lambda r: ties(13)[0] / r + sum(a * b for a, b in zip(ties(13)[1:4], fit[5]))
check("the rate of streams and growth in f give the ties among 13 as %.3g s, within a tenth of the row (%.3g); control: streams at their unit miss it by over a quarter" % (at13(rate), RUN["ties", 13][0]),
      abs(at13(rate) / RUN["ties", 13][0] - 1) < 0.1 and at13(AES) / RUN["ties", 13][0] > 5 / 4)
sys.exit(1 if bad else 0)
