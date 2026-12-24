"""Counts of work for the signers on seeds, with streams from AES and from Keccak (tour.md, the paragraph on the work of the four signers;
ideas/across/seed-engine.md, limits; proofs/seed-engine-packed.md, section 5).

Run:  python3 streams_keccak_work.py      (under a minute)

Counts take streams with their sums at 4.7 GB/s on AES (_cores.py), at 0.45 GB/s for one state of Keccak at a time, and at the rate that
cores_engine.out reads off the engine's rows for four states. Serac is read from coverings_adaptive_work.out, and frazil_work.py counts Frazil.
Yedoma is the model of exact_slots_costs.py, with its further sharings at the rate of AES, since they draw nothing. Nunatak on cores, in both forms,
takes the slower rate on the bits that a party draws: 32 for a residue (specs/seed-engine.md, section 1), once for both slots of a paired source,
and once for a blind in all slots. The exact form keeps the places and widths that seed_plain_costs.out prints.
Factors in parts 2, 4 and 5 go from count to count, and those in part 3 from row to row. A count on Keccak over a row on AES is no such factor:
the crates draw AES faster than the unit, do work that the counts lack, and start a page of Keccak anew for each short read.
"""
import contextlib
import io
import json
import re
import sys
from math import comb
from pathlib import Path

import _cores as CO
import _rounding_costs as RC

HERE, AES, bad = Path(__file__).resolve().parent, CO.AES, []
out = lambda name: (HERE / (name + ".out")).read_text()
FOUR = float(re.search(r"in the rows on Keccak [\d.]+ and ([\d.]+)", out("cores_engine"))[1])
RATES = (AES, 0.45 * 8e9, FOUR * 8e9)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": "part"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    return space


SP, NU = part("seed_plain_costs.py", "show = lambda"), part("nunatak_cores_costs.py", "show = lambda")
PK, PL, SE, counted = SP["PK"], SP["PL"], SP["SE"], SP["element"]


class Drawn(SE["Cores"]):
    """dealt, paired: bits of work for a dealer's residue and for one under a square or a cube, of which 32 are drawn. slow: the time of a drawn bit over that on AES."""
    dealt, paired, slow = 40, 80, 1

    def work(s, bits): return min(bits, 32) + max(bits - 32, 0) / s.slow

    def _deal(s, m, b, nu):
        bits, every, stream, down = super()._deal(m, b, nu)
        return bits, every, stream + (m["dealers"] / m["k"] - (m["k"] == 1)) * s.known * (s.work(s.dealt) - 40), down


class OnSlots(Drawn, PK["Slots"]):
    def batch(s, rows, leaves, ring=0, key_tags=0):
        x = super().batch(rows, leaves, ring, key_tags)
        return dict(x, stream=x["stream"] - 8 * (1 / s.show - 1) * s.M * s.keys * (s.l / 8 + s.l / 2 * bool(ring)) * (1 - 1 / s.slow))


PL.element = lambda e: tuple((a, b, c + (e.work(e.paired) - 80) * e.keys) for a, b, c in counted(e))


def at(rate, price, e=None, **sizes):
    """The price, on nine slots unless an engine is given, with drawn bits at this rate."""
    e = e or OnSlots(25, 8, 9, 9)
    e.__dict__.update(sizes, slow=AES / rate)
    CO.AES = rate
    try:
        return price(e)
    finally:
        CO.AES = AES


def plain(label, among):
    """The last cell of a row of seed_plain_costs.out: its kB sent and received, its seconds, and a price at its places and widths."""
    row = re.search(label + r" \|.*\| (\d+)/(\d+), (\S+) s (?:; \S+ \S+ )?\((.*)\)", out("seed_plain_costs"))
    b, bp, b2, pre, k, *widths = map(int, row[4].split(","))
    return (int(row[1]), int(row[2]), float(row[3])), lambda e: min(SP["price"](e, b, bp, b2, d, m, *widths, 3, among=among)
                                                                    for m in e.matrices() if m["k"] == k for d in PL.groups(e, b2) if d[0] == pre)


def stored(design, **setting):
    rows = (json.loads(x) for x in (HERE / f"../../../benchmarks/rows/{design}.jsonl").read_text().splitlines())
    return {r["what"]: r["value"] for r in rows if r["setting"] == setting}


print("1. Nunatak on cores in the exact form, which leaves the hash alone: core-seconds on AES, and of them for the residues under squares and cubes: at 80 and 40 bits of work for a residue | at 43 and 32")
PLAIN, good = {}, True
for name, label, among in (("nine in turns among 17", "8 corrupt among 25, 9 in turns among 17", 17), ("nine fixed signers", "8 corrupt among 25, 9 sign", None)):
    said, PLAIN[among] = plain(label, among)
    x, cells = at(AES, PLAIN[among]), []
    good &= (round(x[0]), round(x[1]), float("%.2g" % x[2])) == said
    for sizes in (dict(dealt=40, paired=80), dict(dealt=32, paired=32 * 4 / 3)):      # a second sum takes a third of the unit, whose sums take the factor 1.5
        whole, bare = at(AES, PLAIN[among], **sizes)[2], at(AES, PLAIN[among], **dict(sizes, paired=0))[2]
        cells.append("%.0f, %.0f (%.0f%%)" % (whole, whole - bare, 100 * (1 - bare / whole)))
    print(f"   {name}, %.0f/%.0f kB: " % x[:2] + " | ".join(cells), flush=True)
check("the first counts return the rows of seed_plain_costs.out", good)
check("control: five slots do not", round(PLAIN[17](OnSlots(25, 8, 9, 5))[0]) != plain("8 corrupt among 25, 9 in turns among 17", 17)[0][0])

print("2. Among 25 with 8 corrupt, core-seconds for a signature: counts on AES, at 0.45 and at %.2f GB/s | the last two over the first" % FOUR)
ROWS, spec = {}, dict(dealt=32, paired=32 * 4 / 3)
for among, name in ((17, "nine in turns among 17"), (None, "nine fixed signers")):
    ROWS["Nunatak on cores, " + name] = [at(r, lambda e: NU["best"](e, "binary", 3, among=among))[2] for r in RATES]
    ROWS["the exact form at 43 and 32 bits, " + name] = [at(r, PLAIN[among], **spec)[2] for r in RATES]
    ROWS["the exact form at 80 and 40 bits, " + name] = [at(r, PLAIN[among])[2] for r in RATES]
ROWS["Serac, 17 of 25"] = [float(x) for x in re.search(r"Serac, 25 holders, f = 8, d = 8: .*? on AES ([^,]+), at 0.45 GB/s ([^,]+),.* at [\d.]+ GB/s (\S+)", out("coverings_adaptive_work")).groups()]
YE = part("exact_slots_costs.py", "def aes_plain")


def yedoma(rate, price, size=32):
    CO.AES, YE["FORM"] = rate, 0.5 * rate / AES
    try:
        return float(price(YE["Row"](25, 8, 9, K=size))["secs"])
    finally:
        CO.AES = AES


ROWS["Yedoma, all 25 online"] = [yedoma(r, lambda row: row.later()) for r in RATES]
for name, (a, one, four) in ROWS.items():
    print(f"   {name}: %.3g, %.4g, %.3g | %.1f, %.1f" % (a, one, four, one / a, four / a))
said = [float(x) for x in re.findall(r"(?:among 17|nine sign), all seeds: .*, (\S+) s", out("seed_packed_costs"))]
check("Nunatak's counts on AES are those of seed_packed_costs.out", sorted(said) == sorted(float("%.2g" % ROWS[n][0]) for n in ROWS if "Nunatak" in n))
check("Yedoma's count on AES is that of exact_slots_costs.out", "%.2g" % ROWS["Yedoma, all 25 online"][0] == re.search(r"\(25, 8, 9\) [^|]*\|[^|]*\|[^|]*\| (\S+) ", out("exact_slots_costs"))[1])


def fresh(e, size):
    """A batch of Nunatak with new items only, at the places of its row."""
    b, bp, r, r2, k = NU["best"](e, "binary", 3)[8]
    m, (pre, low, masks) = min((m for m in e.matrices() if m["k"] == k), key=lambda m: e.total([(e.core(18, m), 1, 1536)])[0]), e.digits(r2)[0]
    items = [(e.core(bp, m, "binary", pre), size, 1536), (e.attempt(r, r2, "binary", low, masks), size, 1536), (e.nonce(b, m), size, 1280)]
    fx = e.batch(*(sum(x[key] * c * n for x, c, n in items) for key in ("rows", "leaves")))
    return e.total(items, 0, dict(fx, stream=fx["stream"] + size * e.tags_ahead("binary") * 8 * e.keys))


blocks = lambda secs: (secs[1] - secs[0]) / (1 / RATES[1] - 1 / RATES[0]) / comb(24, 8) / 128      # drawn from the mean seed
drawn = lambda part: (blocks([at(r, lambda e: fresh(e, 64 // part))[2] for r in RATES[:2]]), blocks([yedoma(r, lambda row: row.batch(row.a, 36), 36 // part) for r in RATES[:2]]))
laid = (sum(2 ** float(x) for x in re.search(r"8 among 25, slots \| (\S+) (\S+) (\S+);", out("nunatak_cores_terms")).groups()),
        int(re.search(r"slots 9\n.*\n.*\n  batch of 36 attempts and gates: (\d+) blocks", (HERE / "../../yedoma/runs/streams.txt").read_text())[1]))
fits = lambda got: [0.6 < x / y < 1 for x, y in zip(got, laid)]
check("a batch of new items draws %d blocks from the mean seed for Nunatak (64 attempts) and %d for Yedoma (36), or 0.6 to 1 of all regions of the programs (%d and %d), of which a seed skips those of owners in its set; control: batches of half the size do not"
      % (*drawn(1), *laid), all(fits(drawn(1))) and not any(fits(drawn(2))))

print("3. Rows on Keccak (four states) over rows on AES")
ratio = lambda design, what, **s: stored(design, streams="keccak", **s)[what] / stored(design, streams="aes", **s)[what]
print("   the engine, a batch of gates and a batch with links: " + "; ".join(f"among {n} %.1f and %.1f" % tuple(ratio("seed-engine", "cpu-party-batch", t=t, n=n, f=t - 1, batch=b, rows=r) for b, r in (("gates", 2 ** 20), ("ties", ties)))
                                                                         for t, n, ties in ((7, 13, 1179648), (9, 17, 1507328))))
print("   Frazil at 13 of 19 in three rounds, as run: %.1f" % ratio("frazil", "cpu-party", t=13, n=19, f=6, rounds=3, width=3, ahead=3, length=9, batch=35, slots=7, circuits="deep", keygen="run"))

print("4. The window at m = 196 on the engine with folds: core-seconds on AES, and the factors at 0.45 and %.2f GB/s, with all bits of its streams at the slower rate" % FOUR)
cells = []
for M, f, T in ((5, 2, 3), (9, 4, 5), (13, 6, 7), (17, 8, 9), (25, 8, 17), (25, 12, 13)):
    secs = []
    for r in RATES:
        CO.AES = RC.AES = r
        secs.append(RC.window(SE["variant"](SE["Rounding"], M, f, T), 196)["secs"])
    CO.AES = RC.AES = AES
    cells.append(f"{T} of {M}: %.2g, %.1f, %.1f" % (secs[0], secs[1] / secs[0], secs[2] / secs[0]))
print("   " + "; ".join(cells))

print("5. Other rows of Table 1 in ideas/across/seed-engine.md: kB sent, core-seconds on AES, and the same factors")
LO = part("local_cores_costs.py", 'print("1. Controls")')
local = lambda e: LO["pick"]([x for x in LO["table"](e, LO["RAMP"], "ring", 128, zbits=23) if x[3][1:3] == (11, 9)], 16)[0]      # the cells and digits of seed_packed_costs.py
got = []
for name, price, make in (("Nunatak on cores, 9 of 17", lambda e: NU["best"](e, "binary", 3), lambda: Drawn(17, 8, 9)), ("the exact form at 80 and 40 bits, 9 of 17", plain("   9 of 17", None)[1], lambda: Drawn(17, 8, 9)),
                          ("local tests, 17 of 25 on nine slots", local, lambda: OnSlots(25, 8, 17, 9))):
    x = [at(r, price, make()) for r in RATES]
    got.append(round(x[0][0]))
    print(f"   {name}: %.0f, %.2g, %.1f, %.1f" % (x[0][0], x[0][2], x[1][2] / x[0][2], x[2][2] / x[0][2]), flush=True)
said = [int(re.search(p, out(s))[1]) for s, p in (("seed_engine_costs", r"9 of 17 \| \S+ -> (\d+)/"), ("seed_plain_costs", r"9 of 17 \|.*\| (\d+)/"), ("seed_packed_costs", r"ring top, all seeds: .*? \| \d+, (\d+),"))]
check("these rows send the kB of their scripts", got == said)
sys.exit(1 if bad else 0)
