"""The Lean figures for Moulin in blocks, priced at their caps on calls.

Run: python3 block_figures.py
It serves proofs/block-sessions.md (section 6), lean/GUIDE-graupel.md and the rows under lean/Block, which it scans for figures that name no limit on Y. Levels and prices are
read from margins/tables.out and follow the linear rule of security/margins.md, so each figure is an estimate. Logarithms are to base 2.
"""
import re
import sys
from math import comb, log2
from pathlib import Path

TABLES = (Path(__file__).resolve().parent.parent / "margins/tables.out").read_text().splitlines()
ok = True


def chk(name, x, lo, hi, control=False):
    """The page's figure is met if lo <= x <= hi, and a control must miss it."""
    global ok
    hit = lo <= x <= hi
    ok &= hit != control
    word = ("MISSED" if hit else "seen") + " control," if control else "pass" if hit else "FAIL"
    print("%s %s: %.2f %s [%g, %g]" % (word, name, x, "outside" if control else "in", lo, hi))


def row(name):
    line = next(x for x in TABLES if x.startswith("| " + name) and re.search(r"\| \d+\.\d \| \d+\.\d \|", x))
    return [float(c) for c in line.split("|") if re.fullmatch(r" \d+\.\d ", c)]


level = {m: row(m + " |")[0] for m in ("core", "gates", "q40", "q64")}
call = {"core": 0, "gates": 18, "q40": 21, "q64": 21}  # bits of work in one call of the hash, Table 1 of security/margins.md
kem = dict(zip(("core", "gates"), (row("ML-KEM-1024, MLWE")[i] for i in (1, 4))))
ring = dict(zip(("core", "gates"), (row("Unaided Moulin's engine")[i] for i in (1, 3))))
module = dict(zip(("core", "gates"), (row("Unaided Moulin's escrow")[i] for i in (1, 3))))

print("MoulinBlock.Active.Free.Main.figure, classical calls")


def figure(calls, model, c, e, power=True):
    """The figure at 2^calls calls to all hashes together, with a 256-bit key for the PRF and collisions on 512 bits."""
    adv = lambda bits: min(1.0, 2.0 ** (calls + call[model] - bits))
    return (c * adv(level[model]) ** e if power else 0) + 2.0**38 * (adv(kem[model]) + 3 * 2.0 ** (calls - 256)) + \
        6.01 * 2.0**64 * adv(ring[model]) + 1.002 * 2.0**94 * adv(module[model]) + 2.0 ** (2 * calls - 512) + 0.7 * 2.0**-66


def void(*x, **k):
    """The count of calls, to a hundredth of a bit, at which the figure reaches 1."""
    return next(n / 100 for n in range(12800, 25600) if figure(n / 100, *x, **k) >= 1)


for model, stock, low in (("core", 181.0, -53), ("gates", 185.8, -58)):
    chk("%s, calls that the level of a stock key buys" % model, level[model] - call[model], stock - 0.05, stock + 0.05)
    for c, e in ((1.062, 0.9991), (1.092, 0.999)):
        chk("%s, factor %.3f, calls at which the figure reaches 1" % (model, c), void(model, c, e), stock - 0.15, stock)
        chk("%s, factor %.3f, the figure at the cap of 2^190 calls" % (model, c), figure(190, model, c, e), 1, 2)
        chk("%s, factor %.3f, the figure at 2^128 calls" % (model, c), log2(figure(128, model, c, e)), low - 0.5, low + 0.5)
        chk("%s, factor %.3f, calls at which it reaches 1 without the power" % (model, c), void(model, c, e, power=False), 128, 190, control=True)

print("BlockLists.Main.in_numbers, quantum calls")
challenges = log2(comb(256, 49)) + 49
search = lambda q, d: 2 + q + d - challenges  # the rule on searches, 4 q d over the count of challenges
chk("challenges of ML-DSA-65", challenges, 225.25, 225.35)
chk("depth 2^40 in gates, calls that the level of a stock key buys", level["q40"] - call["q40"], 170.75, 170.85)
chk("depth 2^64, the same", level["q64"] - call["q64"], 168.85, 168.95)
chk("the search at 2^128 calls in 2^64 layers", search(128, 64), -31.5, -31)
chk("calls times layers at which the rule reaches 1", -search(0, 0), 223.25, 223.35)
chk("the search at 2^180 calls in 2^64 layers", search(180, 64), -512, 0, control=True)

print("Block.in_numbers and the figures at release, classical calls")
stock = {m: level[m] - call[m] for m in ("core", "gates")}
for model, rest, low, cap, moves in (("core", 110.0, -53.0, -1.0, 169.2), ("gates", 114.8, -57.8, -5.8, 174.0)):
    chk("%s, calls at which Y passes 2^-71" % model, stock[model] - 71, rest - 0.05, rest + 0.05)
    chk("%s, Y at 2^128 calls" % model, 128 - stock[model], low - 0.05, low + 0.05)
    chk("%s, Y at 2^180 calls" % model, 180 - stock[model], cap - 0.05, cap + 0.05)
    chk("%s, moves that reach the level, at 462 + 64 * 48 calls each" % model, stock[model] - log2(462 + 64 * 48), moves - 0.05, moves + 0.05)
chk("bits fewer for lists", log2(478), 8.85, 8.95)
reach = lambda model, c, e: stock[model] - log2(c) / e  # the calls at which c Y^e is 1
for c, e, at in ((2.41, 0.999, 179.7), (2.71, 0.9991, 179.6), (3.03, 0.9976, 179.4), (3.17, 0.9982, 179.3), (3.26, 0.9991, 179.3), (3.81, 0.9982, 179.1)):
    chk("core, factor %.2f, calls at which the figure reaches 1" % c, reach("core", c, e), at - 0.05, at + 0.05)
chk("gates, factor 3.81, the same", reach("gates", 3.81, 0.9982), 128, 180, control=True)
chk("core, factor 1.37, the same", reach("core", 1.37, 0.9976), 128, 180, control=True)
chk("a forger's search at 2^180 calls, three for a try", 180 - log2(3) - challenges, -48, -46.5)
chk("the quantum step to the published problem at 2^128 quantum and as many classical calls", 3 * log2(3 * 2**128 + 2) - 383, 0, 6)
chk("classical calls at which the quantum step is void", 383 / 3, 127.5, 128)
chk("moves at which it is void", 383 / 3 - log2(3534), 115.5, 116)
step = (3534 * 2.0**180) ** 2 / 2.0**384
chk("factor 1.37 on the classical step at 2^180 moves", 1.37 * step**0.9976, 1, 1.1)
chk("factor 1.24, the same", 1.24 * step**0.9982, 1, 2, control=True)
chk("bits more for a move under many keys", log2((39 + 2 * 3534) / 3534), 1, 1.01)
chk("layers from which the search voids a figure at 2^180 quantum calls", challenges - 180, 45, 45.5)

print("Rows that give or cite a figure name its limits on Y")
LEAN = Path(__file__).resolve().parents[3] / "lean"
rows = [x for d in ("Block", "ties/Refine/MoulinBlock") for p in sorted((LEAN / d).rglob("TOPS.txt")) for x in p.read_text().splitlines()]
FIGURE = r"\S*(numbers|priced|figure|at_caps|lead)"
gives = lambda x: bool(re.match(FIGURE + " ", x) and re.search(r"Y\^|(figures?|bounds?) of " + FIGURE + r"|\(k, e\)", x))
told = lambda x: bool(re.search(r"limits (on Y|of \S*in_numbers)|priced at 1|Y leads|makes Y near 1", x))
silent = [x.split()[0] for x in rows if gives(x) and not told(x)]
chk("rows with a figure, counted up to 30", min(30, sum(map(gives, rows))), 30, 30)
chk("of these, rows that name no limit" + "".join(" " + x for x in silent), len(silent), 0, 0)
planted = ["A.in_numbers A At 2^180 calls the chance is at most 2.71 Y^0.9991 + 2^-71.", "B.numbers B The bounds of A.in_numbers, with its premises, hold."]
chk("planted rows that name no limit", sum(gives(x) and not told(x) for x in planted), 0, 1, control=True)

print("all pass" if ok else "FAILED")
sys.exit(0 if ok else 1)
