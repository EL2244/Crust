"""Where the bounds of majority Moulin, helped Moulin and Moulin in blocks end, beside their caps on calls.

Run: python3 moulin_caps.py
It serves proofs/block-sessions.md, proofs/moulin-majority.md, security/ladder-hidden.md, ideas/test-hidden/moulin-majority.md,
proofs/moulin-majority-lopsided.md, lean/GUIDE-moulin.md, lean/GUIDE-graupel.md and the lists of claims.
Caps and terms are read from the Lean statements or matched against their text. Prices are the stored
ones of ../margins under the linear rule, with a solver's work counted as the forger's calls, so each priced figure is an estimate.
Logarithms are to base 2.
"""
import importlib
import os
import re
import sys
from functools import cache
from math import comb, log2, sqrt

HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(HERE, "..", "..", "..", "lean")
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
e = importlib.import_module("_entries")  # the shared module of the folder margins

ok = True


def chk(name, x, lo, hi):
    """The page's figure is met if lo <= x <= hi."""
    global ok
    ok &= lo <= x <= hi
    print("%s %s: %.2f in [%g, %g]" % ("pass" if lo <= x <= hi else "FAIL", name, x, lo, hi))


def holds(name, good):
    global ok
    ok &= bool(good)
    print("%s %s" % ("pass" if good else "FAIL", name))


def seen(name, x, lo, hi):
    """A control, which must miss the figure."""
    global ok
    ok &= not lo <= x <= hi
    print("%s control, %s: %.2f outside [%g, %g]" % ("MISSED" if lo <= x <= hi else "seen", name, x, lo, hi))


def text(name):
    return open(os.path.join(LEAN, name), encoding="utf-8").read()


def first(test, lo=64, hi=260):
    """The least exponent, to a hundredth, at which the test holds."""
    return next(x / 100 for x in range(100 * lo, 100 * hi) if test(x / 100))


def work(calls, model):
    return calls + (18 if model == "gates" else 0)


stock = {m: e.mg.yardstick(e.pricers[m], False) for m in ("core", "gates", "q40")}
price = cache(lambda m, name: e.pricers[m].price(name))
challenges = log2(comb(256, 49)) + 49

print("1. The cap on calls of majority and helped Moulin, and the terms of the keys")
chk("core, calls at which Y is priced at 1", stock["core"], 180.95, 181.05)
chk("gates, the same", stock["gates"] - 18, 185.75, 185.85)
for folder in ("MoulinMajority", "MoulinHelped"):
    clean = text(folder + "/Model/CleanBound.lean")
    holds(folder + " has the factor, the power and the cap on keys used below", "1.07 * advantage G κ A ^ (511 / 512 : ℝ)" in clean and re.search(r"G\.maxKeys ≤ 2 \^ 23(?!\d)", clean))
keys = lambda y, n=2.0**23: n * 1.07 * min(1.0, y) ** (511 / 512)
chk("core, calls at which the terms of 2^23 keys reach 1", first(lambda x: keys(2 ** (work(x, "core") - stock["core"])) >= 1), 157.5, 158.5)
chk("gates, the same", first(lambda x: keys(2 ** (work(x, "gates") - stock["gates"])) >= 1), 162.5, 163.5)
seen("gates, one key in place of 2^23", first(lambda x: keys(2 ** (work(x, "gates") - stock["gates"]), 1) >= 1), 162.5, 163.5)
chk("quantum calls at 2^21 gates, the same", first(lambda x: keys(2 ** (x + 21 - stock["q40"])) >= 1), 147.5, 148.5)
chk("collisions on mu, classical calls at which n^2 / 2^513 is 1", 513 / 2, 256.5, 256.5)
holds("  the term is that of the statement", "(n + 1024 * (M + 2)) ^ 2 / 2 ^ 513" in text("MoulinMajority/Statement.lean"))
lop = "mlwe-wide"  # the lopsided key
chk("core, price of " + lop, price("core", lop), 187.45, 187.55)
chk("gates, the same in calls", price("gates", lop) - 18, 190.35, 190.45)
chk("calls times depth at which 4 d n over the challenges is 1", challenges - 2, 222.5, 223.5)
chk("calls times depth at which it takes the terms of 2^23 keys to 1", first(lambda x: keys(4 * 2 ** (x - challenges)) >= 1), 199.5, 200.5)

print("2. The hash terms of the closed bounds on the code")
own = int(re.search(r"def own \(M : ℕ\) : ℕ := 2 \^ (\d+) \* \(M \+ 2\)", text("MoulinMajority/Model/Bytes/CleanBound.lean"))[1])
mixed = "(8 * √(2 * δ * c) + √(6 * n)) ^ 2 * ((c + n) * γ)"
holds("Mix.price is the term used below", mixed in text("MoulinMajority/Model/Bytes/MixedQueries.lean"))
mix = lambda c, d, n, g: (8 * sqrt(2 * d * c) + sqrt(6 * n)) ** 2 * ((c + n) * g)
for name, moves in (("MoulinHelped/Statement.lean", 56), ("MoulinHelped/Attempts/Statement.lean", 89),
                    ("MoulinMajority/Statement.lean", 56), ("MoulinMajority/Attempts/Statement.lean", 89)):
    s = text("ties/Refine/" + name)
    caps = set(re.findall(r"2 \* M\)? ≤ 2 \^ (\d+)", s))
    classical = set(re.findall(r"wins A ≤ x A[^+]* \+ (\d+) \* c / 2 \^ 256 \+ (\d+) \* c \^ 2 / 2 \^ 512\)", s))
    quantum = set(re.findall(r"\((\d+) \* √\(d \* n / 2 \^ 256\) \+ (\d+) \* √\(2 \* d \* n \* own \(2 \* M\) / 2 \^ 512\)", s))
    inner = set(re.findall(r"(\d+) \* c / 2 \^ 256 \+ (\d+) \* c \^ 2 / 2 \^ 512 \+\s+(\d+) \* Mix.price \(3 \* n\) \(3 \* d\) c", s))
    holds("%s has one cap and one form of each term" % name, [len(x) for x in (caps, classical, quantum, inner)] == [1] * 4)
    holds("  the count c and the last argument of Mix.price are those used below", s.count("2 * (n + 2 * M : ℕ) + own (2 * M)") == s.count("2 * (h + 2 * M : ℕ) + own (2 * M)") == s.count("c (1 / 2 ^ 512)") == 2)
    (cap,), ((a, b),), ((u, v),), ((a2, b2, k),) = [[tuple(map(int, y)) if isinstance(y, tuple) else int(y) for y in x] for x in (caps, classical, quantum, inner)]
    M = 2.0**moves
    mine = 2.0**own * (2 * M + 2)
    count = lambda n: 2 * (n + 2 * M) + mine
    hashed = lambda x: a * count(2**x) / 2**256 + b * (count(2**x) / 2**256) ** 2

    def deep(n, d):
        c = count(0)
        return (u * sqrt(d * n / 2**256) + v * sqrt(2 * d * n / 2**256 * mine / 2**256) +
                sqrt(a2 * c / 2**256 + b2 * (c / 2**256) ** 2 + k * mix(3 * n, 3 * d, c, 2.0**-512))) ** 2

    chk("  cap on calls", cap, 258, 258)
    chk("  classical terms at 2^180 calls and 2^%d moves" % moves, log2(hashed(180)), -72.75, -72.65)
    chk("  classical calls at which they reach 1", first(lambda x: hashed(x) >= 1), 252, 252.5)
    seen("the terms at the cap, which are not under 1", log2(hashed(cap)), -512, 0)
    chk("  quantum calls times depth at which they reach 1, depth 2^32", 32 + first(lambda x: deep(2**x, 2.0**32) >= 1), 251.5, 252)
    chk("  the same in full depth", 2 * first(lambda x: deep(2**x, 2**x) >= 1), 251.5, 252.02)
    chk("  the same in one layer", first(lambda x: deep(2**x, 1.0) >= 1), 248, 252)
guessed = "(4 * h + 5 * n) / 2 ^ 256 + 11 * Mix.price (3 * q) (3 * d) (2 * h + n) (1 / 2 ^ 512)"
holds("AnyDepth.guessed is the term used below", guessed in text("MoulinMajority/AnyDepth/Terms.lean"))
holds("AnyDepth.searched starts with 4 sqrt(d q / 2^256), which is 1 at d q = 2^252", ":= 4 * √(d * q / 2 ^ 256) +" in text("MoulinMajority/AnyDepth/Terms.lean"))
chk("AnyDepth: classical calls at which 4 h / 2^256 + 66 (2 h)^2 / 2^512 reaches 1", first(lambda x: 4 * 2 ** (x - 256) + 11 * mix(0, 0, 2 * 2**x, 2.0**-512) >= 1), 251.5, 252.5)
ends = "near 2^158 classical calls in core-SVP and 2^163 in gates, and near 2^148 quantum calls in gates or once calls times depth near 2^200"
hashes = "from about 2^252 classical calls on"
strong = "passes 1 at 2^256.5 calls, and by estimate the terms of 2^23 keys do so near 2^153 calls in core-SVP and 2^160 in gates"  # moulin_strong.out
for name, claim, words in (
        ("ties/Refine/MoulinHelped", "Refine.MoulinHelped.refines", (hashes, ends)),
        ("ties/Refine/MoulinHelped/Attempts", "Refine.MoulinHelped.Attempts.unforgeable", (hashes, ends)),
        ("ties/Refine/MoulinMajority", "Refine.MoulinMajority.refines", (hashes, ends)),
        ("ties/Refine/MoulinMajority/Attempts", "Refine.MoulinMajority.Attempts.unforgeable", (hashes, ends)),
        ("MoulinMajority/AnyDepth", "MoulinMajority.AnyDepth.Main.combined", (hashes, ends)),
        ("MoulinMajority/WithoutKeyFile/AnyDepth", "MoulinMajority.WithoutKeyFile.AnyDepth.Main.combined", (hashes, ends)),
        ("MoulinHelped/AnyDepth", "MoulinHelped.AnyDepth.Main.combined", (hashes, ends)),
        ("MoulinMajority", "MoulinMajority.nested_bound_in_numbers", (ends,)),
        ("MoulinHelped", "MoulinHelped.nested_bound_in_numbers", (ends,)),
        ("MoulinMajority/Strong", "MoulinMajority.Strong.unforgeable", (strong,)),
        ("MoulinMajority/Strong/Marks", "MoulinMajority.Strong.Marks.unforgeable", (strong,)),
        ("MoulinHelped/Strong", "MoulinHelped.Strong.unforgeable", (strong,)),
        ("Block/Active", "MoulinBlock.Active.Main.figure", ("2^181.0 calls in core-SVP and 2^185.8 in gates", "from about 2^140 to 2^150 calls")),
        ("Block/Sizes", "Block.Sizes.Main.priced", ("2^181.0 calls in core-SVP and 2^185.8 in gates",))):
    row = next(x for x in text(name + "/TOPS.txt").splitlines() if x.startswith(claim + " "))
    holds("the sentence on %s names the ends" % claim, all(x in row for x in words))

print("3. block-sessions.md, section 6: the figure on real messages (Active.Free.in_numbers) with every term priced")
s = text("ties/Refine/MoulinBlock/Active/Free/Statement.lean")
slots, prfs, r1, r2, m1, m2, z1, z2 = map(float, re.search(
    r"c \* Y \^ e \+ 2 \^ (\d+) \* \(ε \+ (\d+) \* ε'\) \+ ([\d.]+) \* 2 \^ (\d+) \* r \+ ([\d.]+) \* 2 \^ (\d+) \* μ \+ collisions party F₀ B \+ ([\d.]+) / 2 \^ (\d+)", s).groups())
sets = [tuple(map(float, x)) for x in re.findall(r"@InNumbers ⟨\.\w+⟩ ([\d.]+) ([\d.]+)", s)]
cap = int(re.search(r"def AtCaps.*?k ≤ 2 \^ (\d+)", text("Block/Active/Statement/Game.lean"), re.S)[1])
rest = z1 / 2**z2
figured = re.search(r"c \* Y \^ e \+.*? \* μ \+ collisions", s)[0]
holds("the model and the other tie have this figure", all(figured in text(x) and re.search(r"\+ 0\.7 / 2 \^ 66(?!\d)", text(x)) for x in ("Block/Active/Statement/Game.lean", "ties/Refine/MoulinBlock/Active/Statement.lean")))
chk("cap on calls", cap, 190, 190)
chk("the rest", log2(rest), -66.55, -66.45)


def figure(calls, model, c, p):
    """The power on the core, the terms for the KEM, the PRF and the engine, and the whole figure, at 2^calls calls."""
    adv = lambda bits: min(1.0, 2.0 ** (work(calls, model) - bits))
    escrow = min(price(model, "moulin-escrow-mlwe-6"), price(model, "moulin-escrow-mlwe-38"))
    terms = (c * adv(stock[model]) ** p, 2**slots * adv(price(model, "mlkem-1024")), prfs * 2 ** (slots + calls - 256),
             r1 * 2**r2 * adv(price(model, "moulin-engine-rlwe")) + m1 * 2**m2 * adv(escrow))
    return terms + (sum(terms) + 2.0 ** (2 * calls - 512) + rest,)


for model, lead, low, ends, kem_from, kem_cap in (("core", 114, -52.8, 181, 148, -24.5), ("gates", 119, -57.6, 186, 140, -16.3)):
    for c, p in sets:
        at = lambda x: figure(x, model, c, p)
        chk("%s, %g Y^%g: calls at which the power passes the rest" % (model, c, p), first(lambda x: at(x)[0] >= rest), lead - 0.5, lead + 0.5)
        chk("  the whole figure at 2^128 calls", log2(at(128)[4]), low - 0.1, low + 0.1)
        chk("  calls at which it reaches 1", first(lambda x: at(x)[4] >= 1), ends - 0.5, ends)
        seen("the figure at the cap, which is not under 1", log2(at(cap)[4]), -512, 0)
        holds("  the power leads each other term from there to the level", all(at(x)[0] >= max(at(x)[1:4]) for x in range(lead + 1, ends)))
    chk("%s, calls at which the KEM's term passes the rest" % model, first(lambda x: at(x)[1] >= rest), kem_from - 0.5, kem_from + 0.5)
    chk("%s, the KEM's term at the cap" % model, log2(at(cap)[1]), kem_cap - 0.06, kem_cap + 0.06)
    chk("%s, the engine's terms at the cap" % model, log2(at(cap)[3]), -45, -41)
chk("calls at which the PRF's term passes the rest, by a search on each key of 256 bits", first(lambda x: at(x)[2] >= rest), 149.5, 150.5)
chk("the PRF's term at the cap", log2(at(cap)[2]), -26.45, -26.35)
print("all pass" if ok else "FAILED")
sys.exit(0 if ok else 1)
