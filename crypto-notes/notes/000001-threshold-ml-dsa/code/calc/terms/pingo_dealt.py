"""Added figures of six pages on Pingo on dealt masks, with helpers and beside second committees.

Run: python3 pingo_dealt.py   (a second)

The terms in queries are the functions of the two scripts named below, read from their source. Levels and prices are read from margins/tables.out.
Each line gives the figure as the page prints it, then the value behind it. The script ends with an error if a printed figure is not met.
"""
import ast
import math
import re
import sys
from math import ceil, comb, floor, log2
from pathlib import Path

from mpmath import mp, mpf

CALC = Path(__file__).resolve().parents[1]
mp.prec = 160
up, down = lambda x, k=10: ceil(k * x - 1e-9) / k, lambda x, k=10: floor(k * x + 1e-9) / k
add = lambda *x: log2(sum(2.0**y for y in x))
missed = []


def show(what, printed, value, rule=lambda x: round(x, 1)):
    print(f"   {what}: {printed} ({value:.2f})")
    if rule(value) != printed:
        missed.append(what)


def read(path, pattern):
    return [float(x.replace("\u2212", "-")) for x in re.search(pattern, (CALC / path).read_text(), re.M).groups()]


def borrow(path, names, env, old="", new=""):
    """The top-level definitions of these names in another script, with one change of its text."""
    text = (CALC / path).read_text()
    assert not old or text.count(old) == 1
    for node in ast.parse(text.replace(old, new) if old else text).body:
        made = [node.name] if isinstance(node, ast.FunctionDef) else [n.id for t in getattr(node, "targets", []) for n in ast.walk(t) if isinstance(n, ast.Name)]
        if set(made) & names:
            exec(compile(ast.Module([node], []), path, "exec"), env)
    return env


def root(f, lo, hi):
    """Where the rising function f passes 0."""
    for _ in range(60):
        lo, hi = ((lo + hi) / 2, hi) if f((lo + hi) / 2) < 0 else (lo, (lo + hi) / 2)
    return lo


TABLES, HASH = "margins/tables.out", 18  # a call costs 2^18 gates (security/margins.md, the five cost models)
stock, strong = read(TABLES, r"^\| gates \| ([\d.]+) \| ([\d.]+)")
mlwe, st, msis = stock, read(TABLES, r"^\| ML-DSA-65, SelfTargetMSIS (?:\| [\d.]+ ){5}\| ([\d.]+)")[0], 201.5  # MSIS as in variants/helped_notions.py
guess = lambda n, f: log2(sum(comb(n, j) for j in range(f + 1)))

print("1. pingo-dealt-quantum.md, log2, by terms() of pingo_dealt_quantum.py")
terms = borrow("variants/pingo_dealt_quantum.py", {"two", "T", "chain", "terms"}, dict(mp=mp, mpf=mpf))["terms"]
at = lambda q, d, what="all", **k: float(mp.log(terms(mpf(2)**q, mpf(2)**d, **k)[what], 2))
for d, whole, void in ((32, -36.8, 164.8), (64, -4.8, 132.8), (96, None, 100.8)):
    if whole:
        show(f"limit 3, column all times 2^24 at D = 2^{d}", whole, at(128, d) + guess(25, 12), up)
    show(f"limit 3, void from Q at D = 2^{d}", void, root(lambda q: at(q, d) + guess(25, 12), 60, 252.9 - d), down)
free = read("variants/pingo_dealt_quantum.out", r"online error, log2: \[\S+, (\S+)\]")[0]
show("limit 3, terms that read no call times 2^24", -66, free + guess(25, 12), round)
show("control, void with no guess at D = 2^64 (Table 3)", 156.8, root(lambda q: at(q, 64), 60, 188.9), down)
show("section 4, x_1^2 over R_0 u", 23, 2**(2 * at(128, 64, "x1", keys=2**30) + 64 - 30), round)
for d in (32, 64):
    show(f"section 4, least power of two of runs at which x_1^2 passes the random sums, D = 2^{d}", 31, root(lambda r: 2 * at(128, d, "x1", keys=2**r) - at(128, d, "rows"), 0, 72), ceil)
show("section 4, least power of two of runs at which the bound is void, D = 2^64", 60, root(lambda r: at(128, 64, keys=2**r), 0, 72), ceil)

print("2. pingo-fixed.md, section 6, ms, from the medians in code/glaze/shared/runs/parts.txt")
ms = {k: read("../glaze/shared/runs/parts.txt", rf"^{k} +[\d.]+ +([\d.]+)")[0] for k in ("fix", "draw", "nonce", "twist", "score", "matrix")}
show("an attempt: fix twice, draw, nonce, twist, score", 2.31, sum(ms.values()) - ms["matrix"] + ms["fix"], lambda x: round(x, 2))
show("rotation and matrix for a proof", 2.69, ms["twist"] + ms["matrix"], lambda x: round(x, 2))
for t, printed in ((3, 8), (17, 46)):
    show(f"the same for T' = {t} proofs", printed, t * (ms["twist"] + ms["matrix"]), round)

print("3. second-committees-pingo-glaze.md")
proof = lambda q: add(q - 191.9, 1 + 2 * q - 384)  # Lemma P of proofs/glaze.md at 192 bits
margin = lambda n: root(lambda q: n + proof(q), 100, 200) + HASH - stock
pick = log2(comb(25, 16))
row, wide = (read(TABLES, rf"^\| \[Glaze on ML-DSA-87{x}\]\S* \| 17 of 25, 16 \| 3; 4a \| \S+ \| (\S+)")[0] for x in ("", ", proofs at 228 bits"))
fall, fall_wide = read(TABLES, r"^- \*Glaze on ML-DSA-87\.\*.* corruption gives (\S+)")[0], read(TABLES, r"^- \*Glaze on ML-DSA-87, proofs at 228 bits.* corruption gives (\S+)")[0]
show("control, the margin of one deal at 192 bits, static", row, margin(0))
show("control, the same with the guess of 16 of 25", fall, margin(pick))
show("limits, log2 of the deals to margin 0 at 192 bits, static", 6, -proof(stock - HASH), floor)
show("limits, the same at 228 bits, where the term that binds is linear", 38, wide, floor)
show("limits, the same with the guess", 17, fall_wide, floor)
show("limits, engine and link (2^-65.7, glaze.md) times the guess", -44.7, pick - 65.7)
slots, kem = log2(25 * 949), read(TABLES, r"^\| ML-KEM-1024 (?:\| \S+ ){2}\| (\S+)")[0]
show("seals, log2 of the named deals in the reserve of ML-KEM-1024, beside Q_h 2^-254", 44, -slots - add(-kem, stock - HASH - 254), floor)
show("seals, n_ct 2^-174 at this count, under", -115, slots + 44 - 174, ceil)
show("Table 4, rise of the search from DQ 2^-225 to 4DQ 2^-225.35", 1.7, 2 - 0.35 + 1e-9)
show("Table 4, its figure -2.2 then", -0.5, 10 + 64 + 130 - 225.35 + guess(25, 8), up)
env = borrow("security/second-committees-pingo-quantum.py", {"two", "bound"}, dict(vars(math)), "inner = chain(14", "inner = free + chain(14")


def cell(free, part, d, seeds, runs, priced=False):
    env["free"] = free
    return env["bound"](part, 2.0**d, seeds, 2**runs, 2.0**64, priced)


COUNTS = ((25, 0), (2**10, 10), (2**20, 20))
moved = max(cell(2**-90.5, *x) - cell(0, *x) for x in ((p, d, *c, k) for p in ("reset", "guess-reset") for d in (32, 64) for c in COUNTS for k in (0, 1)))
show("Table 4, most that 2^-90.5 for a key moves a figure of (a) to (c), under one bit", 0, moved, floor)
for (seeds, runs), printed in zip(COUNTS, (-83, -73, -63)):
    show(f"Table 4, (d) at D = 2^32 and 2^{runs} runs with 2^-84 for a key", printed, cell(2**-84, "late", 32, seeds, runs), ceil)

print("4. pingo-helpers-as-specified.md, section 1, log2 at 25 holders and R = R_0 = 2^64, by Lemma K of pingo-keys.md with n_e = N (N - 1) R_0")
keyed = lambda r: (r - 250.6, r - 90.5, r + log2(600), r + log2(600) - 174, r + log2(600) - 256, 3 * log2(25) + 2 * r - 256)
names = "terms in Q_h of the keys", "terms that read no call", "n_e", "failures of ML-KEM", "ML-KEM as a search, for a call", "equal ciphertexts"
for what, printed, value in zip(names, (-186.6, -26.5, 73.3, -100.7, -182.7, -114.0), keyed(64)):
    show(what, printed, value, up)
show("least fall of these figures at 2^10 runs", 54, min(a - b for a, b in zip(keyed(64), keyed(10))), round)

print("5. pingo-helpers-committees.md, log2, from helped_committees.out (part 3) and helped_notions.out (part 1)")
free = [float(x) for x in re.findall(r"\| (-9\d\.\d), -", (CALC / "variants/helped_notions.out").read_text())]
once_free = read("variants/helped_committees.out", r"read no call, at 2\^64 runs and rounds: \['(\S+)', '(\S+)', '(\S+)'\]")
for (seeds, runs), rest in zip(COUNTS, once_free):
    once, own, dealt = read("variants/helped_committees.out", rf"^   {seeds}; 2\^{runs} \| \S+ \| \S+; (\S+) \| (\S+); (\S+) \|")
    for kind, low, key in (("seeds", min(free), own), ("dealt masks", max(free), dealt)):
        assert rest < low + runs - 20
        show(f"section 6, calls at which all terms in calls reach those of In that read no call, {kind}, 2^{runs} runs", 132, low + runs - add(once, key, runs - 225.35), round)
show("section 6, Q_h 2^-222.8 over the search among challenges, bits", 2.5, 225.35 - 222.8, down)
show("limit 2, decapsulations under one key at 2^64 rounds, 24 for each", 68.6, 64 + log2(24))

print("6. pingo-helpers-notions.md, section 3, with the guess on contents; losses from helped_terms.out")
releases, own_work = log2(2.72 * (2.0**64 + 1)), 115  # reading A as in variants/helped_notions.py; gates of the loops on the pick (security/margins.md)
for what, n, f, line, level, plateau, calls in (("3 of 5", 5, 2, "ramp 3 of 5, 3 active", 141.5, -26, 179), ("twelve teams", 25, 8, "teams 9 of 25, 12 active", 124.6, None, None),
                                               ("13 of 25", 25, 12, "ramp 13 of 25, 25 active, 11 bits", 121.7, -6, 159)):
    loss, g = read("variants/helped_terms.out", rf"^   {line} \|.*\| [od]: (?:\S+, \S+, )?(\d\.\d+)")[0], guess(n, f)
    gates = lambda x: -add(loss - mlwe - 0.8, loss + x - st, -msis) - g  # the instance on Gaussian pieces lies 0.8 over MLWE-65
    show(f"reading A in gates at {what}", level, gates(releases), lambda x: level if abs(x - level) < 0.06 else x)
    if plateau:
        value = own_work + releases + loss + g - st
        show(f"plateau at {what}, log2", plateau, value, ceil)
        show(f"least power of two of runs at which it voids the bound at {what}", 1 - plateau, -value, ceil)
        show(f"readings O and R reach 1 at {what}, log2 of the calls", calls, gates(0) - HASH, round)
        assert gates(0) + g - HASH > 180 and abs(gates(0) + g - strong) < 0.15

if missed:
    sys.exit("not met: " + "; ".join(missed))
print("all printed figures are met")
