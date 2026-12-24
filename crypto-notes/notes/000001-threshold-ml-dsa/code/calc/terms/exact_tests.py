"""Figures in proofs/exact-tests.md, security/randomness-faults.md, proofs/frazil.md, specs/frazil.md and ideas/methods/formal-methods.md.

Run: python3 exact_tests.py   (a second)

Part 1 runs the count of ../security/ladder-t0-time.py at another number of signatures. Part 3 reads the work of Frazil's parties from
../variants/frazil_work.out, where streams and whole elements take the slower rate, so its bytes are an estimate. The price of a standard key
is read from ../margins/tables.out, and a Keccak permutation takes 2^18 gates, as in security/margins.md.
"""
import ast
import re
import sys
from fractions import Fraction
from math import ceil, comb, erfc, exp, log, log1p, log2, sqrt
from pathlib import Path

CALC, q, bad = Path(__file__).resolve().parent.parent, 8380417, []
read = lambda name: next(CALC.glob(name if "/" in name else "*/" + name)).read_text()


def check(what, holds):
    print(("ok   " if holds else "FAIL ") + what)
    bad.extend([] if holds else [what])


print("1. proofs/exact-tests.md")
tree = ast.parse(read("ladder-t0-time.py"))
space = dict(ceil=ceil, log=log, log2=log2, sqrt=sqrt)
exec(read("_t0_params.py"), space)
keep = [n for n in tree.body if getattr(n, "name", "") in ("plan", "face_plan", "newton", "counts") or isinstance(n, ast.Assign)]
exec(compile(ast.Module(keep, []), "ladder-t0-time.py", "exec"), space)
stored = re.search(r"ML-DSA-65 \| \S+ \| \S+ 2\^([\d.]+)", read("ladder-t0-time.out"))[1]
exact = lambda *cells: log2(space["counts"](65, *cells, True)["exact"])
check(f"the count returns the 2^{stored} bit operations of ladder-t0-time.out for a fixed hash", f"{exact(1, 1):.1f}" == stored)
space["QUERIES"][65] = (1e7, 2.0**38, space["QUERIES"][65][2])
check(f"Corollary 3, the exact solver on 2^38 signatures: 2^{exact(1, 1):.1f} bit operations (about 2^100), 2^{exact(5, 6):.1f} gates", round(exact(1, 1)) == 100)
cone = lambda e: log2(12) + 255 * log2(256 * 2**e + 1) + (2**e - 255) * log1p(-1 / 25e6) / log(2)  # cone in lean/Common/LowBits/Statement.lean
low, high = 30.0, 38.0
while high - low > 1e-6:
    low, high = ((low + high) / 2, high) if cone((low + high) / 2) > 0 else (low, (low + high) / 2)
check(f"Corollary 3, the second term passes 1 below M = 2^{low:.2f} (about 2^37.5), and is 2^{cone(38):.0f} at 2^38", 37.5 < low < 37.6 and cone(38) < -256)
a = Fraction(1048183, 2**20) ** 1280 * Fraction(16 * 523383, q) ** 1536  # Lemma 10
top = Fraction(1954, 10**4)
check(f"Corollary 3, L <= 3: a = {float(a):.6f}, a + eps/2 < 0.1954 at eps = 2^-27, and 0.8046^3 = {float((1 - top) ** 3):.4f} > 1/2; control, 0.8046^4 = {float((1 - top) ** 4):.4f}",
      a + Fraction(1, 2**28) < top and (1 - top) ** 4 < Fraction(1, 2) < (1 - top) ** 3)
asks = lambda L: top / (1 - (1 - top) ** L)  # 1/G(1 - a), which falls as L grows
check(f"section 6, the chance to ask at a = 0.1954: {float(asks(35)):.6f} at L = 35, under 0.1955; control, {float(asks(34)):.6f} at L = 34", asks(35) < Fraction(1955, 10**4) < asks(34))
rate = 2 * (Fraction(1, 5) - Fraction(1955, 10**4)) ** 2
check(f"section 6, Hoeffding's exponent is Q_s / {float(1 / rate):,.0f}, over Q_s / 25,000", rate > Fraction(1, 25000))
twice = lambda n: 2 * log2(n) - 256  # Lemma 12 of proofs/ladder-lemmas.md
check(f"section 6, a repeated rnd: 2^{twice(2**64):.1f} at 2^64 requests, 2^{twice(5 * 2**64):.1f} at five times as many", f"{twice(5 * 2**64):.1f}" == "-123.4")

print("2. security/randomness-faults.md")
check(f"pair keys among 25: {comb(25, 2)}", comb(25, 2) == 300)
one = 1280 * erfc(10 / sqrt(2))
check(f"ten deviations: a response fails with 2^{log2(one):.1f}, and one of 2^64 with chance {1 - exp(-one * 2**64):.2f}",
      f"passes 10 deviations with chance 2^{log2(one):.1f}" in read("randomness-faults-pieces.out") and f"{1 - exp(-one * 2**64):.1f}" == "0.3")
macs = lambda n, degree: log2(2 * n) - degree * log2(q)
check(f"MACs: one check modulo q 2^{macs(1, 1):.1f}; 2^64 checks at degree 9 2^{macs(2**64, 9):.1f}; control, at degree 8 2^{macs(2**64, 8):.1f}",
      round(macs(1, 1)) == -22 and round(macs(2**64, 9)) == -142 and macs(2**64, 8) > -128)
keys = [comb(n - 1, (t - 1) // 2) for t, n in ((3, 5), (7, 10), (17, 25))]
check("spare degree, keys of a party at 3 of 5, 7 of 10 and 17 of 25: " + ", ".join(f"{k:,}" for k in keys), keys == [4, 84, 735471])

print("3. proofs/frazil.md, section 5, rungs and loss, at 17 of 25 and 2^65 attempts")
work, costs = read("frazil_work.out"), read("moulin_tables_costs.out")
aes = float(re.search(r"on AES at ([\d.]+) GB/s", work)[1])
row = re.search(r"17 of 25, 8 corrupt, slots 9: (\S+); (\S+) .*\| (\S+); (\S+) ", work).groups()
cells = re.findall(r"17 of 25, 8 corrupt \| \S+ \d+/(\d+),.*\n.*?([\d.]+) attempts", costs)
price = float(re.search(r"ML-DSA-65, MLWE \|.* \| ([\d.]+) \| [\d.]+ \|", read("margins/tables.out"))[1])
power, factor = 255 / 256, 0.71 - 128 / 256  # the theorem at order 256, and the part of the page's loss of 0.71 bit that is a factor
print(f"   the price of a standard key 2^{price} gates; rounds | GB for a signature, for an attempt | permutations, gates | plateau | attempts at 2^-128")
for name, fast, slow, (got, tries), shown in zip(("three", "two"), row[::2], row[1::2], cells, (60, 66)):
    whole = (float(slow) - float(fast)) / (1 / 0.45 - 1 / aes)
    each = whole / float(tries)
    calls = log2(17 * each * 1e9 / 136) + 65
    plateau, most = (calls + 18 - price) * power + factor, price - 128 / power - (calls + 18 - 65)  # the factor is gone at so few attempts
    check(f"{name} | {whole:.0f}, {each:.0f} | 2^{calls:.1f}, 2^{calls + 18:.1f} | 2^{plateau:.1f} | 2^{most:.2f}",
          abs(each / shown - 1) < 0.02 and round(calls) == 98 and round(plateau) == -87 and 24 <= most < 24.5)
saved = power * log2(17 * comb(24, 8) / (comb(25, 8) - 1))
check(f"one expansion of the {comb(25, 8) - 1:,} known seeds for 17 times {comb(24, 8):,}: {saved:.2f} bits (about 3.5)", f"{saved:.1f}" == "3.5")
sent = [25 * int(got) / 1000 for got, _ in cells]
check(f"section 6, the coordinator sends 25 times what a party receives: {sent[0]:.1f} and {sent[1]:.1f} MB", [f"{x:.1f}" for x in sent] == ["2.5", "3.1"])

print("4. specs/frazil.md, section 9, on the terms of Theorem 1 in proofs/frazil-as-specified.md")
calls = 2**128
spec = Fraction(3 * calls**2, 2**512) + Fraction(calls, 2**256) + Fraction(calls, 2**420)
check(f"a page of 1,088 bytes holds {1088 // 4} strings, at 2^{log2(1088 // 4) - 265:.1f} for a call, and the term is 2^{log2(spec):.1f} at 2^128 calls, under 2^-127",
      1088 // 4 < 2**9 and spec < Fraction(1, 2**127))

print("5. ideas/methods/formal-methods.md: Flurry's key of two makers among 128")
string, pairs = lambda n: 8 * n + 2, lambda *parts: sum(parts) + len(parts) - 1  # sizes of codes, as in ../methods/counted_factors.py
code = pairs(2, 2, 2, string(64), 128 * 2 + 2 + 1, 128 * (string(64) + 1) + 1, string(32), string(17))  # three tags and Opening in lean/Cost/Statement/Flurry.lean
real = 64 + 3 + 2 * 64 + 32 + 17  # lid, D, two digests, salt and the shortest terms (specs/flurry.md, label key)
blocks, own = (code - 1) // 1088 + 1, real // 136 + 1
check(f"the code has {code:,} bits, {blocks} permutations, against {own} for {real} bytes: 1 + 2 * {blocks} / {own} = {1 + 2 * blocks / own:.0f} times the call, with this call", 1 + 2 * blocks / own == 63)
sys.exit(1 if bad else 0)
