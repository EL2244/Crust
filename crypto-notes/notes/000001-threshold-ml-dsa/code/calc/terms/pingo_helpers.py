#!/usr/bin/env python3
"""Figures on Pingo's quantum and strong bounds, its coverings, and precomputation, that no other output prints.

Run: python3 pingo_helpers.py

Logarithms are to base 2. Inputs are read from the stored outputs named below, or stated with the page that gives them.
No level or price is estimated here. Each line prints a value, the figure on the page, and whether the two agree.
"""
import re
from math import ceil, comb, floor, log2, pi
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
text = lambda name: (CALC / name).read_text().replace("\u2212", "-")
nums = lambda s: [float(x) for x in re.findall(r"[-+]?\d+(?:\.\d+)?", s)]
find = lambda name, pattern: re.search(pattern, text(name), re.M).groups()
up = lambda x, k=1: ceil(k * x - 1e-9) / k
down = lambda x, k=1: floor(k * x + 1e-9) / k
power = lambda x: ceil(x - 0.05)  # plateaus, by the rounding rule of security/margins.md
missed = []


def show(label, value, page, ok=None):
    ok = value == page if ok is None else ok
    print(f"   {label}: {value}; page {page}: {'ok' if ok else 'MISSED'}")
    missed.extend([] if ok else [label])


def control(label, verdict):
    print(f"   control, {label}: {verdict}")
    missed.extend([label] if verdict else [])


TABLES = "margins/tables.out"
EPS = log2(comb(256, 49)) + 49  # challenges of ML-DSA-65 (FIPS 204, tau = 49); ML-DSA-87 has tau = 60
price = lambda d, q=128: 2 + d + q - EPS  # (P6) of proofs/counted-premises.md: 4 D Q over the count of challenges
guess = log2(sum(comb(25, j) for j in range(9)))

print("1. proofs/pingo-quantum.md, caption of Table 2")
show("log2 of the challenges of ML-DSA-65", round(EPS, 1), 225.3)
show("bits over the estimate D Q 2^-225", round(price(0, 0) + 225, 1), 1.7)
show("log2 Q from which the search passes 1 at D = 2^32, 2^64, 2^96, rounded down", [down(-price(d, 0), 10) for d in (32, 64, 96)], [191.3, 159.3, 127.3])
euf = 4 + 4 * 2 ** (256 - log2(comb(256, 60)) - 60)
show("searches on an identity key, in units of u = D Q 2^-256", round(euf, 1), 6.0)
TERMS = "variants/pingo_quantum_terms.out"
lead = float(find(TERMS, r"in units of DQ 2\^-256, static: (\d+)")[0])
static = lambda n: lead + 4 * n * (n - 1)
show("priced static sum at 25 holders and D = 2^64, against that output", round(log2(static(25)) - 64, 2), nums(find(TERMS, r"2\^64 \|.*\n +to a hundredth: (.*)")[0])[2])
rise = {n: log2(1 + euf * n / static(n)) for n in range(5, 26)}
print("   rise of the static sum at 5, 7, 9, 10, 13, 19, 25 holders:", [round(rise[n], 3) for n in (5, 7, 9, 10, 13, 19, 25)])
show("its largest value from 5 to 25 holders, rounded up", up(max(rise.values()), 100), 0.14)
sums = [(25, nums(x)[3] + 128 - d) for d in (32, 64, 96) for x in find(TERMS, rf"2\^{d} \|.*\n +to a hundredth: (.*)")]
sums += [(int(n), float(a) - 0.1 + 64) for n, a in re.findall(r"of (\d+)': \[-[\d.]+, (-[\d.]+)\]", text(TERMS))]  # printed rounded up
most = max(log2(1 + euf * n / 2**s) for n, s in sums)
show("largest rise of an adaptive sum, rounded up", up(most, 1000), "under 0.01", most < 0.01 and len(sums) == 8)

print("2. proofs/pingo-quantum-database.md, the remainder 9^-L at D = 2^32, 2^64, 2^96 and L = 23, 13, 3")
rest = {d: -l * log2(9) for d, l in ((32, 23), (64, 13), (96, 3))}
over = [round(r - log2(lead) - d + 128, 1) for d, r in rest.items()]
show("bits over the leading terms, least and most", [min(over), max(over)], [14.5, 15.1])
show("bits under the search at the price of the margins", [round(price(d) - r, 1) for d, r in rest.items()], "about ten", all(round(price(d) - r) == 10 for d, r in rest.items()))
show("bits under the estimate D Q 2^-225, least and most", [round(d - 97 - r, 1) for d, r in rest.items()][::2], [7.9, 8.5])
show("the search passes 1", [price(d) > 0 for d in rest], [False, False, True])

print("3. proofs/pingo-helpers-quantum.md, limit 1, from parts 4 and 5 of variants/helped_quantum.out")
reserve = [float(x) for x in find(TABLES, r"^\| Helped Gyre, masks at their own width \| 0\.0 \|[^|]*\| (\S+) \| 0\.0 \|[^|]*\| (\S+) \|")]
show("reserve of a stock key at the depths 2^40 and 2^64", reserve, [10.8, 32.9])
parts = re.split(r"^[45]\. ", text("variants/helped_quantum.out"), flags=re.M)[1:]
rows = [{m[0]: [nums(c) for c in m[5].split("|")] for m in re.findall(r"^   ((\w+) (\d+) of (\d+), (\d+) active) \| (.*)", p, re.M)} for p in parts]
size = {name: nums(name) for name in rows[0]}  # f + 1, holders, active
tight = [s for s in size if size[s][0] == size[s][2]]
teams = [s for s in size if s.startswith("teams")]
show("sets; with T' = f + 1; on teams", [len(size), len(tight), len(teams)], [20, 12, 3])
for k, (depth, least) in enumerate(((40, 5), (64, 6))):
    under = {s for s in tight if rows[1][s][0][k] < -reserve[k]}
    show(f"least count of active signers at T' = f + 1 with the cheaper form under the line, depth 2^{depth}", int(min(size[s][2] for s in under)), least, under == {s for s in tight if size[s][2] >= least})
under = {s for s in size if rows[1][s][1][0] < -reserve[0]}
show("sets under the line at depth 2^40 with no database", len(under), 15, under == set(tight + teams))
wide = [rows[1][s][3][0] - log2(comb(int(size[s][1]), int(size[s][0]) - 1)) for s in size if size[s][1] >= 17]
show("best margin of part (a) from 17 holders on, after the smaller guess of Corollary 2", round(max(wide), 1), "under -10.8", max(wide) < -reserve[0] and len(wide) == 4)
tri = [rows[0][s][2] for s in tight if size[s][2] >= 6]
show("factor times the search on these triangles, least of the second weight and no database", round(min(min(x[1:3]) for x in tri) + price(64), 1), "over 0", min(min(x[1:3]) for x in tri) + price(64) > 0 and len(tri) == 3)
show("the same at errors of 2^-64, ends rounded outward", [down(min(x[3] for x in tri) + price(64), 10), up(max(x[3] for x in tri) + price(64), 10)], [-12.8, -9.3])
control("the product passes 1 at the first weight", max(x[0] for x in tri) + price(64) > 0)

print("4. proofs/pingo-strong.md, section 5 at 17 of 25, and limit 1")
STRONG = "variants/pingo_strong.out"
a30, a64, s = log2(2.72 * (2**30 + 1)), log2(2.72 * (2**64 + 1)), float(find(STRONG, r"^   ramp 17 25 17 \| (\d+) \| 0\.")[0])
show("log2 D Q from which the factor times D Q 2^-225 passes 1: A at 2^30, A at 2^64, S", [round(225 - x, 1) for x in (a30, a64, s)], [193.6, 159.6, 210.0])
show("this term at Q = 2^128, D = 2^64: S, A at 2^30", [round(-33 + x, 1) for x in (s, a30)], [-18.0, -1.6])
show("A at 2^64 with D = 2^32; A at 2^30 at the price of the margins", [round(-65 + a64, 1), round(price(64) + a30, 1)], "over 0", -65 + a64 > 0 and price(64) + a30 > 0)
show("guess of Theorem 1", round(guess, 1), 20.8)
note = lambda row: [float(x) for x in find(TABLES, rf"^- \*{row}\.\*.*?stands at (\S+) against.*? at (\S+) if it excuses only.*? at (\S+) if it counts releases \((\S+) at")]
show("bits under the strong form with no guess: S, A at 2^30, A at 2^64", [round(-note("Late-binding Pingo")[i]) for i in (1, 3, 2)], [12, 29, 63])
show("with the guess: O and R, S, A at 2^30, A at 2^64", [round(guess - note("Pingo, on a ramp")[i]) for i in (0, 1, 3, 2)], [21, 26, 42, 76])
st = float(find(TABLES, r"^\| SelfTargetMSIS-65, as MSIS \|(?:[^|]*\|){4} ([\d.]+) \|")[0])
gates, loss = (float(x) for x in find("margins/fixed_work.out", r"Pingo on a ramp \| \S+ (\S+) (\S+) \|"))
late = float(find("margins/fixed_work.out", r"Late-binding Pingo: .* \| (\S+)$")[0])
on_st = [gates + loss - st + a for a in (a30, a64)]
print(f"   plateaus before rounding, {gates} + {loss} - {st} + the factor:", [round(x, 1) for x in on_st], "; with the guess:", [round(x + guess, 1) for x in on_st])
show("plateaus: static", [power(x) for x in on_st], [-64, -30])
show("plateaus: no guess, on MLWE", [power(late + a) for a in (a30, a64)], [-57, -23])
show("plateaus: with the guess", [power(x + guess) for x in on_st], [-43, -9])
share = [float(find(STRONG, rf"^   ramp {r} \| \d+ \| (0\.\d+)")[0]) for r in ("5 7 3", "7 10 4", "9 13 7", "13 19 13", "17 25 17")]
show("marks of 65,535 that pass, on the rows of Table 2, three digits", [float(f"{x * 65535:.3g}") for x in (min(share), max(share))], [8650.0, 20800.0])

print("5. proofs/pingo-wider-check.md, the theorem: sets in the engine's list by counting, d = floor((T - 1)/2), cap 12,870")
least = lambda t, f: -(-comb(t, f) // comb((t - 1) // 2, f))
print("   12 teams, T = 18 to 25:", [least(t, 8) for t in range(18, 26)])
show("T at which the count passes the cap, and the counts", {t: least(t, 8) for t in range(18, 26) if least(t, 8) > 12870}, {18: 43758, 20: 13997})
control("the count passes the cap for 6 teams among 25 or 9 among 19", any(least(t, f) > 12870 for f, n in ((4, 25), (6, 19)) for t in range(2 * f + 2, n + 1)))

print("6. security/precomputation.md")
add = lambda *xs: max(xs) + log2(sum(2 ** (x - max(xs)) for x in xs))


def borne(samples, call):
    """The row 'name, salt and table from the list' in part C of security/recursion-advice.py, with call gates for an offline call."""
    online = lambda g: add(85, g - 17.2)
    total = lambda x, g, u: add(1 + x + u - 256, x + u - 256, 1 + x + online(g) - 512, u + 1 + add(0, online(g) + log2(1920) - samples) + x + call - 310.8)
    return min(add(max(-50, u - 67), g / 4 - 145) - 3 - total(0, g / 4, u) for u in (1, 11, 12, 17, 28) for g in range(160, 573))


stored = [float(find("security/recursion-advice.out", rf"W = 960, 2\^{k} samples per trapdoor .* (18\d\.\d+)$")[0]) for k in (65, 62, 61)]
show("log2 Q0 at 2^17.2 gates a call and 2^65, 2^62, 2^61 samples, against that output", [round(borne(k, 17.2), 2) for k in (65, 62, 61)], stored)
filed = {k: borne(k, 20.3) for k in range(62, 67)}  # the allowance of Table G1 in security/recursion-inner-game.md
print("   at 2^20.3 gates, from 2^62 to 2^66 samples:", [round(x, 2) for x in filed.values()])
show("least log2 of the samples that bear 2^184", min(k for k, x in filed.items() if x >= 184), 65)
r = 0x73EDA753299D7D483339D80809A1D80553BDA402FFFE5BFEFFFFFFFF00000001  # order of the groups of BLS12-381
show("mean calls to a collision in that group", round(log2(pi * r / 2) / 2, 1), "about 128", round(log2(pi * r / 2) / 2) == 128)
show("tables for discrete logarithms at 255 bits: steps once, bits, steps per key", [2 * 255 / 3, 255 / 3, 255 / 3], [170, 85, 85])
show("2^(2n/5) and 2^(n/3) at n = 256 and 448; bits for 2,064 claws", [round(x) for x in (512 / 5, 896 / 5, 256 / 3, 448 / 3, log2(2064))], [102, 179, 85, 149, 11])

print("all figures are met" if not missed else "a check failed")
raise SystemExit(bool(missed))
