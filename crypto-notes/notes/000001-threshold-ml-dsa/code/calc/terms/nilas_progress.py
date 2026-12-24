"""Figures of proofs/nilas-progress.md, proofs/nilas-root.md, proofs/nunatak.md and specs/nunatak.md that put counts into the terms of a bound.

Run: python3 nilas_progress.py
Prices, levels and counts are read from the outputs named below, or stated with their page. Advantages follow the linear rule of
security/margins.md, so all figures that use a price are estimates. Each line gives the value, log2 unless it says otherwise, and the figure
that the page prints. "under" must hold within one bit, and "rounded up" follows the rule for plateaus in security/margins.md.
Control: with each value raised by one, no figure is met.
"""
import json
import re
from math import e, log2, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
read = lambda name: (CALC / name).read_text(encoding="utf-8")
find = lambda name, pattern: [float(x) for x in re.search(pattern, read(name)).groups()]
add = lambda *xs: max(xs) + log2(sum(2.0 ** (x - max(xs)) for x in xs))
lines = []


def met(x, kind, shown):
    if kind == "under":
        return shown - 1 <= x < shown
    if kind == "up":
        return -int(0.05 - x) == shown
    if kind == "cap":  # a bound in the last printed digit
        return shown - 0.001 <= x < shown
    return round(x, kind) == shown


def show(label, x, kind, shown):
    lines.append((x, kind, shown))
    value = f"{x:,}" if isinstance(x, int) else f"{x:.4f}" if kind == "cap" else f"{x:.2f}"
    word = {"under": "under ", "cap": "under ", "up": "rounded up, "}.get(kind, "")
    print("ok  " if met(x, kind, shown) else "FAIL", f"{label}: {value} | {word}{shown:,}")


# Prices in bits, as (Core, Gates). One hash call is 1 in Core and 2^18 gates, and one AES call 2^15 gates (security/margins.md, Table 1).
CALL, AES = (0, 18), 15
g, c = find("margins/glaze_lasting_terms.out", r"MLWE instance \(([\d.]+); ([\d.]+)")
MLWE = (c, g)
g, c = find("margins/glaze_lasting_terms.out", r"one stock key \(([\d.]+); ([\d.]+)")
STOCK = (c, g)
row = lambda name: [x.strip() for x in re.search(rf"^\| {name} \|.*", read("margins/tables.out"), re.M).group().split("|")]
MSIS = float(row("ML-DSA-65, MSIS")[4]), float(row("ML-DSA-65, MSIS")[7])
MLWE_Q = float(row("ML-DSA-65, MLWE")[8])
cells = re.search(r"^\| Nunatak's masks \|.*", read("margins/quoted.out"), re.M).group().split("|")
MASK, MASK_Q = (float(cells[4].split()[0]), float(cells[7].split()[0])), float(cells[8].split()[0])
print("Prices, Core and Gates: MLWE-65 %s, a stock key %s (margins/glaze_lasting_terms.out); MSIS-65 %s (margins/tables.out);" % (MLWE, STOCK, MSIS))
print("Nunatak's masks %s (margins/quoted.out). With a quantum sieve: MLWE-65 %s, the masks %s" % (MASK, MLWE_Q, MASK_Q))

# T, three lists of weights, b, b_z, B and the cap L
CAP = {int(t): int(l) for t, l in re.findall(r"^(\d+)(?: \[[\d, ]+\]){3} \d+ \d+ \d+ (\d+) \d+ \d+ \d+ \d+ \d+ \d+ \d+ \d+$", read("short-keys/rows.out"), re.M)}
assert len(CAP) == 7
keys, = find("short-keys/nilas_accuse.out", r"with deadlines (\d+)")
block, blocks = find("short-keys/nilas_accuse.out", r"keys in a block (\d+), blocks for 2\^-20 without deadlines (\d+)")
keys, block, blocks = int(keys), int(block), int(blocks)
print("Caps L by T: %s (short-keys/rows.out). At 17 of 25: %d keys, %d blocks of %d (short-keys/nilas_accuse.out)" % (CAP, keys, blocks, block))

print("\n1. proofs/nilas-progress.md, after Lemma 2: U = 2^40 (nilas.md, section 3), the largest L, 2^-64.5 for a response")
U, TEST, W = 40, -64.5, 128
one, all_rows = U + log2(max(CAP.values())), U + log2(sum(CAP.values()))
show("U L 2^-64.5", one + TEST, 0, -12)
show("U L Adv(MLWE), solver of 2^128 calls, Core", one + W - MLWE[0], 1, -0.9)
show("the same in Gates", one + W + CALL[1] - MLWE[1], 1, -5.6)
show("the same for a solver of 2^32 gates", one + 32 - MLWE[1], "under", -119)
show("sum of the seven caps (a count)", sum(CAP.values()), 0, 18258)
show("summed over the rows, the term in 2^-64.5", all_rows + TEST, 1, -10.3)
show("summed over the rows, the term in MLWE", all_rows + 32 - MLWE[1], "under", -117)

print("\n2. The same page, after Theorem 1: reruns at T = 17, n/(e N_r) + n N_r kappa")
n = 16
kappa = lambda m, w: add(log2(1.5 * 5) + w + CALL[m] - MSIS[m], log2(5 + 3) + w + CALL[m] - MLWE[m])
for m, name, fixed, best, at, most in ((0, "Core", -11.1, -18.3, 22, 110), (1, "Gates", -18.3, -21.9, 25, 117)):
    k = kappa(m, W)
    show(f"{name}, W = 2^128 calls, N_r = 2^30", add(log2(n / e) - 30, log2(n) + 30 + k), 1, fixed)
    show(f"{name}, the best N_r gives", log2(2 * n) + (k - log2(e)) / 2, 1, best)
    show(f"{name}, the best N_r", -(k + log2(e)) / 2, 0, at)
    limit = W + 2 * (-20 - log2(keys * 2 * n)) + log2(e) - k
    show(f"{name}, W at which 144 times the best value reaches 2^-20, whole bits below it ({limit:.2f})", int(limit), 0, most)
before = [add(log2(1.5) + W + CALL[m] - MSIS[m], 1 + W + CALL[m] - MLWE[m]) for m in (0, 1)]
show(f"2^128 calls before the first state, the larger of Core and Gates ({before[1]:.2f})", max(before), "under", -47)

print("\n3. The same page, sections 4 and 6: counts at 17 of 25")
starts = blocks * block + 1
show("sessions of 144 keys at the cap (a count)", keys * CAP[17], 0, 339408)
show("starts without deadlines (a count)", starts, 0, 196021)
show(f"offers, {17 * starts:,}, in whole tenths of a million", 17 * starts // 10**5 / 10, 1, 3.3)
show("beats, one start and two later rounds for a key (a count)", 3 * starts, 0, 588063)
pairs = log2(17 * keys * CAP[17]), log2(17 * starts)
show("the term in 2^-64.5 with deadlines", pairs[0] + TEST, "under", -42)
show("the term in 2^-64.5 without", pairs[1] + TEST, "under", -42)
show("the term in MLWE, Core, 2^128 calls, the larger count", max(pairs) + W - MLWE[0], "under", -30)
show("1/(1 - p_T) at p_T = 0.007 (a factor)", 1 / (1 - 0.007), "cap", 1.008)

print("\n4. proofs/nilas-root.md, section 6: plateau of Nilas's MLWE term in Gates, steps and loss of margins/_counted.json, 72 gates a step")
counted = {x["name"]: x for x in json.loads(read("margins/_counted.json"))}
gates = lambda name: counted[name]["steps"] + log2(72)
own, loss = gates("Nilas, on MLWE-65"), counted["Nilas, on MLWE-65"]["loss"]
show("Nilas's own work in gates", own, 0, 113)
show("Nilas alone", loss + own - MLWE[1], "up", -56)
for name, shown in (("Rime", -45), ("Majority Moulin, plain, packed or helped", -37), ("Majority Moulin, with identification", -28),
                    ("Majority and helped Moulin, adaptive, on ideal channels, behind finite codes", -28)):
    show(f"under {name}", loss + add(own, gates(name)) - MLWE[1], "up", shown)

print("\n5. specs/nunatak.md, the seed of a split: Theorem G (c) of proofs/nunatak-import.md with 9 * 2^64 keys, Q = 2^128, n = 2^80")
rest, = find("security/nunatak-import.out", r"2\^128, 2\^40 \|.*\| (-[\d.]+)\n")  # the other terms of (c) at the depth 2^40, above those at smaller depths
hybrid = lambda d: log2(9) + 64 + 2 * add(1 + (W + d) / 2, 40) - 256 + 2 * add(0, d / 2)
whole = lambda d: 2 * add(hybrid(d) / 2, rest / 2)
depth = min(d for d in range(1, 41) if hybrid(d) >= 0)
assert whole(depth - 1) < 0
show(f"least depth at which it passes 1 ({hybrid(depth):.2f}; one bit less, with the other terms, {whole(depth - 1):.2f})", depth, 0, 30)

print("\n6. proofs/nunatak.md, rung and margin: 6.57 attempts a signature (nunatak-rate.md, Table 1), three terms an attempt")
q, per = 8380417, 6.57
tries = 64 + log2(per)
for name, room, shown in (("core-SVP", MASK[0] - MLWE[0], 71.9), ("gates", MASK[1] - MLWE[1], 68.3), ("quantum gates", MASK_Q - MLWE_Q, 61.0)):
    show(f"signatures at which the spare bits end, {name}", room - log2(3 * per), 1, shown)
a0 = ((2 * (2**19 - 196) - 1) / 2**20) ** 1280 * (16 * (2 * ((q - 1) // 32 - 196) - 1) / q) ** 1536  # band-opening.md, Lemma 1
coin = (2**23 / q) ** 1280 * a0 / (1 - (1 - a0) ** 814)
show("chance of a call at L = 814 (a chance)", coin, "cap", 0.683)
show("calls of stock in the mean", tries + log2(coin), 1, 66.2)
show("calls of stock at most", tries, 1, 66.7)
show("Q^2/2^257", 2 * tries - 257, 1, -123.6)

print("\n7. The same page, after Lemma 6: weights from a seed of 32 bytes")
lane, = find("security/nunatak-quantum.out", r"\((\d+) relations in a lane")
seeds = (int(lane) - 1) // 256
show(f"most seeds that put fewer conditions than the {int(lane):,} relations of security/nunatak-quantum.out (a count)", seeds, 0, 679)
show("chance that the seed is among them", log2(seeds) - 256, 1, -246.6)

print("\n8. The same page, section 4: the joint bounds, from security/nunatak-lean-level.out")
level = "security/nunatak-lean-level.out"
for name, shown in (("core", 1.6), ("gates", 1.7)):
    gap, = find(level, rf"{name}\s+masks\s+on demand\s+level [\d.]+ margin -([\d.]+)")
    show(f"bits behind a stock key with links in ML-DSA-65, {name} ({gap} and two terms at the stock level)", add(gap, 1), 1, shown)
# 2 N_q + 7 N_b keys (margins/_data/explored.json, Nunatak, mk = 1), each a search on 256 bits
for label, count in (("batches of 16, three asks each", tries - 4 + log2(13)), ("2^64 batches, one ask each", 64 + log2(9))):
    for m, name, shown in ((0, "core-SVP", 0.0), (1, "gates", 0.2)):
        show(f"with the hybrid over new keys, {label}, {name}", STOCK[m] + add(-STOCK[m], tries + log2(3) - MASK[m], count - 256 - CALL[m]), 1, shown)
reads, = find(level, r"reads 2\^([\d.]+) bytes")
flat = log2(3) + tries + reads - float(row("ML-DSA-65, MLWE")[4])  # the price in tenths, as the sentence and that script take it
show("plateau in core-SVP on MLWE-65", flat, 1, -4.7)
show("work at which that bound reaches 1", reads + log2(2**-flat - 1), 1, 112.6)
passes = tries + log2(208 * 814**2 * (2**28 + 10 * 2**13) * 72)  # lean/Cost/Statement/Gyre.lean, at 2^13 steps a permutation
byte = reads + 19.2 - log2(136)  # 2^19.2 gates a permutation (caption of Table 12), 136 bytes each, paid by every solver
show("gates of the passes", passes, 0, 128)
masks = lambda price: tries + add(passes, log2(3) + byte) - price
stock = add(passes, byte) - STOCK[1]
show("plateau in gates on MLWE-65", add(stock, masks(MLWE[1])), 1, -9.1)
show(f"plateau in gates at the mask widths (stock {stock:.2f}, masks {masks(MASK[1]):.2f})", add(stock, masks(MASK[1])), 1, -75.8)

print("\n9. The same page, section 5: three messages (9.41 attempts, nunatak-rate.md) and AES (22 and 21 bodies, nunatak_costs.out)")
show("loss of the hybrid on masks, one term an attempt", 64 + log2(9.41), 1, 67.2)
show("in five steps one at a time", tries + log2(3), 1, 68.3)
sub = 1 + 22 + 21
show("subkeys of a batch (a count)", sub, 0, 44)
show("subkeys of 2^64 batches", 64 + log2(sub), 1, 69.5)
show("their search at 2^128 calls", W + 64 + log2(sub) - 256, 1, -58.5)
aes = 256 + AES - 64 - log2(sub)
show(f"its level in gates (the masks stand at {MASK[1] - tries - log2(3):.1f})", aes, 1, 201.5)
show("bits under a stock key, from the levels in tenths", round(STOCK[1], 1) - round(aes, 1), 1, 2.3)

good, moved = sum(met(*x) for x in lines), sum(met(x + 1, k, s) for x, k, s in lines)
print(f"\ncheck: {good} of the {len(lines)} figures are met; control, with each value raised by one: {moved}")
assert good == len(lines) and moved == 0
