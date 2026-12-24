#!/usr/bin/env python3
# Figures in the text of the pages on majority Moulin that no other script prints: proofs/adaptive-moulin-majority.md,
# resets-moulin-majority.md, moulin-majority-channels.md, moulin-majority-erasure.md and security/randomness-moulin-majority.md.
# Run: python3 moulin_majority.py
# Levels and plateaus are read from stored outputs, and bytes from moulin/_majority_model.py. Chances and counts are printed as log2.
import importlib
import re
import sys
from math import cosh, exp, log, log2, sinh, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "moulin"))
model = importlib.import_module("_majority_model")
missed = []


def show(label, value, printed=None, digits=1, under=None):
    """Prints a figure. It must round to the printed figure, or lie under the printed bound."""
    values = value if isinstance(value, list) else [value]
    good = True
    if printed is not None:
        good = [round(v, digits) for v in values] == (printed if isinstance(printed, list) else [printed])
    if under is not None:
        good = good and max(values) < under
    text = ", ".join(f"{v:.{digits + 2}f}" for v in values)
    print(f"  {label}: {text}" + (f"; under {under}" if under is not None else "") + ("" if good else "  MISSED"))
    missed.extend([] if good else [label])


def stored(name, pattern):
    return float(re.search(pattern, (CALC / name).read_text(), re.M).group(1))


def c_depth(d):
    """The constant c_D of the weak tests at D = 2^d (proofs/adaptive-quantum-kem.md)."""
    return 1 + min(j * sinh(d * log(2) / (2 * j)) / sqrt(cosh(d * log(2) / (2 * j))) for j in range(1, 200))


def void(bound):
    """log2 of the queries at which a rising bound reaches 1."""
    low, high = 64.0, 250.0
    for _ in range(60):
        low, high = ((low + high) / 2, high) if bound((low + high) / 2) < 0 else (low, (low + high) / 2)
    return low


# moulin-majority.md, section 6: Y is 2^21 gates a call over the level of the signing key (row q40 of the yardstick).
level = stored("margins/tables.out", r"^\| q40 \| ([\d.]+) \|")
Y, Y_VOID = 128 + 21 - level, level - 21
print("Input, moulin-majority.md section 6")
show("Y for one key at 2^128 queries, for 2^23 keys, and its void point", [Y, Y + 23, Y_VOID], [-42.8, -19.8, 170.8])

print("adaptive-moulin-majority.md, head and Table 2: the ML-KEM term of Theorem 2")
ROWS = [(log2(600), 0), (16, 23), (28, 23), (log2(600), 41)]  # log2 of N_pair and r in the rows of Table 2


def theorem_2(pairs, r, d=32, q=128):
    kem, search = 2.0 ** (pairs + 2 + q - 256) * (2.0 ** (r + d) + 1), 2.0 ** (d + q - 256)
    return log2((c_depth(d) * sqrt(kem) + 6 * sqrt(search)) ** 2 + kem + 9 * search)


place = log2(c_depth(32) ** 2 + 1) + 2 + 32 + 128 - 256
at32 = [theorem_2(*row) for row in ROWS]
show("control, the last column as Table 2 prints it", at32, [-77.7, -48.0, -36.0, -36.8])
show("one place, (c_D^2 + 1) 4DQ/2^256", place, -87.0)
show("places at which it passes Y", Y - place, 44, 0)
show("rows above Y, by number", [float(i + 1) for i, v in enumerate(at32) if v > Y], [3, 4], 0)
show("bits by which these rows bring the void point forward", [Y_VOID - void(lambda q: theorem_2(*row, q=q)) for row in ROWS[2:]], [7, 6], 0)
show("largest row", max(at32), under=round(Y + 23, 1))
steps = [theorem_2(16, 23, d + 1) - theorem_2(16, 23, d) for d in range(32, 86)]
show("bits for a doubling of D from 2^32 to 2^86, least and most", [min(steps), max(steps)], [1.0, 1.1])
show("last column at D = 2^54", [theorem_2(*row, d=54) for row in ROWS], [-54.4, -24.6, -12.6, -13.4])
show("last column at D = 2^86", [theorem_2(*row, d=86) for row in ROWS])
show("rows void there, by number", [float(i + 1) for i, row in enumerate(ROWS) if theorem_2(*row, d=86) > 0], [2, 3, 4], 0)

print("adaptive-moulin-majority.md, Table 4: per cent more for the busiest party at degree 8 over degree 4, without the sealed layer")
CELLS = [(3, 5), (7, 10), (17, 25), (67, 100), (86, 128)]


def more(size):
    model.SEALED, sent = False, []
    for model.E in (4, 8):
        sent.append(size())
    model.SEALED = True
    return 100 * (sent[1] / sent[0] - 1)


span = lambda values: [min(values), max(values)]
batch = lambda t, n, size, pack: more(lambda: max(model.Run(t, n, (t - 1) // 2, n if pack else t, size, pack=pack).sent))
show("control, unpacked batch of 32", span([batch(t, n, 32, False) for t, n in CELLS]), [1.1, 1.1])
show("control, packed batch of 32", span([batch(t, n, 32, True) for t, n in CELLS[1:]]), [1.8, 3.5])
show("unpacked batch of 4", span([batch(t, n, 4, False) for t, n in CELLS]), [2.8, 2.8])
show("packed batch of 4", span([batch(t, n, 4, True) for t, n in CELLS[1:]]), [5.0, 6.5])
show("key generation", span([more(lambda: model.key_generation((t - 1) // 2, n)) for t, n in CELLS]), [4.4, 5.7])

print("resets-moulin-majority.md, sections 2 and 3, at D = 2^32, Q = 2^128, Q_m = 2^73")
target = 2 + 32 + 128 - 256
show("Kem among 2^90 keys, and for Q_m/2 ciphertexts to one key", [target + 90, target + 72], [-4, -22], 0)
show("the second is void from", 128 - (target + 72), 150, 0)
show("messages that pass 2^64 runs among 17 honest parties, a copy and a message an identifier", 64 - log2(17) + 1, 61, 0)
show("2^8 Q_m runs at 2^-329 and at 2^-169", [81 - 329, 81 - 169], [-248, -88], 0)
keys = 73 - log2(22 * 17)
show("F_smp at Q_m batches and Q_m/(22 * 17) keys (not a log)", exp(2 ** (73 - 76.4) + 2 ** (keys - 89.29)), digits=3, under=1.1)
dither = exp(2 ** (73 + 5 - 87.4))
show("the factor for 32 Q_m prepared attempts (not a log)", dither, digits=3, under=1.002)
show("this factor times the 1.034 of the rejection theorem (not a log)", 1.034 * dither, digits=3, under=1.04)
x_squared = 2 * log2(2 * sqrt(2.0 ** (160 - 255)) + 4 * sqrt(2.0 ** (160 - 383)))
show("keys at which 2^-133 a key passes X^2", x_squared + 133, 40, 0)
a_key = log2(1.07 * 2 ** (Y * 511 / 512) + 2.0**-133)
show("x for one key at Y", a_key, -42.6)
show("messages for 2^42.6 keys: 22 replies at 17 lines, and with a copy at each line and one more", [log2(22 * 17) - a_key, log2(23 * 17 + 1) - a_key], [51.2, 51.2])

print("resets-moulin-majority.md, Theorem E and Table 4: ML-KEM terms for one committee of 25, n_h = 2^116")


def theorem_e(q, r, printed):
    star = 2.0 ** (q + 1) + 2.0**116
    kem, search = 600 * (4 * 2.0 ** (r + 32 + q) + 4 * star) / 2.0**256, 2.0**32 * star / 2.0**256
    root = c_depth(32) * sqrt(kem) + 6 * sqrt(search)
    return log2((root + sqrt(kem + 9 * search)) ** 2 if printed else root**2 + kem + 9 * search)


show("control, the first row as Table 4 prints it", [theorem_e(128, r, False) for r in (0, 20)], [-77.7, -57.8])
show("bits by which the form of the theorem lies higher", span([theorem_e(q, r, True) - theorem_e(q, r, False) for q in (128, 160, 180) for r in (0, 20)]), [0.2, 0.2])
show("r = 2^72, form of the table and of the theorem", [theorem_e(128, 72, p) for p in (False, True)], under=-5.5)
show("void from", [void(lambda q: theorem_e(q, 72, p)) for p in (False, True)], [134, 134], 0, 134)

print("resets-moulin-majority.md, section 12")
plateau = stored("security/resets-moulin-majority-indexed.out", r"^with the layer, 2\^73: .* 2\^(-[\d.]+) and ")
show("keys at 17 of 25, and the plateau for one key", [keys, plateau], [64.5, -68.3])
show("their sum", keys + plateau, -4, 0)

print("moulin-majority-channels.md, head and Table 2: the last column at n_ct targets")
text = (CALC / "moulin/majority-channels.out").read_text()
slots = [float(v) for v in re.findall(r"slots 2\^([\d.]+), largest", text)]
used = [slots[0], slots[0], 39, slots[3], slots[3]]  # row 3 caps all ciphertexts at 2^39
exact = [log2(128 * (255 + 128)) + 23] * 2 + [39] + [log2(25 * (24 + 74 * 2**15))] * 2
show("used slots, equal to moulin/majority-channels.out", exact, used, 2)
rest = [float(v) for v in re.findall(r"eps_ct 2\^(-[\d.]+)", text)]  # the other terms are 2^-126 (Delta) or smaller
show("the column", [2 * log2(2 ** (x_squared / 2) + sqrt(2 ** (n + target) + 2**e + 2.0**-125)) for n, e in zip(exact, rest)], [-55.4, -55.4, -55.0, -68.1, -68.1])
search = 2 + 32 + 128 - 225.3
show("search among 2^225.3 challenges, alone and through the term for one key", [search, log2(1.07 * 2 ** (search * 511 / 512))], [-63, -63], 0)

print("moulin-majority-erasure.md: Coll at Q = Q' = n_h = n_x = 2^128, D = 2^32")
bar = 3 * 2.0**128
show("Coll", log2(4 * (2 * sqrt(2 * 2.0**160) + sqrt(bar)) ** 2 * (2.0**128 + bar) / 2.0**512), under=-216)

print("security/randomness-moulin-majority.md, Cost: what a signer receives more under the sealed layer")


def received(size):
    out = []
    for model.SEALED in (False, True):
        out.append(size())
    return out[1] - out[0], 100 * (out[1] / out[0] - 1)


columns = lambda k: [received(lambda: model.plain_received(8, 17, k)), received(lambda: model.packed_received(8, 5, 25, 17, k, True)),
                     received(lambda: model.packed_received(33, 16, 97, 67, k, True))]
show("kB in the three columns", [v[0] / 1e3 for v in columns(32)], [21, 32, 121], 0)
show("per cent of an unpacked batch of 32", columns(32)[0][1], 0.09, 2)
show("per cent of the packed batches of 32", [v[1] for v in columns(32)[1:]], [0.5, 4.4])
show("per cent of the packed batch of four at 17 of 25", columns(4)[1][1], 3.4)
show("per cent of the packed batch of four at 67 of 100", columns(4)[2][1], 21, 0)

print("all printed figures are met" if not missed else "A CHECK FAILED: " + "; ".join(missed))
sys.exit(1 if missed else 0)
