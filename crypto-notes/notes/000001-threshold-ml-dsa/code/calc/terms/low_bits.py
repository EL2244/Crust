"""The small figures of three pages that follow from stored outputs: proofs/low-bits.md (floors, memory and time of the solvers, the terms on
seeds), proofs/machine-code.md (ML-KEM's bounded sampler) and security/machinery.md (room left by a term, sizes in bytes).

Run: python3 low_bits.py   (a second)

Levels and prices are read from margins/tables.out and margins/quoted.out, the work of the solvers from security/ladder-t0-time.out, and the
factor on hiding from security/adaptive-gyre-soundness.out. All other inputs are stated where they are used. No price is formed here.
"""
import re
from fractions import Fraction
from math import ceil, comb, log, log2
from pathlib import Path

CALC = Path(__file__).absolute().parent.parent
read = lambda name: (CALC / name).read_text()
Q = 8380417


def check(text, ok):
    print("ok  " if ok else "FAIL", text)


def near(text, value, printed, digits=0):
    """The page prints the value rounded to this many digits."""
    check("%s: %.*f, printed %s" % (text, digits + 2, value, printed), abs(value - printed) <= 0.5 * 10 ** -digits + 1e-9)


def row(text, name):
    """The numbers at the head of each cell of a table row."""
    line = next(l for l in text.splitlines() if l.startswith("| " + name + " |"))
    cells = (re.match(r"[-+]?\d+\.?\d*$|[-+]?\d+\.\d+(?= )", c.strip().replace("\u2212", "-")) for c in line.split("|")[2:])
    return [float(m.group()) for m in cells if m]


tables, time = read("margins/tables.out"), read("security/ladder-t0-time.out")
level = {m: row(tables, m)[0] for m in ("core", "rough", "gates", "q40", "q64")}
GATES, CALL = level["gates"], 18  # a hash call takes 2^18 gates (security/margins.md, Table 1)
key = row(tables, "a 256-bit key")[2]
work = lambda unit, s: [float(x) for x in re.findall(r"2\^([\d.]+)", re.search(unit + r": set.*?\nML-DSA-%d (.*?)\n" % s, time, re.S).group(1))]
bits65, gates65, gates44 = work("bit operations", 65), work("gates", 65), work("gates", 44)  # program, exact, exact for a fixed hash, streaming, with pairs
print("Inputs: ML-DSA-65 in gates %.1f; reserve of a 256-bit key %.1f; solvers on ML-DSA-65 in bit operations %s and in gates %s" % (GATES, key, bits65[1:5], gates65[1:5]))
check("the reserve of a 256-bit key is 256 + %d less that level" % CALL, abs(256 + CALL - GATES - key) < 0.051)

print("1. low-bits.md, floors on the bound: log2 of the solver's gates over the level")
near("exact solver at 10^7 queries", gates65[1] - GATES, -102)
near("streaming solver", gates65[4] - GATES, -143)
level44 = row(tables, "ML-DSA-44, MLWE")[5]
higher = [gates44[i] - level44 - gates65[i] + GATES for i in (1, 4)]
check("higher on ML-DSA-44 by %.1f and %.1f bits, printed about 55" % tuple(higher), all(abs(h - 55) <= 1 for h in higher))

print("2. low-bits.md, memory of the solvers")
B, d = (Q - 1) // 32 - 196 - 1, 257
width = (2 * (B + 49 * 2**12)).bit_length()  # Lemma 2: |u| <= B + 49 2^12
good = lambda n: d * ceil(log(512 * n / d) / (log(2) - 2 * d / (9 * d - 1)))  # good rounds, as in ladder-t0-counts.py; each doubles a weight
stored = int(re.search(r"Clarkson: (\d+) good rounds", read("security/ladder-t0-counts.out")).group(1))
check("a weight is a power of two, with at most %d and %d doublings: two bytes" % (good(1e7), good(2**33.2)), good(1e7) == stored and good(2**33.2) < 2**16)
pair = 1536 * width // 8 + 256 * 2 // 8 + 512 * 2
near("u at %d bits, c at 2 bits and 512 weights take %d bytes, in kB" % (width, pair), pair / 1000, 4.9, 1)
near("log2 bytes at 10^7 queries", log2(pair * 1e7), 35.5, 1)
near("log2 bytes at 2^33.2 queries", log2(pair) + 33.2, 45.5, 1)
near("six points of 256 numbers of 200 bits, in kB", 6 * 256 * 200 / 8000, 38)

print("3. low-bits.md, many keys: log2 bit operations at 2^30 keys")
near("exact solver", bits65[1] + 30, 129)
near("streaming solver", bits65[4] + 30, 88)

print("4. low-bits.md, Lemma 13 after Theorem 3")
near("last term at 2^33.2 queries", 2 * 33.2 - 257, -190.6, 1)
two, four = (log2(n) + bits65[2] - 256 for n in (2, 4))
check("key search at the solver's work: 2^%.1f for the two keys of 32 bytes, 2^%.1f if all four keys had 32; printed about 2^-155" % (two, four), two <= -155 <= four)

print("5. machine-code.md, section 6: 280 rounds of three bytes give 560 candidates, each kept with chance 3329/4096")
short = lambda n: Fraction(sum(comb(n, j) * 3329**j * 767 ** (n - j) for j in range(256)), 4096**n)
lg = lambda x: log2(x.numerator) - log2(x.denominator)
near("fewer than 256 are kept", lg(short(560)), -261.2, 1)
for name, k, printed in (("ML-KEM-768", 3, -258), ("ML-KEM-1024", 4, -257.2)):
    check("%s, %d entries: 2^%.2f, at most 2^%s" % (name, k * k, lg(k * k * short(560)), printed), lg(k * k * short(560)) <= printed)
check("control, 270 rounds: 2^%.1f misses the figure" % lg(short(540)), lg(short(540)) > -261)

print("6. machinery.md, oblivious transfer")
for name, l, du, eta, sizes, peak in (("M65", 5, 14, 4, (13.6, 12.2), 0.18), ("M87", 7, 13, 2, (17.9, 16.4), 0.24)):
    for k, printed in zip((l + 1, l), sizes):
        size = 2 * k * 736 + 2 * 32 * (l * du + 5)
        noise = (k + l) * 256 * eta**2 + eta
        top = (256 * l * eta * (Q / 2 ** (du + 1) + 1) + Q / 64 + 1 + noise) / Q
        near("%s, keys of %d elements, %d bytes, in kB" % (name, k, size), size / 1000, printed, 1)
        check("     peak %.3f q with noise %.4f q, printed %s q, under q/4" % (top, noise / Q, peak), round(top, 2) == peak and noise < 0.006 * Q and top < 0.25)
room = lambda term: term + CALL - GATES  # log2 of the uses that a term Q_h 2^-term bears at the level
setup = float(re.search(r"printed 2\^-([\d.]+)", read("variants/lasting_transfers_terms.out")).group(1))
check("Q_h 2^-250 (nunatak-ot.md, Theorem 3) leaves 2^%.1f runs and 2^%.1f OTs, printed 2^64 and 2^72" % (room(250), room(250) + 8), 64 <= room(250) < 65)
near("2^-125 over 2^64 runs", 64 - 125, -61)
check("Q_h 2^-%.1f for a set-up leaves 2^%.1f runs, printed 2^63" % (setup, room(setup)), 63 <= room(setup) < 64)

print("7. machinery.md, section 4")
check("J of ML-KEM-1024 reads 32 + %d = 1,600 bytes" % (32 * (4 * 11 + 5)), 32 + 32 * (4 * 11 + 5) == 1600)

print("8. machinery.md, Proposition 3")
com, opening = 8 * 736, 16 + 122 * 32
check("commitment %d and opening %d bytes" % (com, opening), (com, opening) == (5888, 3920))
near("four of each for 64 bytes, in kB", 512 // 128 * (com + opening) / 1000, 39)
check("hash form (specs/moulin-unaided.md, 3.3): fingerprint, padded piece and opening of 64 bytes each, %d" % (3 * 64), 3 * 64 == 192)
coins = 256 * (122 + 7 * 7 + 16)
check("uniform bits read: %d" % coins, coins == 47872)
m87 = row(tables, "ML-DSA-87, MLWE")
bare = [m87[2] - level["core"], m87[4] - level["rough"], m87[5] - GATES, m87[6] - level["q40"], m87[6] - level["q64"]]
count = log2(123 * 127 * (2**22 + 1))
near("log2 uses, 127 corrupt parties and 2^22 resharings", count, 35.9, 1)
near("least of the reserves %s of a bare M87 instance, less that count" % ", ".join("%.1f" % x for x in bare), min(bare) - count, 22)

print("9. machinery.md, Table 3 under adaptive corruption, 17 of 25 with f = a = 8")
margin = row(read("margins/quoted.out"), "Commitments of Gyre on a log")[4] - GATES
loss = float(re.search(r"^17 25 8 \| [\d.]+ \| ([\d.]+)", read("security/adaptive-gyre-soundness.out"), re.M).group(1))
factor = log2(2 * comb(25 - 8, 8))
near("margin in gates", margin, 56)
near("less %.1f bits for each resharing" % loss, margin - loss, 37)
near("the factor 2 C(17, 8)", factor, 15.6, 1)
near("M87 in gates at 2^40 commitments", bare[2] - 40 - factor, 7.6, 1)

print("10. machinery.md, decapsulation failures at 2^-174.8 (FIPS 203, Table 1)")
near("classical term against the level in gates", room(174.8), -11)
near("8 (Q + 1)^2 delta reaches 1 at log2 Q", (174.8 - 3) / 2, 85.9, 1)
