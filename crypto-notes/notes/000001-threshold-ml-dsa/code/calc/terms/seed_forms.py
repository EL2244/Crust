"""Small figures of proofs/seed-forms.md and security/randomness-seeds.md: union bounds, guesses, unknowns left and shares of bytes.

Run: python3 seed_forms.py   (at once)
Prices, terms and bytes are read from the stored outputs named below. N = 3f + 1 on the first page, and f is (N - 1) // 3 between such sizes.
"""
import ast
import re
import sys
from math import comb, log, log2, sqrt
from pathlib import Path

CALC, bad = Path(__file__).resolve().parent.parent, []


def lines(path, start):
    return [x for x in (CALC / path).read_text().splitlines() if x.startswith(start)]


def show(name, value, holds):
    print(("ok   " if holds else "FAIL ") + name + ": " + value)
    if not holds: bad.append(name)


print("proofs/seed-forms.md")
f = 8
show("publicly verifiable dealing, N = 25: times that ML-KEM enters in an epoch, and bits", "%d, %.1f" % ((2 * f + 1) ** 2, 2 * log2(2 * f + 1)),
     (2 * f + 1) ** 2 == 289 and round(2 * log2(2 * f + 1), 1) == 8.2)

low, high = (8224 - 1).bit_length(), 28  # squares of one key (specs/varve-keys.md, section 1); the cap on bits of an index (specs/gyre-async.md, Box P)
err = lambda n, p: log2(p * comb(n, (n - 1) // 3)) - 256
show("squares by fit: degree of the weights, for one key and at most", "%d, %d" % (low, high), low == 14)
for n, bound in ((25, -231), (100, -163)):
    show("squares by fit, N = %d: log2 of the error for each hash call, at both degrees" % n, "%.1f, %.1f" % (err(n, low), err(n, high)), bound - 1 < err(n, high) < bound)
first = [min(n for n in range(4, 200) if err(n, p) > -192) for p in (low, high)]
show("squares by fit: first N at which the error passes 2^-192, at both degrees", "%d, %d" % tuple(first),
     first == [70, 70] and all(err(n, low) > -192 for n in range(70, 200)))

rms = sqrt(2 * 4 * 256 * f)  # the mean square of the singular values is the squared norm: 2 vectors of rank 4, and f parts of deviation 1
show("summed key, N = 25, rank 4: root mean square of the singular values of the cheaters' sum", "%.0f" % rms, rms == 128)

gates = min(float(x.split("|")[7].split()[0]) for x in lines("margins/quoted.out", "| IBE at degree f"))
for name, views, loss, left in (("864,000", 864000, 24, 181), ("2^64", 2**64, 68, 137)):
    x = log2(16 * views)
    show("IBE at degree f, %s views: price in gates, bits for the guess and 16 columns, bits left" % name, "%.1f, %.1f, %.1f" % (gates, x, gates - x),
         (round(x), round(gates - x)) == (loss, left))

print("\nsecurity/randomness-seeds.md")
guess = [log2(sum(comb(25, j) for j in range(k + 1))) for k in (8, 12)]
show("guess of the corrupt set, 8 and 12 of 25: bits", "%.1f, %.1f" % tuple(guess), [round(x, 1) for x in guess] == [20.8, 24.0])

row = lines("variants/engine_cipher_terms.out", "13 of 25 | 22")[0].split("|")
cost = [2 ** float(row[k].split(";")[1]) / log(2) for k in (2, 3)]  # the factor is e^sigma, and the output rounds log2 sigma up
show("AES among 25: bits that the factor costs, priced and at the caps", "%.4f, %.3f" % tuple(cost), cost[0] < 0.002 and cost[1] < 0.05)

bits, pair = log2(comb(256, 49)) + 49, []  # challenges of ML-DSA-65
for depth in (30, 54):  # calls in sequence (security/margins.md, Table 1); the bound is 8 Q^2 min(Q, D) / 2^bits (margins/_margins.py)
    pair.append(max((bits - 3 - depth) / 2, (bits - 3) / 3))
show("Top from the approvers: bits of the challenges; log2 of quantum calls at which the bound on collisions reaches 1, at 2^30 and 2^54 calls in sequence",
     "%.2f; %.1f, %.1f" % (bits, *pair), round(bits, 2) == 225.35 and [round(x) for x in pair] == [96, 84])

left = [1280 - share * 2816 / 100 for share in (37, 34)]  # shares from experiments/attacks-yedoma/tests/keys/link.rs
show("key generation among five: unknowns left at 37 and 34% shown, and their shares of 1,280", "%.0f, %.0f; %.0f%%, %.0f%%" % (*left, *[x / 12.8 for x in left]),
     [round(x, -1) for x in left] == [240, 320] and round(left[1] / 12.8) == 25)
left = [256 * (5 - j) for j in (2, 3, 4)]  # j rows of A give j equations on five unknowns in each of 256 places of the NTT
show("Serac, second kind: unknowns left at two, three and four polynomials shown", "%d, %d, %d" % tuple(left), left == [768, 512, 256])

COSTS = "security/resets-seeds-costs-yedoma.out"
listed = lambda start: ast.literal_eval(re.search(r"\{.*\}", lines(COSTS, start)[0]).group())
top, fetch = listed("Top on slots"), listed("A sealed Fetch")


def sealed(start, M):
    """kB plain, kB added as Table 1 counts, and kB added with Top and Fetch sealed."""
    cell = [c.split(",") for c in lines(COSTS, start)[0].split("|")]
    batch, (t, low_), total = float(cell[2][2]), map(float, cell[4]), float(cell[5][0])
    counted = (batch + t + low_) / 1e3
    return total - counted, counted, (batch + top[M][1] + low_ + fetch[M]) / 1e3


plain, counted, built = sealed("(25, 8, 9) |", 25)
show("Yedoma on slots among 25: kB plain; added as counted and with Top and Fetch sealed; shares", "%.1f; %.1f, %.1f; %.0f%%, %.0f%%" % (plain, counted, built, 100 * counted / plain, 100 * built / plain),
     (round(100 * counted / plain), round(100 * built / plain)) == (41, 45))
seen = float(lines("../yedoma/runs/seals.txt", "  kB added from busiest")[2].split()[6])
show("control, among 13: kB added by the same sum, and on the crate", "%.1f, %.1f" % (sealed("(13, 4, 5) |", 13)[2], seen), abs(sealed("(13, 4, 5) |", 13)[2] / seen - 1) < 0.01)
kb = [float(x.split("|")[1].split(";")[0]) for x in lines("../serac/runs/plans.txt", "17 of 25 |")[:2]]
show("Serac as built, 17 of 25: kB plain and sealed; added share", "%.1f, %.1f; %.0f%%" % (*kb, 100 * (kb[1] / kb[0] - 1)), round(100 * (kb[1] / kb[0] - 1)) == 21)
sys.exit(1 if bad else 0)
