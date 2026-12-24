#!/usr/bin/env python3
# python3 calc/terms/key_moves.py   (from code/)
# Terms of proofs/key-moves-by-rows.md (sections 3, 5 and 6), proofs/key-only.md (sections 3 and 7) and security/ladder.md.
# Logarithms are binary. Each line gives the computed value and the figure of the page, and fails if the figure is not met.
import re
import sys
from math import comb, e, log, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
bad = []


def line(name, pattern):
    """The numbers of the one line of a stored output that matches."""
    found = [m for m in (re.search(pattern, x) for x in (CALC / name).read_text().splitlines()) if m]
    assert len(found) == 1, (name, pattern)
    return [float(x) for x in found[0].groups()]


def lsum(*logs):
    top = max(logs)
    return top + log2(sum(2.0 ** (x - top) for x in logs))


def show(label, value, page, met, digits=2):
    print("%s %s: %.*f; page: %s" % ("ok  " if met else "FAIL", label, digits, value, page))
    if not met:
        bad.append(label)


def rounds(label, value, page, digits=1):
    show(label, value, "%.*f" % (digits, page), abs(value - page) <= 0.5 * 10.0 ** -digits)


def under(label, value, page):
    show(label, value, "under %g" % page, value < page)


def over(label, value, page):
    show(label, value, "over %g" % page, value > page)


# Inputs. Counts: the formulas of variants/rows_move_costs.py (part 7), checked against its output. Reserves: margins/tables.out.
N, TERMS = 25, {"nine-minute terms": 36525 * 86400 / 532, "daily terms": 36525}
places = {k: log2(t * N) for k, t in TERMS.items()}
slots = {("neighbours", k): x + log2(6 * N) for k, x in places.items()}
slots.update({("any two", k): 1 + 2 * x for k, x in places.items()})
near9, any9, near1, any1 = line("variants/rows_move_costs.out", r"^   25: ([\d.]+), ([\d.]+); ([\d.]+), ([\d.]+)$")
row = r"^\| %s \| \+[\d.]+ \| \+[\d.]+ \| \+([\d.]+) \| \+[\d.]+ \| \+([\d.]+) \|$"
kem_gates, kem_depth = line("margins/tables.out", row % "ML-KEM-1024")
dsa_gates, dsa_depth = line("margins/tables.out", row % "ML-DSA-87")
QH = 128

print("1. key-moves-by-rows.md, section 6: slots of ML-KEM over a century among 25, against rows_move_costs.out")
for (how, k), page in zip(slots, (near9, near1, any9, any1)):
    rounds("%s meet, %s" % (how, k), slots[how, k], page)
print("reserves from margins/tables.out, gates and depth 2^64: ML-KEM-1024 %.1f, %.1f; ML-DSA-87 %.1f, %.1f" % (kem_gates, kem_depth, dsa_gates, dsa_depth))
left = kem_gates - slots["any two", "nine-minute terms"]
rounds("bits left in gates, any two meet, nine-minute terms", left, 3.3)
rounds("restarts r at which (2 + r)/2 uses them up", 2 * 2**left - 2, 18, 0)
for (how, k), x in slots.items():
    (under if (how, k) == ("neighbours", "daily terms") else over)("%s meet, %s, against the reserve at depth 2^64" % (how, k), x, kem_depth)
for (how, k), page in zip(slots, (-91.6, -99.0, -70.7, -85.4)):
    rounds("search term 4 Q_h 2^-256 over the slots, Q_h = 2^128, %s meet, %s" % (how, k), slots[how, k] + 2 + QH - 256, page)
for (how, k), page in zip(slots, (-139.6, -147.0, -118.7, -133.4)):
    rounds("failed ciphertexts at 2^-174 a slot, %s meet, %s" % (how, k), slots[how, k] - 174, page)
under("the largest of these, against the far end of frazil.md", max(slots.values()) - 174, -94)
for k, page in zip(places, (27.1, 19.8)):
    rounds("places, the factor on link keys, %s" % k, places[k], page)
under("the larger count of places, against both reserves of ML-DSA-87", max(places.values()), min(dsa_gates, dsa_depth))

print("2. key-moves-by-rows.md, section 3: places times (Q_h + 1) 2^-174.8, the rate of FIPS 203 as in moulin-majority.md, section 8")
for k, at, void in zip(places, (-19.7, -27.0), (147.7, 155.0)):
    rounds("at 2^128 calls, %s" % k, places[k] + QH - 174.8, at)
    rounds("calls at which the bound reaches 1, %s" % k, 174.8 - places[k], void)

print("3. key-only.md, section 3, No answer: 2^-257 + 0.9371^L, from Lemma 4 of gyre-joins.md")
miss = lambda L: lsum(-257, L * log2(0.9371))
rounds("L = 814", miss(814), -76, 0)
rounds("collisions Q_h^2 2^-513 at Q_h = 2^128", 2 * QH - 513, -257, 0)
least = next(L for L in range(1, 13108) if miss(L) < -256)
show("least L under 2^-256", least, "2,743", least == 2743, 0)
under("four calls at L = 814", miss(4 * 814), -256)
over("control, three calls at L = 814", miss(3 * 814), -256)

print("4. key-only.md, section 7, A margin from the tail: mean and cap of epsilon from security/ladder-tail-margin.out")
mean, cap = line("security/ladder-tail-margin.out", r"^margin 160: .* share 2\^(-[\d.]+), at most ([\d.]+);")
print("mean 2^%.2f, cap %.3f" % (mean, cap))
hoeffding = 1 + 384 - 2 * 150 - 2 * log2(cap)
secrets = log2(2816 * log(9))
print("log2 of the exponent 2 2^384 2^-300 / cap^2: %.2f; log2 of the natural logarithm of 9^2816: %.2f" % (hoeffding, secrets))
over("log2 of the exponent after the union over secrets", log2(2.0**hoeffding - 2.0**secrets), 90)
under("Chernoff's bound on a sum over 4 in 2^64 attempts, at the mean plus 2^-150", 4 / cap * (log2(e / 4) + 64 + lsum(mean, -150)), -210)
rounds("bits of e^(3 Q_s eps) at Q_s = 2^64, eps = 2^-70", 3 * 2.0 ** (64 - 70) / log(2), 0.07, 2)

print("5. ladder.md, the step to published SelfTargetMSIS: Lemma 10 of ladder-lemmas.md, ML-DSA-65")
challenges = log2(comb(256, 49)) + 49
rounds("challenges", challenges, 225.35, 2)
finer = (challenges - 1) / 2 - 384
rounds("sqrt(N/2)/2^384", finer, -271.8)
for q, lean, paper in ((128, -128.0, -143.8), (180, -24.0, -91.8)):
    rounds("(Q_h + 2)^2/2^384 + (Q_h + 3)/2^400 at 2^%d" % q, lsum(2 * q - 384, q - 400), lean)
    rounds("the finer step at 2^%d" % q, lsum(q + finer, q - 400), paper)

print("6. key-moves-by-rows.md, section 5, the steps on strings: S = 2 n_pl^2 cap slots, spread 2^-256, 2^128 calls")
for k, page in zip(places, (3.3, 18.0)):
    rounds("cap at which the slots pass the reserve in gates, %s" % k, kem_gates - slots["any two", k], page)
(level,) = line("margins/tables.out", r"^\| ML-DSA-65, MLWE \| (?:[\d.]+ \| ){5}([\d.]+) \|")
for k, cipher, cca in zip(places, (-6.7, -21.4), (2.9, -11.8)):
    S = slots["any two", k] + 64
    rounds("cap 2^64, 4 S (Q + S) 2^-256, %s" % k, 2 + S + lsum(QH, S) - 256, cipher)
    rounds("cap 2^64, S terms at 2^18 gates a call over the price in gates, %s" % k, S + QH + 18 - (level + kem_gates), cca)
reads = log2(N * comb(N - 1, 8)) - 7 + 65 + log2(16 * 257)
rounds("Q from 25 places that read each seed once for 128 attempts, at 2^65 attempts", reads, 94, 0)
rounds("16 Q^2 2^-256 at this Q", 4 + 2 * reads - 256, -64, 0)

print("all figures are met" if not bad else "a check of the figures failed")
sys.exit(1 if bad else 0)
