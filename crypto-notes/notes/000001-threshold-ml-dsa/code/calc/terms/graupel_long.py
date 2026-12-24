#!/usr/bin/env python3
"""Single figures on clones, caps and counts in three proofs on Graupel and two on Gyre.

Run: python3 graupel_long.py
The quantum bounds of part 1 are the class T of ../security/resets-lift-graupel.py and keys() of ../security/graupel-long-keys.py, read from
the text of these scripts without their toys. Prices and reserves are read from ../margins/tables.out. Other inputs name their page.
Each line ends with ok if the figure of the page is met, and with MISSED if not.
"""
import ast
import os
import re
from decimal import Decimal as Dc, getcontext
from math import comb, cosh, exp, log, log2, pi, sinh, sqrt

getcontext().prec = 60; getcontext().Emin = -10 ** 8; getcontext().Emax = 10 ** 8
CALC = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
read = lambda name: open(os.path.join(CALC, name), encoding="utf-8").read()
two = lambda x: Dc(2) ** Dc(x)
lg = lambda x: float(Dc(x).ln() / Dc(2).ln())
Z0 = Dc(0)


def take(script, *names):
    nodes = [x for x in ast.parse(read(script)).body if getattr(x, "name", None) in names]
    exec(compile(ast.Module(nodes, []), script, "exec"), globals())


def row(name):
    """The numbers in the first row of tables.out with this name."""
    line = next(x for x in read("margins/tables.out").splitlines() if x.startswith("| %s |" % name))
    return [float(c.replace("\u2212", "-")) for c in line.split("|")[2:] if re.fullmatch(r" [+\u2212]?[\d.]+ ", c)]


def say(text, good):
    print("%s: %s" % (text, "ok" if good else "MISSED"))


show = lambda x: "%.1f" % lg(x) if x < 1 else "void"
shown = lambda xs: ", ".join(show(x) for x in xs)
ROWS = ((64, 40), (64, 64), (96, 64), (128, 40), (128, 64))

print("== proofs/graupel-long-keys.md, section 5: the second column of Table 1 at more key generations")
take("security/resets-lift-graupel.py", "T")
take("security/graupel-long-keys.py", "weak", "keys")
s = two(-256)
short = lambda kg: [keys(T(*r), True, two(64), Dc(1), two(64), kg=two(kg)) for r in ROWS]
long_ = lambda kg: [keys(T(*r), True, two(64) * s, two(65) * s, two(65) * s, kg=two(kg)) for r in ROWS]
stored = [x.split() for x in read("security/graupel-long-keys.out").splitlines() if re.match(r" *\d+ +\d+ \|", x)]
say("at Q_kg = 1 and 2^20 the formulas give the cells of graupel-long-keys.out",
    [[show(a), show(b), show(c)] for a, b, c in zip(short(0), long_(0), long_(20))] == [[x[3], x[4], x[-1]] for x in stored])
a, b = short(38), long_(38)
say("Q_kg = 2^38, as specified %s; under rule L %s" % (shown(a), shown(b)), shown(b) == "-86.7, -83.3, -51.5, -43.6, -19.6")
gain = ["%.1f" % (lg(x) - lg(y)) for x, y in zip(a[:4], b)]
say("the gain of the rule on the first four rows, in bits: %s" % ", ".join(gain), gain[0] == "3.7" and min(gain[1:]) == "23.3" and max(gain[1:]) == "23.6")
a, b = short(64), long_(64)
say("Q_kg = 2^64, as specified %s; under rule L %s" % (shown(a), shown(b)), shown(b) == "-60.7, -57.3, -25.5, -17.6, void")
most = max(lg(x) - lg(y) for x, y in zip(a[:4], b))
say("the largest gain there is %.2f bits, within 1.1" % most, most <= 1.1 and a[4] >= 1)
sponge = two(2 * 180 - 513) + two(2 * 180 - 512)
say("the sponge at 2^180 calls: a collision on 512 bits and a guess of the state of a keyed call, 2^%.1f, under 2^-151" % lg(sponge), lg(sponge) < -151)

print("== proofs/graupel-quantum.md, opening: the search for ML-KEM's 32-byte message at 4DQ 2^-256 for each ciphertext")
challenges = log2(comb(256, 49)) + 49
say("it passes DQ over 2^%.1f challenges from Q_ct = 2^%.1f, near 2^29" % (challenges, 254 - challenges), round(254 - challenges) == 29)
last = {(int(x[0]), int(x[1])): x[-1] for x in (y.split() for y in read("graupel/strong_quantum.out").splitlines()) if len(x) == 13 and x[2] == "90"}
lifted = [two(last[r]) + two(38 + 2 + sum(r) - 256) for r in ROWS]
say("the last column of Table 2, %s, with this term at Q_ct = 2^38: %s" % (", ".join(last[r] for r in ROWS), shown(lifted)),
    shown(lifted) == "-112.0, -88.0, -56.0, -48.0, -24.0")

print("== proofs/second-committees-graupel-static.md, sections 1 and 6, at Q_run = 2^64")
slots, fail = 255 * two(64), two("-174.8")
eps = lambda ct, ek: slots * min(ct, slots) * two(-256) + (min(ct, slots) ** 2 + ek ** 2) * two(-257) + two(-182)
top = eps(slots, two(72))
say("eps_ch at its largest for n_ek up to 2^72: 2^%.3f, under 2^-111" % lg(top), lg(top) < -111)
each = slots * two(-256) + (slots + two(72)) * two(-257) + two(-182)
say("eps_ch is at most Q_ct 2^%.1f in this range, under the failure term Q_ct 2^-174.8" % lg(each), each < fail)
say("the failure term is 2^%.1f at Q_ct = 2^46 and 2^%.1f at 2^72" % (lg(two(46) * fail), lg(two(72) * fail)),
    shown([two(46) * fail, two(72) * fail]) == "-128.8, -102.8" and last[64, 40] == "-128.8")
pairs = two(256) * (two(256) - 1) / 2 * (two(-512) + (Dc(3) / 8) ** 1024)
say("equal errors: (3/8)^1024 = 2^%.1f; pairs of seeds with one key have the mean %.2f, and some pair exists with chance 1 - exp(-mean) = %.2f"
    % (lg((Dc(3) / 8) ** 1024), pairs, 1 - exp(-pairs)), pairs < 1 and "%.2f" % (1 - exp(-pairs)) == "0.39" and round(lg((Dc(3) / 8) ** 1024)) == -1449)
for ek, cap in ((38, -146), (72, -112)):
    breach = (slots + 128 + pairs) * two(ek - 256)
    say("a breach of the rule on keys at n_ek = 2^%d: 2^%.3f, under 2^%d" % (ek, lg(breach), cap), lg(breach) < cap)

print("== proofs/gyre.md, sections 2, 5 and 8")
key, masks = row("ML-DSA-65, MLWE"), next(x for x in read("margins/tables.out").splitlines() if x.startswith("| Gyre's masks | 1,280"))
masks = [float(c) for c in masks.split("|")[-5:-2]]
key = [key[2], key[5], key[6]]
loss = [log2(1 + 2 ** (71 + k - m)) for k, m in zip(key, masks)]
say("core, gates, quantum: key %s, masks %s; loss at 2^71 attempts %s bit, under 0.1"
    % (key, masks, ", ".join("%.3f" % x for x in loss)), max(loss) < 0.1)
for name, calls, want in (("at the cap, 416 L^2", 416 * 814 ** 2, (92.0, 185, -18)), ("in the mean, 2 L", 2 * 814, (74.7, 150, -53))):
    q = log2(calls) + 64
    work = 2 * q + 1
    say("L = 814, %s an attempt: 2^%.1f calls, 2^%.1f products; 2^64 terms give 2^%.1f on the key's instance and 2^%.1f on the masks' own"
        % (name, q, work, 64 + work - key[2], 64 + work - masks[2]),
        (round(q, 1), round(work), round(64 + work - masks[2])) == want and 64 + work > key[2])
p = 0.185                                                         # section 3 of the page; ../gyre/circuit.out
for W, want in ((1, "5.4 66.4"), (4, "7.2 66.8"), (8, "9.9 67.3")):
    n = W / (1 - (1 - p) ** W)
    say("sets of %d at p = 0.185: %.2f attempts a signature, 2^%.2f for 2^64 signatures" % (W, n, 64 + log2(n)), "%.1f %.1f" % (n, 64 + log2(n)) == want)

print("== proofs/resets-gyre.md, Theorems 1 and 4")
links = log2(2 * 25 * 25 * (2 ** 15 + 1))
say("2 N r N_L at 25 parties and 2^15 resharings: 2^%.2f r^2" % links, "%.1f" % links == "25.3")
r = (174.8 - 128 - links) / 2
say("the failure term passes 2^-128 from r = 2^%.2f, so at 2^11" % r, 10 < r <= 11)
text = read("margins/tables.out")
reserve = [float(c) for c in re.search(r"^\| ML-KEM-1024 \|(.*)\|$", text, re.M)[1].split("|")]
gates, deep = (reserve[2] - links) / 2, (reserve[4] - links) / 2
say("the reserves %.1f in gates and %.1f at depth 2^64 are spent at r = 2^%.2f and r = %.1f" % (reserve[2], reserve[4], gates, 2 ** deep),
    "%.1f" % gates == "16.7" and 7 < 2 ** deep <= 8)
field = 12 * log2(8380417)                                        # e = 12 at T + a = 25, as in ../gyre/async_counts.py
rate = log2(28 * 25 ** 2 * comb(8 + 8 + 1, 8)) - field
say("17 of 25 with f = a = 8: the field has 2^%.2f elements, eps_e = 2^%.2f" % (field, rate), field >= 275.9 and "%.1f" % rate == "-247.3")
say("2 n_d / q^12 is 2^%.1f at n_d = 2^18, under 2^-256, and passes eps_e from n_d = 2^%.2f, so at 2^28" % (19 - field, rate + field - 1),
    19 - field < -256 and 27 < rate + field - 1 <= 28)
