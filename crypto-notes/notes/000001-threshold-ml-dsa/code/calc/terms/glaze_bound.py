#!/usr/bin/env python3
"""Single figures on Glaze's bound under a guess and under many runs of key generation, and three sums of measured costs (seconds and bytes of key generation for a signature, and bytes that the busiest party sends for a first signature with each listed set), for proofs/glaze-guess.md,
glaze-joined.md, glaze-keygen.md, glaze-keygen-all.md and glaze-keygen-quantum.md. Terms are those that the pages state. The level of ML-DSA-65 is
read from margins/tables.out, the share 1/p from variants/glaze_keygen_all.out, and costs from benchmarks/rows/glaze-keygen.jsonl.
Run: python3 glaze_bound.py   (from code/calc/terms; needs mpmath; a few seconds)
"""
import json
import re
import sys
from importlib import import_module
from math import comb, log2
from pathlib import Path

import mpmath as mp

CALC = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(CALC / "variants"))
signing, five = import_module("glaze_quantum_terms"), import_module("glaze_keygen_quantum")
two, rt, lg, show, show_void, void = signing.two, signing.rt, signing.lg, signing.show, signing.show_void, signing.void
RATE, ETA = mp.mpf("1.03"), mp.mpf("1.0003")   # R for one deal and eta: proofs/glaze.md, the key check and Lemma C
bad = []


def check(ok, text):
    print("   %s: %s" % ("ok" if ok else "FAIL", text))
    bad.extend([] if ok else [text])


def reach(factor, linear, square=None):
    """log2 of the calls Q at which factor (Q 2^linear + 2 Q^2 2^square) is 1."""
    a, b = 2 * two(square) if square else 0, two(linear)
    return lg(2 / factor / (b + rt(b * b + 4 * a / factor)))


print("1. glaze-guess.md, section 6: log2 of the calls at which the term Q_h 2^-191.9 of Lemma P reaches 1 under the guess, R and eta")
for t, n, want in ((7, 10, 184.1), (13, 19, 176.2), (17, 25, 170.9)):
    factor = comb(n, t - 1) * RATE * ETA
    alone, both = reach(factor, -191.9), reach(factor, -191.9, -384)
    check(round(alone, 1) == want, "%d of %d: %.2f; with the term 2 Q_h^2 2^-384 too, %.2f" % (t, n, alone, both))

print("2. glaze-guess.md, section 5: the premises at 17 of 25 with all sets of 17 listed, log2")
count, hops = comb(25, 16), 2 * (25 - 17 + 1)   # n_L of Proposition 6; Eng of Lemma C holds 2m MLWE_38
first = lg(mp.mpf("0.01") / (RATE * ETA * two(31.2) * hops))
check(round(log2(0.01 / count), 1) == -27.6, "eta_0 at most 0.01/n_L: %.2f" % log2(0.01 / count))
check(hops == 18 and round(first) == -42 and first < -42, "MLWE_38, %d times in each of 2^31.2 runs, under R and eta: %.2f" % (hops, first))
check(round(first - log2(count)) == -63 and first - log2(count) < -63, "the same with the guess: %.2f" % (first - log2(count)))

print("3. glaze-joined.md, after Corollary A3: R eps_P of Lemma A3 at 2^18 gates a call (security/margins.md), bits over ML-DSA-65's level in gates")
level = float(re.search(r"\| gates \| ([\d.]+)", (CALC / "margins/tables.out").read_text())[1])
over = {e: reach(two(e), -192.6, -384) + 18 - level for e in (0, 6, 7, 10, 20)}
check(over[6] > 0 > over[7] and round(over[20]) == -13, "level %.1f; runs: " % level + ", ".join("2^%d %+.2f" % (e, v) for e, v in over.items()))
check(round(over[10], 1) == -3.2, "control: 2^10 runs give the -3.2 of security/margins-notes.md")

print("4. glaze-keygen.md, glaze-keygen-all.md, glaze-keygen-quantum.md: the engine and the check of the link, log2")
run = two(-130.7) + ETA * (2 / mp.mpf(signing.P) ** 3 + two(-169))   # Lemma C and eps_pre of proofs/glaze.md
engine, many = lg(run * two(64)), lg(run * two(84))
check((round(lg(run), 1), round(engine, 1), round(many, 1)) == (-129.7, -65.7, -45.7), "a run %.2f; 2^64 runs %.2f; under R = 2^20, %.2f" % (lg(run), engine, many))
proofs = [lg(two(20) * (two(128 - a) + 2 * two(256 - b))) for a, b in ((191.9, 384), (229.2, 512))]   # proofs/glaze-calls.md, section 4
check(proofs[0] > many > proofs[1], "R eps_P at Q_h = 2^128 and R = 2^20: %.1f at level 192, %.1f at 228" % tuple(proofs))
row = [lg(five.whole(two(128), two(32), (17, 25, 25), r)) for r in (1, 2 ** 20)]
check(engine > row[0] and many > row[1], "first row of Table 2 in glaze-keygen-quantum.md: %.2f, %.2f" % tuple(row))

print("5. glaze-keygen.md, section 5: sums of measured rows at 17 of 25, row 26")
rows = {r["id"].split("#")[1]: r for r in map(json.loads, (CALC / "../../benchmarks/rows/glaze-keygen.jsonl").read_text().splitlines())}
key, pool = "-t17-n25-f16-row26-format87-sets-all-keys1-threads32", "-t17-n25-f16-row26-format87-sets-%s-keys1-pool16375-coins-engine-stock4"
made = rows["cpu-party" + pool % "all"]["runs"]
parts = [rows[k]["value"] / 1000 for k in ("cpu-party-keygen" + key, "cpu-party-set" + key, "cpu-party-file" + pool % "all")]
sent = [rows[k + key]["value"] / made / 1000 for k in ("bytes-keygen", "in-bytes-keygen")]
check(round(sum(parts) / made, 1) == 5.2, "key generation, keys of the set, file: (%.0f + %.0f + %.1f) s over %d signatures: %.2f s" % (*parts, made, sum(parts) / made))
check([round(x) for x in sent] == [54, 54], "key generation over these signatures: %.1f kB sent, %.1f kB received" % tuple(sent))
ring = [{(x * 25 // 11 + p) % 25 for p in range(17)} for x in range(11)]   # code/glaze/keygen/benches/rows.rs
busy, once = max(sum(i in s for s in ring) for i in range(25)), rows["bytes-first" + pool % "11"]["value"] / 1e6
check(busy == 8 and round(busy * once) == 78, "the busiest party lies in %d of the 11 listed sets: %d times %.2f MB is %.1f MB" % (busy, busy, once, busy * once))

print("6. glaze-keygen-all.md, Theorem 3 with P_key, n = 2^104 and R_0 = R_1, no advantage and no term of P_key that reads no query")
loss = two(float(re.search(r"1/p costs at most ([\d.]+) bit", (CALC / "variants/glaze_keygen_all.out").read_text())[1]))
D0 = two(-512)


def all_sign(q, d, t, runs, level=228, n=two(104)):
    s, k, c = q + n, t - 1, mp.mpf("1.01") * runs * two(-256)
    b = lambda m, bits: (2 * rt(d * q * m) + rt(3 * n * m)) ** 2 * two(-bits)
    key = signing.terms(q, d, row=(t, t, t), level=level, handed=1, n=n)
    zero = key["cap"] + 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * s * D0 + b(1, 256) + 2 * b(runs, 512) + 2 * b(runs, 256) + runs ** 2 * two(-255)
    pad = 2 * mp.pi * rt(6 * k * s * D0) * (2 * rt(k * d * q) + k * n)
    return zero + (rt(3 * n * c + runs * (two(-252) + key["all"] * loss)) + 2 * rt(d * q * c) + pad) ** 2


for t in (5, 8, 17, 20):
    cells = [show(all_sign(two(128), two(d), t, r)) for r in (1, 2 ** 20) for d in (32, 64, 96)]
    unit = [float(all_sign(two(128), two(64), t, r) / r / two(-36)) for r in (1, 2 ** 20)]
    ends = [show_void(void(64, lambda q, d: all_sign(q, d, t, r, 192))) for r in (1, 2 ** 20)]
    check(cells == ["-67.2", "-35.2", "-3.2", "-47.2", "-15.2", "void"] and [round(x, 1) for x in unit] == [1.7, 1.7] and ends == ["2^125.6", "2^105.6"],
          "T = %d: level 228, Q = 2^128, D = 2^32, 2^64, 2^96, one run %s, 2^20 runs %s; %.2f and %.2f R_0 DQ 2^-228; level 192, D = 2^64, void from %s"
          % (t, " ".join(cells[:3]), " ".join(cells[3:]), *unit, " and ".join(ends)))
check(engine > lg(all_sign(two(128), two(32), 20, 1)), "the engine and the check of the link lead at level 228 and D = 2^32")

print("7. glaze-keygen-quantum.md, limit 2: Corollary 3, the guess times the bound of Theorem 2")
guess = lambda q, d, row, runs, level: show(comb(row[1], row[0] - 1) * five.whole(two(q), two(d), row, runs, level))
for row, bits, want in (((7, 10, 7), 7.7, ["-7.5", "-1.9", "void"]), ((17, 25, 25), 21.0, ["void", "void", "void"])):
    cells = [guess(128, 64, row, 2 ** 20, 228), guess(96, 64, row, 2 ** 20, 192), guess(128, 96, row, 1, 228)]
    check(round(log2(comb(row[1], row[0] - 1)), 1) == bits and cells == want,
          "%d of %d, %.1f bits: D = 2^64, R_0 = 2^20, 228 bits %s, 192 bits %s; 228 bits, D = 2^96, one run %s" % (*row[:2], bits, *cells))
print("all checks hold" if not bad else "a check failed")
sys.exit(1 if bad else 0)
