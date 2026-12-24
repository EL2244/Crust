#!/usr/bin/env python3
"""Terms of proofs/nunatak-import.md (Table 1 and the limits) and proofs/nunatak-ot.md (sections 1, 2, 3 and 5).

Run: python3 nunatak_cores_b.py   (standard library, under a second)

All figures are base-2 logarithms. Prices, gaps and counts are read from the outputs named below or stated with their source, and none is estimated here.
Each check rounds as the page does: up, down or to the nearest tenth.
"""
import re
import sys
from math import ceil, floor, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
bad = []
up, down, near = (lambda x: ceil(x * 10 - 1e-9) / 10), (lambda x: floor(x * 10 + 1e-9) / 10), (lambda x: round(x, 1))


def read(name, pattern):
    return [float(x) for x in re.search(pattern, (CALC / name).read_text()).groups()]


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text)
    bad.extend([] if holds else [text])


def figure(text, value, rounding, printed):
    check("%s: %.2f, printed %.1f" % (text, value, printed), rounding(value) == printed)


print("Inputs")
src, env = (CALC / "security/nunatak-import.py").read_text(), {}
exec(src[:src.index("\nprint(")], env)
add, theta, terms = env["add"], env["theta"], env["terms"]
T = "margins/tables.out"
(level,), (call,) = read(T, r"\| gates \| ([\d.]+) \|"), (18,)
(reserve,) = read(T, r"\| a 256-bit key \| \S+ \| \S+ \| \+([\d.]+) \|")
key, ct = (read(T, r"\| Base OT's %s\S* \|(?:[^|]*\|){4} ([\d.]+) \|" % n)[0] for n in ("key", "ciphertext"))
print("   margins/tables.out, gates: ML-DSA-65 %.1f, Base OT's key %.1f and ciphertext %.1f, reserve of a 256-bit key %.1f; one hash call 2^%d gates (security/margins.md, the method)" % (level, key, ct, reserve, call))
gap = {r: read("margins/masks.out", r"%s form, T = %d, .*core ([\d.]+), gates ([\d.]+); at (\d+) terms" % r) for r in (("stock", 17), ("programmed", 17), ("stock", 5))}
print("   margins/masks.out, gaps in core-SVP and gates, terms an attempt: " + "; ".join("%s, T = %d: %.2f, %.2f, %d" % (*r, *g) for r, g in gap.items()))
(setup,) = read("variants/lasting_transfers_terms.out", r"printed 2\^-([\d.]+)")
(received,) = read("variants/ot_bytes_recount.out", r"H left alone\n(?:.*\n){4}   T = 17:.* ([\d.e+]+) transfers received")
masks, base = read("variants/carried_inputs.out", r"2\^([\d.]+) for masks and 2\^([\d.]+) for base transfers")
print("   a set-up Q_h 2^-%.1f (variants/lasting_transfers_terms.out); %.2g transfers received at T = 17 (variants/ot_bytes_recount.out); terms 2^%.1f and 2^%.1f (variants/carried_inputs.out)" % (setup, received, masks, base))

print("1. nunatak-import.md, under Table 1 and in the limits: the hybrid over keys that are new in each batch, n = 2^80, N_q = N_b = 2^64")
keys = lambda iota: (2 + 3) + 2 + 1 + iota      # MAC, fresh strings and generator in eps'_2 (nunatak-quantum.md, Theorem 1), and MAC in each eps_1
check("keys at iota = 1: %d N_b, as under Table 1 of nunatak-quantum.md; %d N_b at iota = 3" % (keys(1), keys(3)), keys(1) == 9)
hybrid = lambda q, d, iota=1: log2(keys(iota)) + 64 + theta(q, d, 80) - 256
ab = lambda q, d, i: add(terms(q, d)[i], hybrid(q, d))
c = lambda q, d, iota=1: 2 * add(terms(q, d)[2] / 2, hybrid(q, d, iota) / 2, (d + hybrid(q, d, iota)) / 2)      # from above, as a root of a sum is under the sum of roots
c_low = lambda q, d, iota=1: d + hybrid(q, d, iota)
figure("the hybrid at Q = 2^96, D = 2^64", hybrid(96, 64), up, -26.8)
figure("the hybrid at Q = 2^128, D = 2^40", hybrid(128, 40), up, -18.8)
check("(a), (b) at Q = 2^128: %.2f, %.2f at D = 2^58, and the hybrid alone %.2f at 2^59; void from 2^59" % (ab(128, 58, 0), ab(128, 58, 1), hybrid(128, 59)), max(ab(128, 58, 0), ab(128, 58, 1)) < 0 < hybrid(128, 59))
rows = ((96, 64), (128, 40), (128, 64), (128, 96))
check("(c), D times the hybrid in the four rows: %s; void in all" % ", ".join("%.1f" % c_low(*r) for r in rows), min(c_low(*r) for r in rows) > 0)
check("(c) at Q = 2^128: %.2f at D = 2^29 and %.2f at 2^30, or %.2f and %.2f at iota = 3; void from 2^30" % (c(128, 29), c_low(128, 30), c(128, 29, 3), c_low(128, 30, 3)), max(c(128, 29), c(128, 29, 3)) < 0 < c_low(128, 30))
check("control: the terms of Table 1 alone leave (c) under 1 at D = 2^30, %.1f" % terms(128, 30)[2], terms(128, 30)[2] < 0)

print("2. nunatak-ot.md, section 1: caps on attempts in core-SVP where a loss counts double, half the gap less log2(2 n_h + 1)")
for (r, g), printed in zip(gap.items(), (6.7, 20.4, 28.9)):
    figure("%s form, T = %d" % r, g[0] / 2 - log2(g[2]), near, printed)

print("3. nunatak-ot.md, section 2: AES-256 in counter mode on one leaf, 17 transfers for each of M = 24,576 positions (paragraph Packing), one bit each")
blocks = 17 * 24576 // 128
check("blocks of 128 bits: %d" % blocks, blocks == 3264)
figure("b^2 2^-129", 2 * log2(blocks) - 129, near, -105.7)

print("4. nunatak-ot.md, section 3: 2^64 sessions of three signers, three runs of 256 transfers each")
figure("Lemma 2, 65 2^-256 on two global keys a session", log2(65 * 2) + 64 - 256, up, -184.9)
figure("transfers under the linear rule", key - level, down, 75.9)
figure("transfers where a loss counts double", (key - level) / 2, down, 37.9)
figure("sessions where a loss counts double", (key - level) / 2 - log2(3 * 256), down, 28.3)
check("the ciphertext instance does not bind: gap %.1f" % (ct - level), ct > key)
runs = 64 + log2(3)
figure("runs", runs, near, 65.6)
figure("Q_h 2^-250 for each run, bits under the level", level - (250 + call - runs), near, 1.4)
figure("Q_h 2^-%.1f for each set-up, bits under the level" % setup, level - (setup + call - runs), near, 2.5)
figure("the reserve of a 256-bit key, as in margins/tables.out", 256 + call - level, near, reserve)

print("5. nunatak-ot.md, the example at 17 of 25: the solvers' own work and the plateau, 2^64 signatures")
corrections, leaves, links = 64 + log2(17 * received * 17), 64 + log2(17 * received * 32 * 256), 56 + log2(17 * 16 / 2)
figure("gates for corrections of 17 bits", corrections, near, 97.6)
figure("gates for one bit of each of 32 * 256 leaves", leaves, near, 106.5)
figure("terms for base transfers, 256 on the key and 256 on the ciphertext for each of 2^%.2f links" % links, links + 9, near, base)
figure("plateau of the masks", masks + corrections - level, near, -34.9)
figure("plateau of the base transfers", links + 9 + leaves - level, near, -25.2)
figure("plateau of the masks at their own width", masks + corrections - level - gap["stock", 17][1], near, -55.7)
figure("plateau of the base transfers at their own widths", links + 8 + leaves + add(-key, -ct), near, -102.1)
check("control: with the work on corrections alone the base transfers miss the printed plateau, %.1f" % (links + 9 + corrections - level), near(links + 9 + corrections - level) != -25.2)
sys.exit(1 if bad else 0)
