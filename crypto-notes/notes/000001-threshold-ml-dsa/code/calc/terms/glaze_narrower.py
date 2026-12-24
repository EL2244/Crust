#!/usr/bin/env python3
"""Figures of the narrower key, the pooled pick, the quantum bound and the renewal of Glaze that no other script prints.
Run: python3 glaze_narrower.py   (from code/calc/terms; needs mpmath; a few seconds)
Levels and prices are read from margins/tables.out. Other inputs come from the named outputs or from the page that a label names. No attack is priced here.
"""
import re
import runpy
from math import ceil, comb, exp, floor, log, log2, sqrt
from pathlib import Path

import mpmath as mp

CALC = Path(__file__).resolve().parent.parent
read = lambda name: (CALC / name).read_text().splitlines()
line = lambda name, start: next(x for x in read(name) if x.strip().startswith(start))
gates = lambda start, column: float(line("margins/tables.out", start).split("|")[column].replace("+", ""))
up = lambda x: ceil(10 * x - 1e-9) / 10
failed = []


def check(ok, text):
    print("   %s: %s" % ("ok" if ok else "FAIL", text))
    if not ok:
        failed.append(text)


LEVEL, CALL = gates("| gates |", 2), 18      # ML-DSA-65 in gates; log2 of the gates of a hash call (security/margins.md, the cost models)
KEY, MAP = gates("| Glaze's narrower key, late form", 6), gates("| Glaze's narrower key, levelled map", 6)


def margin(runs, collisions=True):
    """Bits over the level at which runs times eps_P of Lemma A3 (proofs/glaze-joined.md) reaches 1."""
    lo, hi = 100.0, 250.0
    for _ in range(80):
        q = (lo + hi) / 2
        lo, hi = (q, hi) if runs * (2 ** (q - 192.6) + collisions * 2 ** (2 * q - 383)) < 1 else (lo, q)
    return lo + CALL - LEVEL


print("1. proofs/glaze-narrower-key.md, limits, and ideas/test-hidden/glaze-narrower-key.md: runs of key generation")
m = {r: margin(r) for r in (1, 64, 128, 2**20)}
check(m[64] > 0 > m[128], "margin in gates of R eps_P at 1, 64, 128 and 2^20 runs: %+.1f, %+.1f, %+.2f, %+.1f" % tuple(m.values()))
check(round(m[1], 1) == 5.4, "control: one run gives the +5.4 of Table 8 in security/margins.md")
room = MAP - LEVEL - 0.47      # the loss of Corollary D2 (a)
check(17 < room < 18, "margin of the key: %.1f - %.1f - 0.47 = %.1f bits, kept at 2^17 runs and used up at 2^18" % (MAP, LEVEL, room))

print("2. proofs/glaze-pooled-pick.md")
work = float(re.search(r"under 2\^([\d.]+)", line("variants/pooled_batch_terms.out", "on the worst mix")).group(1))
key65, glaze = gates("| Glaze's hidden piece", 6), float(line("margins/fixed_work.out", "Glaze | mlwe-glaze").split("|")[2].split(";")[0])
check(round(work + 15 - key65) == -56 and round(glaze) == -96 and round(64 - 131.7, 1) == -67.7,
      "Premise B: plateau %.1f + 15 - %.1f = %.1f; Glaze's %.1f; the engine's term of Premise E at 2^64 runs %.1f" % (work, key65, work + 15 - key65, glaze, 64 - 131.7))
f = line("variants/glaze_key.out", "87 (1, 0.663), 17 of 25").split("|")
grid, renyi = float(f[5].split()[0]), float(f[-1].split(",")[1])
check(grid < 1.38 and round(1.38 / log(2)) == 2 and round(renyi, 2) == 0.02, "theorem, row 87; 17 of 25: Lambda_grid %.3f, its factor at 1.38 %.2f bits, the Renyi form %.3f bit" % (grid, 1.38 / log(2), renyi))
hedge = log2(2.0**-128 + 2.0 ** (64 + 128 - 512) + 2.0 ** (128 - 257) + 1.03 * 25**2 * 2.0**-256)
check(hedge < -127, "theorem: eps_hedge of Corollary 4 in proofs/glaze.md at Q_h = 2^128, Q_run = 2^64, N = 25: 2^%.2f" % hedge)

ROWS = (("65; 7 of 10", 0.051, 16, 33, 7), ("65; 13 of 19", 0.190, 64, 183, 13), ("65; 17 of 17", 0.144, 32, 91, 17), ("65; 17 of 25", 0.319, 128, 560, 17), ("87; 17 of 25", 0.087, 32, 68, 17),
        ("87; two blocks", 0.168, 64, 165, 17), ("87; fours", 0.105, 32, 74, 17), ("87; triples", 0.119, 32, 80, 17))      # Table 2a: v as fitted, K, R, T
past = lambda w, sub, R: mp.erfc((log(8 * R) + sub / 2 - 0.034) / sqrt(2 * w)) / 2      # W^c = exp(xi - sub/2 + 0.034) over 8R, for xi normal of variance w
top = [float(mp.log(K * past(1.44 * v * (T - 1) / T, 1.44 * v * (T - 1) / T, R), 2)) for _, v, K, R, T in ROWS]
print("   Game 7, log2 of K times the tail of W^c over 8R at the largest v^c: " + ", ".join("%s %.1f" % (r[0], x) for r, x in zip(ROWS, top)))
check(all(x < -154 for x in top[:3] + top[4:]) and round(top[3]) == -121 and round(top[3] + 68) == -53, "under -154 on seven rows; on 65; 17 of 25 %.0f, and %.0f over 2^68 nonces" % (top[3], top[3] + 68))


def mean(v, K, R, T, peaks, cells=120):
    """The same in the mean over challenges. |c|^2 / tau at a peak is exponential, cut at 6 and read at the upper end of its cell. The peaks are equal, at most 5.4, with a spread of at most 0.4."""
    high = min(5.4, 1 + 0.4 * sqrt((128 - peaks) / peaks))
    rest, step = (128 - peaks * high) / (128 - peaks), 6 / cells
    one = [(exp(-i * step) - exp(-(i + 1) * step)) / (1 - exp(-6)) for i in range(cells)]
    law = [1.0]
    for _ in range(peaks):
        new = [0.0] * (len(law) + cells - 1)
        for i, a in enumerate(law):
            for j, b in enumerate(one):
                new[i + j] += a * b
        law = new
    w = lambda i: min(1.42, rest + (high - rest) * (i + peaks) * step / 128) * v * (T - 1) / T
    return float(mp.log(K * sum(p * past(1.01 * w(i), w(i), R) for i, p in enumerate(law)), 2))


means = [mean(*ROWS[3][1:], p) for p in range(1, 17)]
check(ceil(max(means)) == -154, "65; 17 of 25 in the mean over challenges, at 1 to 16 peaks: " + ", ".join("%.1f" % x for x in means))
n2 = 12 * 128
L = 8 * 128 + 8 + 16 + 8 * 8**3
ratio = max(2 * (2**13 + 9), 16 * n2)
cap = 2**22 * log2(1 - 1 / ratio)
rounds = 68 + log2(ratio + 2**13)
check(L < 2**13 and round(log2(ratio), 1) == 14.6 and round(cap) == -246 and cap + 1 < -221, "limits, the loops: L %d; a round is kept with 2^-%.2f; 2^22 rounds fail with 2^%.1f" % (L, log2(ratio), cap))
check(round(rounds) == 83 and rounds + log2(2 * n2) < 95, "limits, both loops at Q_a = 2^68: 2^%.1f rounds, 2^%.1f calls" % (rounds, rounds + log2(2 * n2)))

print("3. proofs/glaze-quantum.md")
c65, c87 = log2(comb(256, 49)) + 49, log2(comb(256, 60)) + 60
check(round(c65) == 225 and round(c65 - 64) == 161 and c87 > 227.2, "challenges: 2^%.1f on ML-DSA-65, so 2^%.1f queries at D = 2^64; 2^%.1f on ML-DSA-87" % (c65, c65 - 64, c87))
g = runpy.run_path(str(CALC / "variants" / "glaze_quantum_terms.py"))
terms, sealed, show, two, P = g["terms"], g["sealed"], g["show"], g["two"], mp.mpf(g["P"])
RUNS, QA, RATE = two(64), two(72), mp.mpf("1.03")
ETA = mp.exp(RUNS * two(-75.78))


def whole(q, d, row=(7, 10, 7), level=228, guess=1):
    """The sum of glaze_quantum_terms.py with Q_run 2^-130.7, eta, c_pre and c_mid of Theorem 1 in their places."""
    o = terms(two(q), two(d), row=row, level=level)
    inner = lambda c: (mp.sqrt(o["bind"] + o["deg"] + o["luck"] + c + two(0.49) * o["ext"] ** (2 - 2 / mp.mpf(5975))) + o["ext"]) ** 2
    roots = sum(o[k] for k in ("x32", "salt", "x64", "sr", "new"))
    small = (mp.sqrt(o["all"] - o["col"] - o["cap"]) - roots) ** 2 - RATE * inner(0)
    c = RUNS * (2 * P**-3 + two(-169)) + QA * (P**-4 + row[2] * two(-169.9)) + QA * ((row[1] - row[0] + 1) * two(-165) + two(-192))
    return guess * (o["col"] + o["cap"] + (mp.sqrt(small + RATE * (RUNS * two(-130.7) + ETA * inner(c))) + roots) ** 2) + (o["cap"] if guess > 1 else 0)


both = float(mp.log(RUNS * (two(-130.7) + 2 * P**-3), 2))
check(round(both, 1) == -65.7, "the engine and the check of the link at 2^64 runs: 2^%.2f" % both)
lines2 = ((228, 128, 32), (228, 128, 64), (228, 128, 96), (192, 96, 32), (192, 96, 64), (192, 128, 32))
old, new = [show(terms(two(q), two(d), level=v)["all"]) for v, q, d in lines2], [show(whole(q, d, level=v)) for v, q, d in lines2]
print("   Table 2, column all, as printed | with these terms: %s | %s" % (", ".join(old), ", ".join(new)))
check(new == ["-65.2", old[1], old[2], "-61.2", old[4], old[5]], "the sums at D = 2^32 move to -65.2 and -61.2, and the other four keep their digits")
sets = ((8, 8, 8), (7, 10, 7), (17, 25, 17))
table4 = lambda d, f: [sealed(two(128), two(d), f((7, 10, 7), 1), digest=b) for b in (384, 512)] + [f(r, comb(r[1], r[0] - 1)) for r in sets]
moved = {}
for d in (32, 64, 96):
    a, b = table4(d, lambda r, n: terms(two(128), two(d), row=r, guess=n)["all"]), table4(d, lambda r, n: whole(128, d, row=r, guess=n))
    moved[d] = ([show(x) for x in a], [show(x) for x in b], [float(mp.log(y / x, 2)) for x, y in zip(a, b)])
    print("   Table 4 at D = 2^%d, as printed | with these terms: %s | %s" % (d, ", ".join(moved[d][0]), ", ".join(moved[d][1])))
check(all(round(x, 1) == 2 for x in moved[32][2]) and all(moved[d][0] == moved[d][1] for d in (64, 96)), "Table 4 moves by two bits at D = 2^32 and keeps its digits at 2^64 and 2^96")

print("4. proofs/glaze-renewal.md")
PI = dict(zip((16, 15, 14, 12, 10, 8, 4, 0), (0.9994, 0.5523, 0.3886, 0.2446, 0.1773, 0.1381, 0.0946, 0.0712)))      # Table R1, fives
ws = sorted({float(x) for r in read("variants/renewal_rows.out") for x in re.findall(r"17 of 25, .*h = 5, w = ([\d.]+), ahead", r)})
over = [(w, r, floor(w / p)) for w in ws for r, p in PI.items() if w / p > 65]
check(over == [(6, 0, 84), (8, 4, 84), (8, 0, 112)], "Table R1: factor w, reads and w / pi(r) past 65, on the listed rows of fives: " + "; ".join("%g, %d, %d" % x for x in over))
bits, plus = margin(1, False), 64 * 0.036
check(round(bits, 1) == 6.8 and round(bits / log2(1.02), -1) == 240 and round(plus, 1) == 2.3 and round(2 ** (bits - plus)) == 23 and round(KEY - LEVEL - 0.56 - plus) == 15,
      "section 7, figures: %.1f bits; %.0f births; R_+ %.1f bits; %.1f runs on the term of Lemma A3; 2^%.1f on the key at the loss 0.56 of section 8" % (bits, bits / log2(1.02), plus, 2 ** (bits - plus), KEY - LEVEL - 0.56 - plus))
kem = (log2(2**10 * 25 * 2**10), log2(65 * 25 * 25 * 2**20))
check([round(x) for x in kem] == [25, 35] and up(log2(comb(25, 2))) == 8.3 and 256 - 238 == 18, "section 7, margins: ML-KEM-1024 %.1f and %.1f bits; pair keys %.2f; strings of a deal %d" % (*kem, log2(comb(25, 2)), 256 - 238))
check([gates("| " + x + " |", 4) for x in ("ML-KEM-1024", "ML-DSA-87", "a 256-bit key")] == [58.6, 63.2, 70.2], "the reserves in gates are 58.6, 63.2 and 70.2")
CT, SIG, N, T = 1568, 4627, 25, 17      # bytes of an ML-KEM-1024 ciphertext and of an ML-DSA-87 signature
sent = N - (T - 1)      # places that do not derive from a dealer
parcel, place = (lambda share: N * CT + sent * share + N * 64 + SIG), (lambda share, dealers=T: dealers * (CT + N * 64 + SIG) + sent * share)
tied, plain, pair = 15 * 736, 7 * 640, 9 * 736
got = (parcel(tied), parcel(plain), place(tied), place(plain), 64 + (N - T) * 736 + 64 + (N - 1) * 32 + pair, N * pair, N + T + N - T + 1, (N + T + N - T + 1) * SIG)
check(got == (144787, 85747, 231875, 172835, 13408, 165600, 51, 235977), "section 10, bytes: parcel %d (%d); at a new place %d (%d); rounds 4 to 6 %d; round 7 %d; a trigger of %d signatures %d" % got)
run = "a parcel %d; parcels at one place %d at most" % (parcel(plain), place(plain, 19))
check(any(run in x for x in read("variants/renewal_run.out")), "control: the same count gives the line of renewal_run.out for 19 dealers, " + run)
s = log2(comb(N, T))
check(round(s) == 20 and round(s + log2(N * (N - 1)), 1) == 29.3 and round(s + log2(N), 1) == 24.7 and 20 - 43 == -23,
      "section 10, the norm of s_0: sets %.2f bits; ML-KEM-1024 %.1f; ML-DSA-87 %.1f; 2^20 runs 2^%d" % (s, s + log2(N * (N - 1)), s + log2(N), 20 - 43))
print("all checks hold" if not failed else "a check failed")
raise SystemExit(1 if failed else 0)
