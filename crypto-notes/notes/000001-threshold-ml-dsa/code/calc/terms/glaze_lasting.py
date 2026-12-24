#!/usr/bin/env python3
"""Single figures of the proofs on a lasting engine key: proofs/glaze-lasting-adaptive.md, -bound.md, -levers.md, -marks.md, -pool.md and -pool-setup.md.
Run: python3 glaze_lasting.py   (from code/calc/terms; standard library only; under a second)

Prices in gates are read from ../margins/tables.out; losses, online errors and the plateau of the pick loops from ../variants/glaze_lasting_bound.out
and glaze_lasting_adaptive.out; rows from glaze_lasting_adaptive.py. No instance is priced here. Logarithms are base 2, and a hash call takes 2^18 gates.
"""
import ast
import re
import sys
from math import ceil, comb, erfc, log, log2, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
read = lambda name: (CALC / name).read_text()
missed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    missed.extend([] if ok else [text])


up = lambda x, k=1: ceil(x * 10**k - 1e-9) / 10**k
lsum = lambda *x: max(x) + log2(sum(2.0 ** (y - max(x)) for y in x))
cells = [[c.strip() for c in line.split("|")] for line in read("margins/tables.out").splitlines() if line.startswith("|")]
gates = lambda name: next(float(c[7 if name.startswith("ML-") else 6]) for c in cells if c[1].rstrip("†§") == name and len(c) == 10)  # tables Standards and Instances

print("1. glaze-lasting-adaptive.md, Proposition 4 with r unopened members: row | first part at r = 1, 2, 3, 4 | at r = 2: second part; v; tails over members and pairs")
source = read("variants/glaze_lasting_adaptive.py")
literal = lambda name, end: ast.literal_eval(re.search(r"^%s = (.*?%s)$" % (name, end), source, re.S | re.M).group(1))
FULL, q, BALL, REACH, POOLS = literal("FULL", r"\}"), 8380417, 19, 9.51, 40
ROWS = {no: (87, t, n, dev, m1, level[2], [sqrt(n * (a * x * x + 2**-10 + 8 * (n - t + 1) ** 2)) / (n - t + 1) + 8 * n / BALL for x in ((1.0, 0.663) if no == 149 else (0.7, 0.45))])
        for no, t, n, dev, m1, level, a in literal("GROUPS", r"\)\]")}
ROWS[211] = (65, 7, 10, (117500, 27000, 55000), 320, 10, [234.1, 48.0])  # as in part 10 of that script
stored = {int(a): (int(b), int(c)) for a, b, c in re.findall(r"^ok +(\d+) \|[^|]*\|[^|]*\| (\d+); (\d+) \|", read("variants/glaze_lasting_adaptive.out"), re.M)}


def sizes(no, r):
    """The two parts of the kernel vector (Theorem 3 of proofs/glaze-guess.md), the bound on v, the tails, and the bound of MSIS on the first part."""
    fmt, t, n, dev, m1, _, wid = ROWS[no]
    l, k, tau, beta = (5, 6, 49, 196) if fmt == 65 else (7, 8, 60, 120)
    b1, b2, g = REACH * dev[0] / sqrt(t), REACH * max(dev[1:]) / sqrt(t), [BALL * sqrt(tau) * w for w in wid]
    x = (REACH - sqrt(t) / min(dev)) / sqrt(1 + log(2) * m1 * 64 / (3 * 2**22))
    tails = comb(n, t) * POOLS * FULL[no][0] * (t + comb(t, 2)) * 256 * (l + k) * 2.002 * erfc(x / sqrt(2)) / 2
    return (r + sqrt(r)) * b1 + 2 * g[0], (r + sqrt(r)) * b2 + r * ((q - 1) >> 11) + 2 * g[1], sqrt(r) * b1 + g[0], tails, 2 * (2**19 - beta - 1)


for no in ROWS:
    print("      %d | %s | %.0f; %.0f; %.1e" % (no, ", ".join("%.0f" % sizes(no, r)[0] for r in (1, 2, 3, 4)), *sizes(no, 2)[1:4]))
two = [sizes(no, 2) for no in (141, 142, 143, 146, 147, 149)]
check(all(tuple(round(x) for x in sizes(no, 1)[:2]) == stored[no] for no in ROWS), "control: r = 1 gives the parts that glaze_lasting_adaptive.out prints on all nine rows")
check(all(a < 930000 < top and b < 490000 < 4 * ((q - 1) // 32) + 2 and v < (2**20 - 3) / 2 and e < 2e-5 for a, b, v, e, top in two),
      "r = 2 on rows 141 to 143, 146, 147 and 149: parts within 930,000 and 490,000, under the bounds of MSIS; v under p'/2; tails under 2e-5")
over = lambda r: [no for no in ROWS if sizes(no, r)[0] > sizes(no, r)[4]]
check(over(2) == [no for no in ROWS if ROWS[no][1:3] == (7, 10)] and over(3) == over(4) == list(ROWS), "the first part passes its bound at r = 2 on rows %s, and at r = 3 and 4 on all rows" % over(2))

print("2. Fixed work of the reductions, in gates: log2 of the plateau that it adds")
LAST, KEY = gates("Glaze's lasting engine key, late check"), {87: gates("Glaze's narrower key, late form"), 65: gates("Glaze's hidden piece")}
ENGINE = min(gates("Unaided Moulin's " + x) for x in ("engine", "escrow", "trapdoor rows"))
part4 = {(int(a), b, int(c)): [float(x) for x in d] for a, b, c, *d in re.findall(
    r"^ +(\d+), (plain|tossed), (\d+) \| \S+; (\S+) \| (\S+) \|[^|]*\|[^|]*\| (\S+) at \d+ \| (\S+);", read("variants/glaze_lasting_bound.out"), re.M)}
eta = lambda ns: (2.0**-14 + 2.0**-11.78 + 2.0 ** (ns - 13.2) + 2.0**-72) / log(2)  # the constant factor of Theorem 1 of BD at 2^64 runs, in bits
calls = lambda no: 64 + log2(2**28 * (1 + 1 / ROWS[no][5]) + 2**21 + 2**30)  # honest hash calls, as glaze_lasting_bound.py counts them


def plateau(no, ns, work, guess=0.0):
    """MLWE_last, the key, and the sum over all terms of the bound. The three instances of the engine get 2^40 hops each, more than any bound here pays."""
    fmt, t, n = ROWS[no][:3]
    m, loss = n - t + 1, part4[no, "plain", ns][1]
    last, key = work + ns + eta(ns) - LAST, work + loss - KEY[fmt]
    rest = (work + loss - gates("ML-DSA-%d, SelfTargetMSIS" % fmt), work - 18 + loss - (225.35 if fmt == 65 else 257.01), work + 40 + log2(3) - ENGINE, work - 18 + log2(2 * m * m) - 256,
            work + log2(m) - gates("ML-DSA-87, MLWE"), work + log2(m * (m - 1)) - gates("ML-KEM-1024, MLWE"))
    return last + guess, key + guess, lsum(last, key, *rest) + guess


show = lambda x: "MLWE_last %.1f, key %.1f, all %.1f" % x
print("      prices: MLWE_last %.1f, the key of rows 142 and 147 %.1f, the key of row 211 %.1f; next on row 211, SelfTargetMSIS-65, %.1f" % (LAST, KEY[87], KEY[65], gates("ML-DSA-65, SelfTargetMSIS")))
online = [x for (no, *_), v in part4.items() if no in (142, 147, 211) for x in (v[0], v[2])]
check(all((up(calls(no)), up(calls(no) + 18)) == (94.4, 112.4) for no in (142, 147, 211)), "glaze-lasting-bound.md: calls of the honest parties 2^94.4, or 2^112.4 gates; online errors at the caps %.1f to %.1f" % (min(online), max(online)))
for no, want in ((142, (-104, -94)), (147, (-104, -94)), (211, (-91, -91))):
    for ns, w in zip((0, 10), want):
        x, loops = plateau(no, ns, calls(no) + 18), part4[no, "plain", ns][3]
        check(ceil(x[2]) == w and (x[0] > x[1]) == (no != 211) and loops < x[2] < min(online), "row %d, 2^%d stores: %s; pick loops %.1f" % (no, ns, show(x), loops))
g, all25 = log2(comb(25, 16)), calls(142) + log2(25 / 9)
least = min(float(x) for x in re.findall(r"^ +(?:142|147|211), \w+ \| 2\^64 in all, \d+ \|[^|]*\|[^|]*\|[^|]*\| (\S+) \|", read("variants/glaze_lasting_adaptive.out"), re.M))
check(up(all25) == 95.9 and ceil(part4[142, "plain", 0][3] + g) == -89, "glaze-lasting-adaptive.md, row 142 at j = 16: calls of 25 parties 2^%.2f; guess %.2f bits; pick loops %.1f" % (all25, g, part4[142, "plain", 0][3] + g))
for ns, w in ((0, -82), (10, -72)):
    x = plateau(142, ns, all25 + 18, g)
    check(ceil(x[2]) == w and x[0] > x[1] and x[2] < least, "2^%d stores: %s; least online error of Theorem 2 at the caps %.1f" % (ns, show(x), least))
n = 16384  # slots; rows of hints by Table 2 of LP: 48 projections, n products, 3 lanes of 4 digits (main) or 5 lanes for each of 64 groups (late)
draws = [log2((h + 2) * n + 2 * (48 + n + rows)) for h, rows in ((3, 3 * 4), (66, 5 * 64))]
weight, work = log2(50 * 6 * 576**2), [64 + d + log2(52) + 27 for d in draws]
check(draws[0] < 16.9 and draws[1] < 20.2 and 1 / 0.01958 < 52 and weight < 27 and [round(x) for x in work] == [114, 117],
      "glaze-lasting-pool.md: draws 2^%.2f; 2^%.2f in the main; late form, %.1f weights a draw (Lemma 10 of the engine), 2^%.1f gates a weight at 6 a pair of bits, 2^%.1f; 2^%.1f gates" % (*draws, 1 / 0.01958, weight, *work))
x = plateau(142, 0, work[1])[0], plateau(142, 10, work[1])[0], plateau(211, 0, work[1])[1], plateau(211, 10, work[1])[2]
check([round(y) for y in x[:3]] == [-100, -90, -87] and max(x) < min(online), "late form: MLWE_last %.1f, at 2^10 stores %.1f; key of row 211 %.1f; all terms of row 211 at 2^10 stores %.1f" % x)
bits = [10 * 1024 * 160, 32 * 256 * 132]
lost = [log2(1 + b / 2**18) for b in bits]
check([up(log2(b)) for b in bits] == [20.7, 20.1] and [up(y) for y in lost] == [2.9, 2.4], "a vector has 2^%.2f; 2^%.2f bits, and a copy at each call loses %.2f; %.2f bits" % (*map(log2, bits), *lost))

print("3. glaze-lasting-levers.md, a false carry at 2, 3 and 4 signers: class | deviation of masks and products over Q")
Q = 2.0**132 - 10239


def width(m, a):
    """The deviation of Chain(m; a), as lasting_pool_rows.py has it."""
    w = [1, 6]
    while len(w) < m:
        w.append(7 * w[-1] - w[-2])
    return 13.2 * sqrt(sum(x * x for x in w) + a * a)


nz = {"A": (59, 19, 43 << 45), "B": (60, 18, 75 << 42), "C": (60, 18, 99 << 40)}  # Table 2: cut, nz; pm
pm = {"A": (45, 197 << 114), "B": (44, 43 << 116), "C": (44, 33 << 116), "A'": (45, 181 << 114), "B'": (44, 165 << 114), "C'": (44, 1 << 121)}
dev = {c: [sqrt(s * (width(*m) / Q) ** 2 + 512 * s * (s - 1) * ((width(*nz[c[0]][1:]) ** 2 + 4.0 ** nz[c[0]][0] / 12) / Q) ** 2) for s in (2, 3, 4)] for c, m in pm.items()}  # as in _lasting_fit.py
for c, d in dev.items():
    print("      %s | %.4f, %.4f, %.4f" % (c, *d))
cb = [40 + ceil(log2(15 * s + 1)) + (s in (2, 4)) - 43 for s in (2, 3, 4)]
rounding = [s / 2 / 2**b for s, b in zip((2, 3, 4), cb)]
chance = 2.5 * 65536 * erfc((1 / 2 - max(rounding)) * 30 / sqrt(2))
check(max(rounding) == 3 / 16 and max(map(max, dev.values())) < 1 / 30 and chance < 1e-14, "cb = %s, rounding at most %s of Q; over 2.5 x 65,536 coefficients at a deviation of Q/30: %.1e" % (cb, rounding, chance))

print("4. glaze-lasting-marks.md, 17 of 25")
term = lambda lam: log2(9 / 6) + 3 * lam
check(up(term(2 * 55 - 129)) == -56.4 and term(64 + 3 - 128) < -182 and up(term(2 * 48 - 129)) == -98.4 and comb(2 + 9, 9) == 55,
      "m lambda^3 / 6: 2^%.1f at 2^55 writes, 2^%.1f with numbers at 2^64 writes and F_1 = 8; control, 2^-98.4 at 2^48; two losses multiply eps_col by 55" % (term(-19), term(-61)))
phi = lambda F, v: 31 * 16 * log2(1 + (F + 1) / (2**11 - F)) + log2(v) / log2(2**11 / (2 * F + 1))  # log2 phi_F, as glaze_lasting_marks.py has it
first = [[next(F for F in range(512) if phi(F, v) > room) for room in (219.4 - 192.6 - log2(9), 67.2, 131.2)] for v in (9 << 10, 9)]
check(first == [[57, 170, 324], [64, 180, 338]] and up(phi(128, 9 << 10)) == 51.0,
      "least F at which a call on Check passes 2^-192.6, 2^64 runs pass 1, one run passes 1: %s at the cap, %s after one set-up; control, 51.0 bits at F = 128" % tuple(first))

hops = [up(rs + log2(x)) for rs in (0, 10) for x in (5 * 9, 2 * 9 * 9)]
check(hops == [5.5, 7.4, 15.5, 17.4], "5. glaze-lasting-pool-setup.md, m = 9: 5m uses of ring-LWE and 2m^2 of MLWE_38 for a start, in bits, after one start and at 2^10: %s" % hops)
sys.exit(1 if missed else 0)
