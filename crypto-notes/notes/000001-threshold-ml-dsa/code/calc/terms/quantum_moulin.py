#!/usr/bin/env python3
"""Terms quoted in the text beside the quantum tables of unaided Moulin, the compiler, range keys and Varve.

Run: python3 quantum_moulin.py

Chances and counts are base-2 logarithms. Inputs come from the stored outputs that each part names, or from the page.
Each line checks a figure that the page prints or that one of its comparisons rests on. The script ends with an error if one is not met.
"""
import re
import sys
from math import comb, exp, log2, pi
from pathlib import Path

CALC, bad = Path(__file__).resolve().parents[1], 0
read = lambda name: (CALC / name).read_text().splitlines()
field = lambda line, key: float(re.search(re.escape(key) + r" \+?(-?[\d.]+)", line).group(1))


def lsum(*xs):
    top = max(xs)
    return top + log2(sum(2.0 ** (x - top) for x in xs))


def show(label, got, printed, digits=1):
    global bad
    got, printed = ([x] if isinstance(x, (int, float)) else list(x) for x in (got, printed))
    ok = [round(x, digits) for x in got] == printed
    bad += not ok
    print("ok  " if ok else "FAIL", label + ":", ", ".join(f"{x:.{digits}f}" for x in got))


def holds(label, ok):
    global bad
    bad += not ok
    print("ok  " if ok else "FAIL", label)


def root(f, lo, hi):
    """The point at which the rising function f passes 0."""
    for _ in range(80):
        lo, hi = ((lo + hi) / 2, hi) if f((lo + hi) / 2) < 0 else (lo, (lo + hi) / 2)
    return hi


print("proofs/adaptive-quantum-moulin-unaided.md; Table 2 from security/adaptive-quantum-moulin-unaided.out")
out = read("security/adaptive-quantum-moulin-unaided.out")
pick = lambda name, d, key: next(x for x in out if x.startswith(name) and f"D=2^{d}:" in x and key in x)
table = []
for name, d in (("17 of 25, 2^15", 30), ("17 of 25, 2^15", 54), ("128 parties", 30), ("128 parties", 64), ("the same, n_K", 64)):
    line = pick(name, d, "void from")
    first, second = map(float, re.findall(r"void from ([\d.]+)", line))
    table.append(dict(d=d, nk=field(line, "n_K"), queries=field(line, "queries"), first=first, second=second, kem=field(line, "static")))

pad = lambda q, d, n: 2 * (log2(2 * pi) + (log2(3) + lsum(q, n) - 512) / 2 + lsum((d + q) / 2, n))   # x_pad squared
show("section 1, n at which x_pad squared passes 1 with no query in superposition", root(lambda n: pad(-999, 0, n), 8, 240), 168.4)
show("section 1, x_pad squared at Q = 2^180, D = 2^30, n = 2^82", pad(180, 30, 82), -115, 0)
challenges = log2(comb(256, 49)) + 49
show("section 2, challenges of ML-DSA-65", challenges, 225.3)
show("section 2, DQ/2^225 at Q = 2^128 and D = 2^30, 2^54, 2^64", [d + 128 - 225 for d in (30, 54, 64)], [-67, -43, -33], 0)
show("section 2, Q at which it passes 1", [225 - d for d in (30, 54, 64)], [195, 171, 161], 0)
for text, c in (("DQ/2^225", 225), ("4DQ/2^225.3", challenges - 2)):
    lead = [r["d"] + 128 - c > r["queries"] and c - r["d"] < r["first"] for r in table]
    holds(f"section 2, {text} lies over all terms in queries and voids the bound first in rows 1 to 4, and not in row 5", lead == [True] * 4 + [False])
    holds(f"section 2, the second void from comes before {text} passes 1 in all five rows", all(r["second"] < c - r["d"] for r in table))
reserve = next(x for x in read("margins/tables.out") if x.startswith("| ML-KEM-1024 |")).split("|")
loss = [pick("128 parties", d, "keys") for d in (30, 54)]
show("section 2, 128 parties, bits lost on ML-KEM-1024 at both depths", [field(x, "ML-KEM") for x in loss], [44.8, 46.4])
show("section 2, bits lost on a key, log2(4 n_K), with the cap and with none", [field(loss[0], "keys"), 2 + table[4]["nk"]], [26, 40], 0)
show("section 2, the ML-KEM term over its reserve at depth 2^64 (margins/tables.out)", field(loss[1], "ML-KEM") - float(reserve[6]), 15, 0)
use = lambda r, n=82: 2 * lsum(1 + (r["nk"] + r["d"] + 128 - 256) / 2, (n + r["nk"] - 256) / 2)     # the rule Never shown, one use
show("section 8, five times one use of PRF, first and last row", [log2(5) + use(r) for r in (table[0], table[4])], [-76.7, -21.7])
show("section 8, 20 n_K u, first and last row", [log2(20) + r["nk"] + r["d"] - 128 for r in (table[0], table[4])], [-76.7, -21.7])
show("section 8, Kem in these rows", [table[0]["kem"], table[4]["kem"]], [-70.1, -24.0])

print("\nsecurity/randomness.md")
m, sig = 17, 3309                                                   # a signature of ML-DSA-65 has 3,309 bytes (FIPS 204, Table 2)
show("echoes at m = h = 17, bytes up and down with signatures, then with tags", [sig, (m - 1) * sig, 32 * (m - 1), 32], [3309, 52944, 512, 32], 0)
places = log2(17 * 16 * 3652)                                       # ten years of daily periods
show("Theorem 9, n_ct and n_ct delta at delta = 2^-174.8", [places, places - 174.8], [19.9, -154.9])
factor = sum(r ** (-1 / 3) for r in range(1, 257))
show("binding factors, sum of r^(-1/3) up to 256", factor, 59.6)
least = lambda size, first: next(k for k in range(2, 99) if first + (k - 1) / 3 * log2(size) >= 128)
show("binding factors, least K for 2^128 calls at weight 49 and with monomials", [least(7681, log2(factor)), least(512, 0)], [30, 44], 0)
show("the same with two calls a step", [least(7681, log2(factor) + 1), least(512, 1)], [30, 44], 0)
digests = lambda d, q, Q: 2 + 2 * lsum(1 + (1 + d + q) / 2, (1 + Q) / 2) + lsum(q, 1 + Q) - 384    # the term of e for equal digests
upper = lambda d, q, Q: 4 + lsum(2 + d + q, Q) + lsum(q, 1 + Q) - 384
key = lambda d, q, Q, bits: lsum(2 + d + q, Q) - bits               # key search and Q guesses, the least value of c = mQ
grid = [(d, q, Q) for q in range(0, 200, 4) for d in range(0, min(q, 96) + 1, 4) for Q in range(0, 200, 4)]
holds("seeds at 192 bits, the term is at most 16(4Dq + Q)(q + 2Q)/2^384 on a grid", all(digests(*g) <= upper(*g) + 1e-9 for g in grid))
holds("control, with 8 in place of 16 it is not", not all(digests(*g) <= upper(*g) - 1 for g in grid))
for bits, limit in ((192, 188), (256, 124)):
    meets = all(digests(*g) <= key(*g, bits) + 1e-9 for g in grid if lsum(g[1], 1 + g[2]) <= 380 - bits)
    holds(f"seeds at 192 bits, the term meets {bits} bits while q + 2Q is at most 2^{limit}", meets and 380 - bits == limit)
show("seeds at 192 bits, Dq at which 4Dq/2^192 is 1, and q + 2Q there at D = 8, Q = 2^186", [192 - 2, lsum(190 - 3, 187)], [190, 188], 0)
show("seeds at 192 bits, q at which the term passes 4Dq/2^256 with few honest calls", root(lambda q: digests(64, q, 0) - (66 + q - 256), 64, 200), 125, 0)
q = root(lambda q: digests(64, q, 64), 64, 200)
show("seeds at 192 bits, q at which the term reaches 1 at D = 2^64, and 4Dq/2^256 there", [q, 66 + q - 256], [157.5, -32.5])

print("\nproofs/resets-range-keys.md and proofs/range-keys.md; 26 parties, 2^20 sessions, Q_h = 2^128, Q_r = 2^64")
N, U, qh, qr = log2(26), 20, 128, 64
J = N + U
lemma_e, draws = J + qh - 254, lambda nd: log2(3) + nd + qh - 256
small = lambda nd: lsum(lsum(log2(3) + nd, 0) + qh - 256, N + qr - 256, J + N + nd - 174, U + 1 + nd + qh - 17 * log2(8380417))
show("Theorem 1, J and the term of Lemma E", [J, lemma_e], [24.7, -101.3])
show("Theorem 1, small terms at n_d = 1 and 2^10, as in security/resets-range-keys.out", [small(0), small(10)], [-126.0, -116.4])
show("Theorem 1, n_d at which 3 n_d Q_h 2^-256 passes the term of Lemma E", root(lambda nd: draws(nd) - lemma_e, 0, 64), 25.1)
show("Theorem 1, this term at n_d = 2^64; J N n_d at 2^64 and at 1", [draws(64), J + N + 64, J + N], [-62.4, 93.4, 29.4])
show("range keys, small terms with Lemma E at n_d = 2^22", lsum(small(22), lemma_e), -101, 0)
counts = [field(x, "N_ct") for x in read("security/resets-varve-quantum.out")[1:4]]
show("Theorem 2, N_ct from security/resets-varve-quantum.out", counts, [34.3, 44.3, 53.3])
show("Theorem 2, N_ct Q_h 2^-256", [c + qh - 256 for c in counts], [-93.7, -83.7, -74.7])
others = [lsum(log2(100) + 2 * qh - 383, 2 * (log2(100) + 20 + s) - 256, qh + lsum(1 + s, 1) - 256, c - 174.8, qh - 306, qh - 21 * log2(3329)) for c, s in zip(counts, (0, 0, 10))]
show("Theorem 2, Collide, Guess, Fail, Split and a false fit of proofs/varve.md together, at 1, 1 and 2^10 seeds a party and epoch", others, [-117.5, -117.5, -116.2])
holds("Theorem 2, the term of Hit is the largest", all(c + qh - 256 > o for c, o in zip(counts, others)))

print("\nsecurity/recursion.md; rate 1/(16W)")
salt = next(x for x in read("security/recursion-salt.out") if x.startswith("  W = 4032")).split("rate 1/(16 W): ")[1].split(", ")
show("factor on the game over W, 16 e^(1/16), and by security/recursion-salt.out at W = 4,032", [16 * exp(1 / 16), 2 ** float(salt[0]) / 4032], [17, 17], 0)
show("bits lost on the forgers, and by the same output", [log2(exp(1 / 16)), float(salt[1])], [0.09, 0.09], 2)
sys.exit(1 if bad else 0)
