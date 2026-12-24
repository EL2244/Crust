"""Figures for proofs/lower-bounds/rounds-factor.md, proofs/second-committees.md and proofs/adaptive-seed.md.

Run: python3 rounds_factor.py

Each line evaluates a formula of the page, gives the values as log2 unless it says otherwise, and tests them against the
figures that the page prints. Inputs are read from the outputs named below or stated beside their source.
"""
import re
import sys
from math import ceil, comb, exp, expm1, floor, log, log1p, log2, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
up = lambda v: ceil(10 * v - 1e-9) / 10
near = lambda v: round(v, 1)
missed = []


def read(name, pattern):
    """The numbers that the groups of a pattern find in a stored output."""
    return [float(v) for v in re.search(pattern, (CALC / name).read_text()).groups()]


def line(text, got, printed):
    good = got == printed
    missed.extend([] if good else [text])
    print("ok  " if good else "FAIL", text + ":", got)


print("1. rounds-factor.md, at ML-DSA-65 and p = 1")
b = log2(comb(256, 49)) + 49  # the challenges of ML-DSA-65, FIPS 204
XS = [2.0 ** (-10 + 11 * i / 2000) for i in range(2001)]


def corners(factor):
    """The largest quotient of the cost that the proof on two lists gives and the bound with this factor on the root."""
    worst, B = 0.0, 2.0 ** b
    for g in (41, 41.9, 60, 100, 150, 190, 250):
        for f in (0, 1, 10, 37, 100, 200):
            r = min(2.0 ** f, floor(2.0 ** (g - 40)))
            if 2.0 ** g / r <= B / 2 ** 41:
                a = -expm1(r * log1p(-2.0 ** -g))
                for x in XS[::100]:
                    m, n = ceil(sqrt(x * B / a)), ceil(1.01 * x / a) + 1
                    star = 1.001 / B / (1 - m * 1.001 / B)
                    chance = 0.999 / B / star * exp(-m * star) * -expm1(-a * m * m * star)
                    worst = max(worst, (2 * m + n * r) / chance * 0.996 * -expm1(-x) / (factor * sqrt(x * B / r * 2.0 ** g) + 1.011 * x * 2.0 ** g))
    return worst


table_c, = read("bounds/rounds-factor.out", r"ML-DSA-65 \[.*, ([\d.]+), [\d.]+\]")  # the entry at F = 2^45
line("two lists, the bound with 2.002 holds at corners of the range; control, with 1.9", [corners(2.002) < 1, corners(1.9) < 1], [True, False])
line("two lists, the exponent of Chernoff's bound is over 14,000", (1.01 / 1.0011 - 1) ** 2 / 3 * 1.0011 * 2 ** 30 > 14000, True)
by_h = lambda g: log2(1.006 * 2.0 ** (192 - g) + 400 * log(2.0 ** 1000)) - b
by_rho = lambda g: log2(5.61) - g
both = lambda g: log2(2.0 ** -207 + 2.0 ** by_rho(g))
most = (192 * log(2) + 2.0 ** (36 + 192 - b)) / (36 * log(2))
line("a field of any size, mean of the largest count, not a log; under 5.6, and under 5.61 times 1.001", [round(most, 2), most < 5.6, 1.001 * 5.6 < 5.61], [5.59, True, True])
line("  chance over q at 194.5 bits, last call of h and of rho; under -207 and -192.01",
     [round(by_h(194.5), 2), round(by_rho(194.5), 3), by_h(194.5) < -207, by_rho(194.5) < -192.01], [-207.26, -192.012, True, True])
line("  both cases stay under -192 at 194.5 bits; control, at 194.4", [both(194.5) < -192, both(194.4) < -192], [True, False])
line("  least whole log2 F with 158.7 + log2 F over 194.5; bits above Table C at 2^45", [floor(194.5 - 158.7) + 1, near(194.5 - table_c)], [36, 2.7])

print("2. second-committees.md")
base = read("security/adaptive-graupel-keys.out", r"few queries, part \(a\): \S+ 2\^(-[\d.]+), 2\^(-[\d.]+)")
one = [log2(sum(comb(n, j) for j in range(t))) for t, n in ((17, 25), (67, 100))]
first = log2(sum(comb(2 ** 22, j) for j in range(6 + 2)))
line("Theorem 5.2, one source at 17 of 25 and 67 of 100, the bound of Theorem B(a), to a tenth and whole",
     [[near(v + w), round(v + w)] for v, w in zip(base, one)], [[-99.8, -100], [-22.8, -23]])
line("  e = 2^22, u = 6: the first count; the bound with five sources at 17 of 25 and with two at 67 of 100",
     [near(first), near(base[0] + min(first, 5 * one[0])), near(base[1] + min(first, 2 * one[1]))], [141.7, -0.1, 18.9])
slots, = read("security/second-committees-sealed-moulin.out", r"slots (\d+)")
reserve, = read("margins/tables.out", r"ML-KEM-1024 \| \S+ \| \S+ \| \+([\d.]+)")
line("caps at birth, n 2^-174 + n^2 2^-257 of resets-moulin-majority.md at n = 2^93; the slots pass the reserve in gates",
     [near(log2(2.0 ** (slots - 174) + 2.0 ** (2 * slots - 257))), slots, reserve, slots > reserve], [-71.0, 93, 58.6, True])
search, = read("security/second-committees-nunatak.out", r"D = 2\^64: .*search on challenges (-[\d.]+)")
line("Pingo, the search among challenges times R = 2^20 and R = floor(25 * 2^20 / 17) of Theorem 9.1 (c)",
     [up(search + log2(r)) for r in (2 ** 20, 25 * 2 ** 20 // 17)], [-13.0, -12.4])
line("Nunatak, the same search times 2^22 and 2^24", [search + 22, search + 24], [-11.0, -9.0])

c_d, = read("security/adaptive-quantum-kem.out", r"\n +64 +\d+ +[\d.]+ +([\d.]+)")
plain = lambda nct, adv: 1 + (64 + nct + adv) / 2  # 2 sqrt(D N_ct Adv) at D = 2^64
weak = lambda nct, adv: log2(2 * c_d) + (nct + adv) / 2  # 2 c_D sqrt(N_ct Adv)
void = lambda term, nct: -2 * term(nct, 0)
counts = [20 + log2(99 * 100 + 100 * v) for v in (100, 1024)]  # as in security/second-committees-varve.py
line("Varve, one committee and 1,024 keys at Adv = Q^2 2^-256: the term, with weak tests, and where the first form is void",
     [[up(plain(n, -128)), up(weak(n, -128)), up(void(plain, n))] for n in counts], [[-13.8, -41.4, -100.2], [-12.6, -40.1, -102.7]])

print("3. adaptive-seed.md, section 2, 100 validators and 2^20 epochs; seeds alone, then with f + 1 batches")
forms = [(20 + log2(d * 100 * 100 + 100 * 100), 20 + log2(s)) for d, s in ((1, 3), (69, 37))]  # as in security/adaptive-seed-numbers.py
terms = lambda q, d: [[up(1 + (d + n + 2 + q - 256) / 2), up(log2(9) + (d + q + s - 256) / 2), up(2 + (d + q - 21 * log2(3329)) / 2)] for n, s in forms]
stored = [read("security/adaptive-seed-numbers.out", t + r".*shared keys (\S+) ; uniform keys (\S+) ; seed call (\S+)") for t in ("seeds alone", "1 batches")]
line("shared keys, uniform keys and seed call at Q = D = 2^64, as in security/adaptive-seed-numbers.out", terms(64, 64), stored)
line("the same at Q = 2^128, D = 2^64", terms(128, 64), [[-12.8, -18.0, -24.8], [-10.2, -16.2, -24.8]])
line("log2 Q = log2 D at which the first reaches 1, to a tenth and whole", [[near((252 - n) / 2), round((252 - n) / 2)] for n, _ in forms], [[108.9, 109], [106.3, 106]])
find = lambda nct: 3 + (128 + nct - 256) / 2  # 8 sqrt(D N_ct Q 2^-256)
line("N_ct; the term at Adv = Q^2 2^-256, with weak tests, their search term; where the two forms are void",
     [[near(n), up(plain(n, -128)), up(weak(n, -128)), up(find(n)), ceil(void(plain, n)), ceil(void(weak, n))] for n, _ in forms],
     [[34.3, -13.8, -41.4, -43.8, -100, -45], [39.4, -11.2, -38.8, -41.2, -105, -50]])
dec = -174.8  # the failure rate of ML-KEM-1024, FIPS 203, Table 1
root = lambda adv: 1 + (64 + log2(2.0 ** adv + 2.0 ** dec)) / 2  # 2 sqrt(D eps_R)
rest = lambda adv: log2(2.0 ** weak(forms[1][0], adv) + 2.0 ** find(forms[1][0]))
line("the root in eps_R from eps_dec alone and at Q^2 2^-256; where it is void", [near(root(-999)), near(root(-128)), near(-2 * root(0))], [-54.4, -31.0, -66.0])
line("least whole log2 Adv from which this root passes the sum of both terms of weak tests, with batches",
     min(a for a in range(-256, 1) if all(root(z) > rest(z) for z in range(a, 1))), -148)
step = log2(2 * (2 * 2.0 ** 64 + 2.0 ** 32) ** 2 * 2.0 ** -256 + 2.0 ** (80 - 257))  # at n = 2^64 and Q_v = 2^40
line("Lemma E' of resets-lift-short-keys.md for one key, and over 100 * 2^20 keys to a tenth and whole",
     [near(step), near(step + 20 + log2(100)), ceil(step + 20 + log2(100))], [-125.0, -98.4, -98])
sys.exit(1 if missed else 0)
