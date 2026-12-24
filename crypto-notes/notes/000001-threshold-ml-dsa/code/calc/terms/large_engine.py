"""Small terms and counts for large groups, late committees and shown responses (proofs/large-engine-as-specified.md,
large-lines.md, large-others-adaptive.md, adaptive-late-committees.md, late-key-generation.md, lower-bounds/leak.md).

Run: python3 large_engine.py

No attack is priced here. Reserves, the points of the close-estimate curve and the counts of attempts are read from stored outputs.
"""
import re
import sys
from fractions import Fraction as Fr
from math import log, log2, prod, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def read(name, pattern):
    """The groups of the first match of a pattern in a stored output."""
    return re.search(pattern, (CALC / name).read_text()).groups()


def lg(x):
    return log2(x.numerator) - log2(x.denominator) if isinstance(x, Fr) else log2(x)


def runs(numbers):
    """Ascending integers as intervals."""
    out = []
    for m in numbers:
        if out and out[-1][1] == m - 1:
            out[-1][1] = m
        else:
            out.append([m, m])
    return [tuple(r) for r in out]


def gates(row):
    """The reserve in gates of a row of margins/tables.out."""
    return float(read("margins/tables.out", r"\| " + row + r" \| \S+ \| \S+ \| \+(\S+) \|")[0])


print("1. large-engine-as-specified.md, sizes after Theorem 1 (log2)")
q, two = 8380417, Fr(2)
Qh, Nb, Qt = two**128, two**64, two**80
sigma = 3 * two**-256 + Fr(1, q**11)
rest = 5 * Qh**2 * two**-512 + (6 * Qh + Qt) * two**-256 + Qh * (14 * sigma + two**-251) + 4 * Nb * sigma
check(f"14 sigma {lg(14 * sigma):.2f} and all terms but the last {lg(rest):.2f}; printed under -248.7 and -120.4",
      lg(14 * sigma) < -248.7 and lg(rest) < -120.4)
kem = [lg(n * (n - 1) * Qh * two**-256) for n in (25, 200)]
check(f"N(N - 1) terms of 2^-128 at R = 1: {kem[0]:.2f}, {kem[1]:.2f}; printed -118.8, -112.7, above the other terms",
      [round(x, 1) for x in kem] == [-118.8, -112.7] and min(kem) > lg(rest))
keys = [lg(3 * n * Nb) for n in (25, 200)]
check(f"keys of batches 3 N N_b: {keys[0]:.2f}, {keys[1]:.2f}, their terms {keys[0] - 128:.2f}, {keys[1] - 128:.2f}; printed 70.2, 73.2, -57.8, -54.8",
      [round(x, 1) for x in keys + [k - 128 for k in keys]] == [70.2, 73.2, -57.8, -54.8])
r256 = gates("a 256-bit key")
check(f"less the reserve {r256} of a 256-bit key: {keys[0] - r256:.1f}, {keys[1] - r256:.1f}; printed as used up and passed by 3",
      r256 == 70.2 and [round(k - r256, 1) for k in keys] == [0.0, 3.0])

print("2. large-lines.md, section 3 and limit 2: groups of M holders at f = floor((M - 1)/3)")
# A code is (cheaters borne, dealers, numbers, additions, weight), from Table 1 and section 1 of the page.
table = {8: (8, 25, 2, 4, 9), 9: (9, 25, 2, 5, 17), 10: (10, 25, 2, 5, 17), 11: (11, 25, 3, 5, 17), 11.5: (11, 32, 2, 5, 17),
         13: (13, 32, 3, 5, 17), 16: (16, 48, 2, 6, 33), 23: (23, 64, 3, 6, 33), 33: (33, 97, 4, 7, 49)}
fewer = [(11, 27, 2, 5, 17), (16, 44, 2, 6, 33), (21, 52, 3, 6, 33)]
inner = (11, 25, 2, 5, 17)
ones2, ones3, four = (1, 2, 2, 1, 2), (2, 3, 3, 2, 3), (2, 4, 2, 2, 3)


def product(a, b):
    """Lemma 2 and the counts below it."""
    return ((a[0] + 1) * (b[0] + 1) - 1, a[1] * b[1], a[2] * b[2], b[2] * a[3] + b[3], a[4] * b[4])


def fit(codes, lo, hi):
    return [m for m in range(lo, hi + 1) if any(c[1] <= m and c[0] >= (m - 1) // 3 for c in codes)]


products = [product(ones2, table[8]), product(ones2, table[10]), product(ones2, table[16]), product(four, inner)]
check(f"control, the printed products: {products}", products == [(17, 50, 4, 6, 18), (21, 50, 4, 7, 34), (33, 96, 4, 8, 66), (35, 100, 4, 9, 51)])
check(f"they fit {runs(fit(products, 1, 200))}; printed none of 67 to 95", runs(fit(products, 1, 200)) == [(50, 66), (96, 108)])
more = [(p[2] - t[2], p[3] - t[3]) for p, t in ((products[1], table[23]), (products[2], table[33]), (products[3], table[33]))]
check(f"more numbers and additions than Table 1, at 64, 100 and 100: {more}", more == [(1, 1), (0, 1), (0, 2)])
short = list(table.values()) + fewer
gaps = [runs(sorted(set(range(25, 103)) - set(fit(c, 25, 102)))) for c in (short + [inner] + products, short)]
check(f"groups of 25 to 102 with no code: {gaps[0]}, and with no product {gaps[1]}; printed 43 and 73 to 95, or to 96",
      gaps == [[(43, 43), (73, 95)], [(43, 43), (73, 96)]])
check(f"f at 73, 95 and 96: {[(m - 1) // 3 for m in (73, 95, 96)]}; printed 24 to 31", [(m - 1) // 3 for m in (73, 95, 96)] == [24, 31, 31])
new = [product(ones2, table[13]), product(ones3, table[10])]
check(f"two further products {new} fit {runs(fit(new[:1], 1, 200))} and {runs(fit(new[1:], 1, 200))}, which hold 73 to 95",
      new == [(27, 64, 6, 8, 34), (32, 75, 6, 9, 51)] and set(range(73, 96)) <= set(fit(new, 1, 200)))

print("3. large-others-adaptive.md, sizes after Theorem 8 and limits (log2)")
tries = log2(100 * 5.14) + 64  # 5.14 attempts for a signature and a pass rate under 0.196 (yedoma.md)
check(f"simulated attempts among 100: {tries:.2f}, signatures {tries + log2(0.196):.2f}, places {100 * 99}; printed 73, 70.7, 9,900",
      (round(tries, 1), round(tries + log2(0.196), 1)) == (73.0, 70.7))
guess = float(read("variants/large_others_costs.out", r"Yedoma 100: (\S+);")[0])
check(f"the guess {guess} on 2^67 own keys at 2^-128 each: {guess + 67 - 128:+.1f}; printed void", guess + 67 - 128 > 0)

print("4. adaptive-late-committees.md, Theorem 3, and late-key-generation.md, section 1 (log2)")
run = two**64
small = [lg(n * (255 * run + n) * two**-256 + two**-183) for n in (two**38, two**72)]
check(f"the small term at 2^38 and 2^72 keys and ciphertexts: {small[0]:.3f}, {small[1]:.3f}; printed -146, -111",
      [round(x, 1) for x in small] == [-146.0, -111.0] and small[0] < -146 and small[1] < -111)
rate, rkem = float(read("security/adaptive-late-committees.out", r"failures at 2\^(\S+) ")[0]), gates("ML-KEM-1024")
check(f"2^72 slots: failures {72 + rate:.1f}, and {72 - rkem:.1f} past the reserve {rkem}; printed -102.8, 13.4",
      (round(72 + rate, 1), round(72 - rkem, 1)) == (-102.8, 13.4) and 72 + rate > small[1])
nct = 255 * run
ch = lg(255 * run * nct * two**-256 + (nct**2 + two**144) * two**-257 + two**-182)
check(f"eps_ch at 2^64 runs and 2^72 keys: {ch:.3f}; printed under -111", ch < -111)
caps = [float(x) for row in re.findall(r"cap on parts (\S+), cap on ciphertexts (\S+)", (CALC / "security/adaptive-late-committees.out").read_text()) for x in row]
check(f"the least of the {len(caps)} entries in the last two columns of Table 1 is {min(caps)}, above 38", len(caps) == 8 and min(caps) > 38)

print("5. lower-bounds/leak.md")
TAU, ETA, BETA, G1, L = 49, 4, 196, 2**19, 5
miss = Fr(max(sum(k + 1 for k in range(BETA + s + 1)) + sum(k + 1 for k in range(BETA - s + 1)) for s in range(BETA + 1)), (G1 + 1) ** 2)
check(f"two uniform pieces of size gamma1/2, worst shift: a coefficient {float(miss):.3e} (2 beta^2/gamma1^2 = {2 * BETA**2 / G1**2:.3e}),"
      f" an attempt {float(256 * L * miss):.2e}; printed under 0.04%", 256 * L * miss < Fr(4, 10000) and abs(miss * G1**2 / (2 * BETA**2) - 1) < 0.01)
adds = log2(256 * L * TAU)
stock, clip = (float(read("bounds/leak.out", p)[0]) for p in (r"stock uniform nonce: 2\^(\S+),", r"clipped: 2\^(\S+) /"))
work = (adds, adds + stock, adds + log2(2 * ETA) + clip)
check(f"additions {work[0]:.2f} an attempt and {work[1]:.2f} in all, clips {work[2]:.2f}, least log2 g {(clip - 64) / 2:.2f}; printed 15.9, 52.8, 57.4, -12.7",
      [round(x, 1) for x in work] == [15.9, 52.8, 57.4] and -12.8 < (clip - 64) / 2 <= -12.7)
curve = [(log(float(a)), log(float(b))) for a, b in re.findall(r"\((\S+), (\S+)\)", read("bounds/leak.out", r"\(r2, r1\): (.*)")[0])]


def attempts(v1, v2):
    """Estimate 5 on a cubic, in logarithms, through the four stored points of the curve that are nearest to the ray."""
    t = log(v1 / v2) / 2
    near = sorted(curve, key=lambda p: abs(p[1] - p[0] - t))[:4]
    x = sum(a * prod((t - d + c) / (b - a - d + c) for c, d in near if c != a) for a, b in near)
    return log2(4 / 3 * v2 / TAU) - 2 * x / log(2)


c1, c2 = 2 * TAU * ETA**2, 2 * TAU * (ETA + 2**12) ** 2
rows = [(124000**2, 10500**2), (124000**2, 24500**2), (124000**2 / 17, 24500**2 / 17)]
old = [attempts(a + c1, b + c1) for a, b in rows] + [attempts(124000**2 / t + c1, 261888**2 / 3 + c2) for t in (1, 17)]
stored = [float(read("bounds/leak.out", p + r": 2\^(\S+) at")[0]) for p in
          ("open, 124,000 and 10,500", "open, 124,000 and 24,500", "first pair, 16 insiders of 17", "124,000 and uniform low bits", "hidden, 16 insiders of 17")]
check("control, the cubic returns the five counts of leak.out within 0.03: " + ", ".join(f"{x:.2f}" for x in old),
      all(abs(x - y) < 0.03 for x, y in zip(old, stored)))
now = [attempts(a + c1, b + c2) for a, b in rows]
check(f"t0 not public: the term {c2:.3e} against {24500**2:.3e}, counts " + ", ".join(f"{x:.2f}" for x in now) + "; printed 1.65e9, 6.0e8, 24.0, 24.3, 22.3",
      (f"{c2:.2e}", f"{24500**2:.1e}") == ("1.65e+09", "6.0e+08") and [round(x, 1) for x in now] == [24.0, 24.3, 22.3])
t = 1 - 1 / 1.01  # the lower tail of a sum of Q terms with mean tau and mean square 2 tau^2 is exp(-t^2 Q/4)
tail = log2(128) - 2**19 / 41000 / log(2)
check(f"kappa within 1%: 4/t^2 = {4 / t**2:.0f}, and 2^{tail:.1f} at Q = 2^19; printed 41,000 and under 2^-11", 4 / t**2 <= 41000 and tail < -11)
stray = [2.0**-a + sqrt(2.0 ** (k - a)) for k, a in ((30, 33), (39, 42))]
check(f"Adv + sqrt(Q Adv) after Theorem 6: {stray[0]:.3f}, {stray[1]:.3f}; printed under 1/2", max(stray) < 0.5)
nu2 = BETA**2 * 256 * L / 124000**2
eps = 1 - (log(3) - 1.5 * nu2) ** 2 / (2 * nu2) / log(2)
spent = [35 + 2 * log2(3) + s * nu2 / log(2) for s in (-1, 1)]
check(f"Corollary 9 at M = 3: nu^2 {nu2:.4f}, epsilon 2^{eps:.0f}, tokens 2^{spent[0]:.2f} to 2^{spent[1]:.2f}; printed at most 0.0033 and 38.2",
      nu2 <= 0.0033 and eps < -100 and [round(x, 1) for x in spent] == [38.2, 38.2])

sys.exit(1 if failed else 0)
