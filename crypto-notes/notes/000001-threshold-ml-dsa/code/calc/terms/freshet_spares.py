"""Figures of proofs/freshet-spares.md (section 5), proofs/resets-general.md, security/generator.md and security/generator-lock.md (section 1).

Run: python3 freshet_spares.py
Levels, prices and caps are read from the stored outputs named below. Nothing is priced here.
"""
import re
import sys
from fractions import Fraction as F
from math import ceil, log2, prod
from pathlib import Path

from mpmath import exp, floor, fsum, log, mp, mpf

CALC = Path(__file__).resolve().parent.parent
Q = 8380417
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def stored(name, pattern):
    return [float(x) for x in re.search(pattern, (CALC / name).read_text()).groups()]


print("1. proofs/freshet-spares.md, section 5. Sizes as in code/freshet/src/setting.rs, with 48 spare nonce lots and 15 spare lots for each key")
XY, XS = 48, 15
slots = lambda f: 5 if f >= 4 else 2 if f == 1 else 3
span = lambda f: 1024 if f <= 12 else 512 if f <= 21 else 256


def showings(n, views):
    """Bytes of one showing (specs/freshet-bytes.md, section 6), and the f(N + T) showings of a session."""
    f = (n - 1) // 3
    keys, kept = views // span(f), -(-views * (f + 1) // n)
    size = 48 * (keys * (1 + XS) + kept + XY) + (keys * XS + XY) * (32 + 736 * -(-5 // slots(f)))
    return size, f * (2 * n - f)


def totals(n, views=1024):
    """Row 1 of Table 1, Lambda, and Lambda/m + K, by the formulas of security/freshet-spares.py."""
    f = (n - 1) // 3
    t, kept, m = n - f, -(-views * (f + 1) // n), min(f + 1, max(4, -(-f // 2)))
    my = kept + XY
    gamma = 1 - F(max(my, 1 + XS, n), Q)
    rho = 1 / (gamma * (1 + XS))
    once = f * max(k * prod(1 - k * float(gamma) / (my - j) for j in range(XY)) for k in range(1, kept + 1))
    lam = f * (my / (gamma * XY) - 1)
    return once, float(lam), float(lam / m + f * (f + 1) * rho / (gamma * t * (1 - rho)))


print("   scope of a name, 1,024 views: N | row 1 of Table 1 | Lambda | their ratio | T (Lambda/m + K)")
ratios, term, table = [], {}, []
for n in (4, 10, 25, 37, 100):
    once, lam, retired = totals(n)
    ratios.append(lam / once)
    term[n] = (n - (n - 1) // 3) * retired
    print(f"   {n} | {once:.2f} | {lam:.2f} | {lam / once:.2f} | {term[n]:.1f}")
    row = stored("security/freshet-spares.out", rf"\n{n}: ([\d.]+), [\d.]+ \| (\d+), [\d.]+, ([\d.]+) \| (\d+); (\d+)")
    table.append(row == [ceil(10 * once) / 10, ceil(lam), ceil(10 * retired) / 10, *showings(n, 1024)])
check("control: the formulas return the rows of security/freshet-spares.out", all(table))
check("Lambda is about 2.6 times row 1, so over two sessions of it and under three", all(2.5 < r < 2.7 for r in ratios))
check("T (Lambda/m + K), rounded up: 267 at N = 25 and 1,021 at 100", [ceil(term[25]), ceil(term[100])] == [267, 1021])
apart = {3 * f + 1: (2 * f + 1) - (f + slots(f) - 1) for f in range(1, 43)}
print("   delayed replies, T - e at N = 4, 7, 10, 13, 25, 100:", *(apart[n] for n in (4, 7, 10, 13, 25, 100)))
check("T - e is 2, 5 and 30 at N = 10, 25 and 100, and 1 only at 4, 7 and 13",
      [apart[10], apart[25], apart[100]] == [2, 5, 30] and [n for n in apart if apart[n] == 1] == [4, 7, 13])
check("e + f senders are 2f + 1 or more at each N = 3f + 1 up to 127", all(2 * f + slots(f) - 1 >= 2 * f + 1 for f in range(1, 43)))
full = {n: showings(n, 16 * span((n - 1) // 3)) for n in (25, 100)}
for n, (size, count) in full.items():
    print(f"   communication, 16 full keys at N = {n}: {16 * span((n - 1) // 3):,} views, {count:,} showings of {size:,} B, {size * count / 1e6:,.1f} MB")
check("174 MB at N = 25 and 1.67 GB at 100", round(prod(full[25]) / 1e6) == 174 and round(prod(full[100]) / 1e9, 2) == 1.67)

print("2. proofs/resets-general.md")
bears, = stored("security/adaptive-quantum-kem.out", r"D = 2\^54: .* weak tests ([\d.]+)")
reserves = stored("margins/tables.out", r"ML-KEM-1024 \| \+([\d.]+) \| \+([\d.]+) \| \+([\d.]+) \| \+([\d.]+) \| \+([\d.]+)")
DAYS = 3652
draws, few, many = 2 ** bears / (17 * 16), log2(17 * 16 * DAYS), log2(67 * 66 * DAYS)
places, filled = log2(17 * 16) + 64, log2(16) + 64
print(f"   link keys: the reserve bears 2^{bears} ciphertexts (security/adaptive-quantum-kem.out), {round(draws, -1):,.0f} draws for each of 17 parties, {draws / DAYS:.1f} a day")
print(f"   ten years of daily periods: 2^{few:.2f} among 17, 2^{many:.2f} among 67")
print(f"   R = Q = 2^64: 2^{places:.2f} places, 2^{filled:.0f} filled; reserves of ML-KEM-1024 (margins/tables.out, Core first) {reserves}")
check("about 25,000 draws, seven a day; 2^19.9 and 2^23.9, on both sides of the reserve",
      round(draws, -3) == 25000 and round(draws / DAYS) == 7 and [round(few, 1), round(many, 1)] == [19.9, 23.9] and few < bears < many)
check("2^72.1 is above each reserve, and 2^68 above each but Core", round(places, 1) == 72.1 and places > max(reserves) and max(reserves[1:]) < filled < reserves[0])
count = 2 ** 64 * 16 * 1280
least = next(k for k in range(23, 400) if F(count * Q, 2 ** (k + 2)) < F(1, 2 ** 128))
distance = lambda q, k: sum(abs(F(len(range(x, 2 ** k, q)), 2 ** k) - F(1, q)) for x in range(q)) / 2
print(f"   words modulo q: 2^{log2(1 - Q / 2 ** 23):.2f} of the words of 23 bits are dropped; the sum of q/2^(k+2) over 2^{log2(count):.2f} coefficients is under 2^-128 from k = {least}")
check("one word in 2^10, and k = 228", round(log2(1 - Q / 2 ** 23), 1) == -10 and least == 228)
check("control: the distance is at most q/2^(k+2) for all q to 64 and k to 12, and over half of it for some",
      all(distance(q, k) <= F(q, 2 ** (k + 2)) for q in range(2, 65) for k in range(6, 13)) and distance(11, 12) > F(11, 2 ** 15))

print("3. security/generator.md, the form modulo 769^2 in the measure that doubles each hybrid loss")
STOCK = 202.7  # the level of ML-DSA-65 in gates in that measure: security/margins.md, the linear rule
margins = []
for n in (480, 512):
    gates, = stored("security/generator-prices.out", rf"\| {n} 591361 769 \| [^|]+\| ([\d.]+)")
    margins.append(gates - 2 * log2(60) - 1 - STOCK)
    print(f"   n = {n}: {gates} (security/generator-prices.out) - 2 log2(60) - 1 - {STOCK} = {margins[-1]:.1f}")
check("about 2 and 17 bits", [round(x) for x in margins] == [2, 17])

print("4. security/generator-lock.md, section 1. 2^60 attempts of 2^14 coordinates (security/generator-lock-budget.out, 128 of 128)")
shown, cap = stored("security/generator-lock-budget.out", r"128 of 128 .* \| 2\^([\d.]+) \| 2\^([\d.]+) \|")
rows = log2(768) + shown
# A ring sample gives 64 scalars: 15 x 15 products by slots, 15 for the inner product, and 31 transforms of 6 x 32 products.
ring = 15 * 15 + 15 + F(31 * 6 * 32, 64)
work = [rows + log2(x) for x in (960 ** 2, 960, ring, 15)]
print(f"   normal form, 2^{rows:.2f} placed rows: products 2^{work[0]:.2f}, residues 2^{work[1]:.2f}; over the ring {ring} products a scalar, 2^{work[2]:.2f}, residues 2^{work[3]:.2f}")
check("2^103.4 and 2^93.5 at the cap of 2^83.6; over the ring under 2^92 and 2^87.5",
      round(rows, 1) == cap == 83.6 and [round(x, 1) for x in work[:2]] == [103.4, 93.5] and work[2] < 92 and work[3] < 87.5)
mp.prec = 400
weight = {x: exp(-mpf(x * x) / (2 * mpf("1.5") ** 2)) for x in range(-60, 61)}
total = fsum(weight.values())
mass = {x: w / total for x, w in weight.items()}
bits = lambda x: float(log(x, 2))
kept = [x for x in mass if floor(mass[x] * 2 ** 64) > 0]
lost = fsum(mass[x] for x in mass if x not in kept)
nats = bits(-log(1 - lost)) + shown
print(f"   table of 64 bits for D_1.5: {len(kept)} values, up to {max(kept)}; dropped mass 2^{bits(lost):.3f}; minus ln of the kept mass over 2^{shown:.0f} draws 2^{nats:.2f} nat")
check("27 values up to 13, mass 2^-63.7, over 2^10 nat", (len(kept), max(kept)) == (27, 13) and round(bits(lost), 1) == -63.7 and nats > 10)
rest = 1 - fsum(floor(p * 2 ** 128) for x, p in mass.items() if x) / 2 ** 128
excess, sent = bits(rest / mass[0] - 1), shown + log2(128)
print(f"   table of 128 bits, remainder on 0: that mass is 1 + 2^{excess:.2f} times its own; over 2^{sent:.0f} values exp(2^{excess + sent:.2f})")
check("under 1 + 2^-120, and under exp(2^-39) over 2^81 values", excess < -120 and sent == 81 and excess + sent < -39)
sys.exit(1 if failed else 0)
