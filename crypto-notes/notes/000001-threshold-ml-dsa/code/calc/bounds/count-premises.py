"""Where the premises of the counts in proofs/lower-bounds/leak.md and copies.md, and of the theorem in proofs/generic.md, end.

Run:  python3 count-premises.py              prints the figures and checks them
      python3 count-premises.py --controls   changes one input of each figure; each check must then fail

Part 1 takes errors of a mean as normal and independent, part 3 samples the standard's hints, and part 4 is a first-moment
count for a random function. These figures are estimates. Part 2 evaluates a proved formula, takes a key as
normal and samples challenges. Parts 5 and 6 are exact.
"""
import sys
from fractions import Fraction
from math import comb, erfc, exp, lgamma, log, log2, sqrt

import numpy as np

CONTROLS = "--controls" in sys.argv
TAU, G1, G2, BETA = 49, 2**19, 261888, 196
failed, count = [], 0


def alt(real, control):
    return control if CONTROLS else real


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def bound(rho, ell, q, v, eta, b):
    """The failure of the rounded mean under a test on the challenge that accepts a share 1 / rho."""
    return 512 * ell * exp(-TAU * q / (rho * (8 * v + 16 * TAU * eta**2) + 2 * TAU * (b + TAU * eta)))


print("1. A width fixed by one coin for the life of the key: 49,000 with chance 1/4, else 0")
wide = alt(49000, 24500)
miss = 1 - (1 - erfc(0.5 / (wide / sqrt(TAU * 2**30)) / sqrt(2))) ** 1536
print(f"   root mean square {wide / 2:,.0f}; the mean of 2^30 responses rounds wrongly with chance {miss / 4:.2f}")
check("a mean square of 24,500^2 over the coin leaves a failure of 1/4, above the 1/16 of a width given the past",
      wide / 2 == 24500 and miss / 4 > 0.249 and bound(1, 6, 2**30, 24500**2, 4, 2**19) < 1 / 16)

print("2. A test on the challenge that accepts 99%, for wide keys")
size = alt(1024, 68)
at = {n: bound(100 / 99, 6, 2**n, 6000**2, size, 48000) for n in (26, 28)}
print(f"   size {size:,}: failure at most {at[26]:.0f} at 2^26 and {at[28]:.3f} at 2^28")
check("void at 2^26 and under 1/16 at 2^28", at[26] > 1 and at[28] < 1 / 16)
piece = 12.8 * sqrt(1 + 7**2 + 49**2 + 186**2 + (8380417 / 2**12) ** 2 / 12 / 12.8**2)
narrow = 1536 * log2(1 - erfc(alt(68.5, 1024.5) / (12.8 * sqrt(250)) / sqrt(2)))
print(f"   Flurry at 25 makers: a nonce piece has deviation {piece:,.0f}, and s2 has size at most 68 with chance 2^{narrow:.0f}")
check("the piece is under 6,000, and the chance under 2^-2900", piece < 6000 and narrow < -2900)
over = 1536 * erfc(alt(1024.5, 900) / (12.8 * sqrt(250)) / sqrt(2))
draw = np.random.default_rng(2)
marks = np.zeros((50000, 256))
np.put_along_axis(marks, np.argsort(draw.random(marks.shape), axis=1)[:, :TAU], draw.choice([-1.0, 1.0], (50000, TAU)), axis=1)
peaks = (np.abs(np.fft.fft(marks * np.exp(1j * np.pi * np.arange(256) / 256), axis=1)) ** 2).max(axis=1)
print(f"   s2 passes the size 1,024 with chance {over:.4f}; the peak 640 refuses {int(np.sum(peaks > 640))} of 50,000 challenges")
check("s2 passes 1,024 with chance under 1/1,000, the test accepts 99%, and a piece cut at 143 base units stays under 48,000",
      over < 1e-3 and np.mean(peaks > 640) < 0.01 and 143 * (1 + 7 + 49 + 186) + 1024 < 48000)

print("3. The twin chance over keys: t0 with the mean square that one seed in 2^256 reaches")
rng = np.random.default_rng(1)
values = np.arange(-4095, 4097)


def tilted(theta):
    p = np.exp(theta * (values / 4096) ** 2)
    p /= p.sum()
    return p, 1536 * float(np.sum(p * np.log2(p * len(values))))


lo, hi = 0.0, 40.0
for _ in range(60):
    lo, hi = ((lo + hi) / 2, hi) if tilted((lo + hi) / 2)[1] < alt(256, 2000) else (lo, (lo + hi) / 2)


def hints_fit(t0, runs=2000):
    """The share of attempts with at most 55 hints, among those that pass the test on low bits."""
    good = 0
    for _ in range(runs):
        shift = np.zeros_like(t0)
        for place, sign in zip(rng.choice(256, TAU, replace=False), rng.choice([-1, 1], TAU)):
            shift += sign * np.concatenate([-t0[:, 256 - place:], t0[:, :256 - place]], axis=1)
        good += int(np.sum(np.abs(rng.integers(BETA - G2 + 1, G2 - BETA, t0.shape) + shift) > G2)) <= 55
    return good / runs


once = ((2 * (G1 - BETA) - 1) / 2**20) ** 1280 * ((2 * (G2 - BETA) - 1) / (2 * G2)) ** 1536
rare = hints_fit(rng.choice(values, (6, 256), p=tilted(lo)[0]))
edge = hints_fit(rng.integers(alt(3968, 0), 4096, (6, 256)) * rng.choice([-1, 1], (6, 256)))
empty = lambda kappa: next(3 * a + 1 for a in range(1, 99) if log2(comb(3 * a + 1, 2 * a) / kappa) >= 128)
print(f"   the hints fit in {rare:.2f} of attempts, so the squared pass rate is 1/{(once * rare) ** -2:.0f}; with all |t0| >= 3,968 in {edge:.2f}")
check("there the squared pass rate is above 1/40, and the static bound is still empty from N = 139",
      (once * rare) ** 2 > 1 / 40 and empty(1 / 40) == empty(1 / 26) == 139)
check("with t0 at the ends of its range it is under 1/1,000", (once * edge) ** 2 < 1 / 1000)

print("4. The most likely 512-bit digest over a coin of 256 bits, among all keys and fields of L bits")


def share(bits):
    """log2 of m / 2^256, for the largest m such that some choice of fields and digest is expected to have m coins."""
    lo, hi = 1.0, 2.0**200
    for _ in range(400):
        m = sqrt(lo * hi)
        lo, hi = (m, hi) if bits + 512 - alt(256, 128) * m - lgamma(m + 1) / log(2) > 0 else (lo, m)
    return log2(lo) - 256


shares = [share(2.0**n) for n in (14, 19, 64)]
print("   L = 2^14, 2^19, 2^64: 2^" + ", 2^".join(f"{x:.1f}" for x in shares))
check("about L 2^-264 and under it", all(n - 264.5 < x < n - 263.9 for n, x in zip((14, 19, 64), shares)))

print("5. Rules that read sizes and differ by party: only the parties of one set answer")


def favoured(t, n, s):
    """What this set may get, over the bound of Theorem 6: a coalition meets min(S, N - T + 1) honest parties that answer."""
    return Fraction(n - t + 1, min(s, n - t + 1))


ratios = {cell: favoured(*cell) for cell in ((2, 10, 3), (3, 25, 4), (3, 5, 4), (17, 25, 21), (67, 100, alt(84, 30)))}
print("   " + ", ".join(f"{s} live at {t} of {n}: {float(r):.2f}" for (t, n, s), r in ratios.items()))
check("3 and 5.75 times the bound for small sets, and the bound itself at the sizes of Table 1", list(ratios.values()) == [3, Fraction(23, 4), 1, 1, 1])

print("6. Key generation of ML-DSA-65 past the bounds of 894 and 481 bytes")
short = lambda n, need, p: sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(need))
past = 30 * short(alt(894, 1008) // 3, 256, Fraction(8380417, 2**23)) + 11 * short(2 * 481, 256, Fraction(9, 16))
past = log2(past.numerator) - log2(past.denominator)
print(f"   chance 2^{past:.1f}, so about {2 ** (256 + past):.0f} of 2^256 seeds give no key")
check("2^-251.5", round(past, 1) == -251.5)

print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
