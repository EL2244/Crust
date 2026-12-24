"""Figures in proofs/list-limits.md, proofs/lower-bounds/coin-pick.md and
coin-stores.md, proofs/cores.md and security/composite-moduli.md.

Run: python3 lists_coins_cores.py

Inputs come from the outputs and files named in each block.
"""
import re
import sys
from fractions import Fraction
from math import comb, log2, pi, sqrt
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
read = lambda path: (CALC / path).read_text()
seen = []


def check(name, holds):
    seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name)


print("1. list-limits.md, Theorem 1 with the whole signature, and threshold BLS")
f, rate, delay = 33, 125000, 50  # N = 100; bytes a millisecond and one delay in ms, as in obstacles/list-votes.py
low = 25600 - 8  # h' at p = 2^-8
print(f"   h' - 8L at p = 2^-8: {low - 8 * 3151} at L = 3,151, {low - 8 * 3198} at L = 3,198, {low - 8 * 3199} at L = 3,199")
check("384 and 8 bits a signature", (low - 8 * 3151, low - 8 * 3198) == (384, 8))
lag = f * f * 3198 / rate
print(f"   lags at L = 3,198: {lag:.2f} and {2 * lag:.2f} ms")
check("27.86 and 55.7 ms, within the premise f^2 L / r <= d", (round(lag, 2), round(2 * lag, 1)) == (27.86, 55.7) and lag <= delay)


def bls(n):
    """ms to form a certificate from T votes (a fixed part and a part for each vote) and to check it."""
    row = re.search(rf"^bls-threshold {n} .* form (\d+) (\d+) .* certificate (\d+)", read("../../commonware/sim/costs.txt"), re.M)
    fixed, each, cert = map(int, row.groups())
    return (fixed + (n - (n - 1) // 3) * each) / 1e6, cert / 1e6


print("   threshold BLS, form and check in ms: %.2f, %.2f at N = 100; %.2f, %.2f at N = 25" % (*bls(100), *bls(25)))
check("7.4 and 0.9 ms, and the 2.8 ms of ideas/chain/vote-lists.md at 25", [round(x, 1) for x in (*bls(100), bls(25)[0])] == [7.4, 0.9, 2.8])

print("2. coin-pick.md, approvals: attempts of signer j")
key = float(re.search(r"key 2\^([\d.]+)", read("bounds/coin-pick.out"))[1])  # releases; a block holds ten, a pool under 2^16
print(f"   2^{key} releases: one block each 2^{key + log2(10):.2f}, one pool each under 2^{key + 16:.2f}")
check("under 2^32.1 and 2^44.7, both under 2^72", key + log2(10) < 32.1 and key + 16 < 44.7)

print("3. coin-stores.md, equations added under known weights: nine digits of 11 bits")
d, n = 9, 2**11
count = lambda s: sum((-1) ** j * comb(d, j) * comb(s - j * n + d - 1, d - 1) for j in range(s // n + 1))  # digit lists of sum s
middle = Fraction(count(d * (n - 1) // 2), n**d)
print(f"   the sum takes {d * (n - 1) + 1} values; the middle one has chance 2^{log2(middle):.2f}; nine guesses apart 2^-{d * 11}")
check("over 2^-12.2, against 2^-99", log2(middle) > -12.2 and d * 11 == 99)
check("the counts of all sums add up to 2^99", sum(count(s) for s in range(d * (n - 1) + 1)) == n**d)

print("4. composite-moduli.md, separate checking of coins")
cube = 3 * log2(int(re.search(r"PM, q = (\d+)", read("graupel/keygen.py"))[1]))  # the cube of the MAC prime
grover = cube / 2 + log2(pi / 4)
print(f"   a query passes with chance 2^-{cube:.2f}; 2^128 queries 2^{128 - cube:.2f}; Grover's (pi / 4) sqrt(P^3) calls 2^{grover:.2f}")
check("2^-3.7 and 2^65.5", (round(128 - cube, 1), round(grover, 1)) == (-3.7, 65.5))

print("5. cores.md, the guess times the AES term, and tag keys")
guess = log2(sum(comb(25, j) for j in range(13)))  # sets of up to 12 among 25
line = re.search(r"the term for AES at f = 12.*", read("variants/seed_engine_costs.out"))[0]
terms = [tuple(map(float, t)) for t in re.findall(r"\((-[\d.]+), (-[\d.]+), (-[\d.]+)\)", line)]
mean = sorted(t[2] for t in terms)
fresh = sorted(t[0] + 62 for t in terms[:1] + terms[2:])  # Nunatak at 32 attempts and local tests at 128, as in cores-joined.md, section 4
print(f"   guess {guess:.1f} bits; mean batches over 2^64 signatures 2^{mean[0]:.1f} to 2^{mean[-1]:.1f}, with the guess 2^{mean[0] + guess:.1f} to 2^{mean[-1] + guess:.1f}")
print(f"   2^62 batches of new items 2^{fresh[0]:.1f} to 2^{fresh[-1]:.1f}, with the guess 2^{fresh[0] + guess:.1f} to 2^{fresh[-1] + guess:.1f}")
check("2^-33 to 2^-30 becomes 2^-9 to 2^-6", [round(x) for x in (mean[0], mean[-1], mean[0] + guess, mean[-1] + guess)] == [-33, -30, -9, -6])
check("about 2^-30 to 2^-27 becomes 2^-6 to 2^-3", (round(fresh[0]), round(fresh[0] + guess)) == (-30, -6) and -28 < fresh[-1] <= -27 and -4 < fresh[-1] + guess <= -3)
slots, elements = 256, 4 * 1536 // 256  # vector_bytes of code/nunatak-cores/src/key.rs: K_v and sigma_v of 256 elements, K'_v for 4 bits at 1,536 places
each = 32 * (2 * slots + elements)
store = (108 - 73.7) / 2  # the store rows at 5 and 3 holders of benchmarks/designs/nunatak-cores.md
print(f"   tag keys: {each:,} bytes for each holder, {25 * each:,} for 25; measured stores grow by {store:.2f} kB a holder")
check("17 kB and 0.43 MB, within 0.3 kB of the measured growth", (round(each / 1e3), round(25 * each / 1e6, 2)) == (17, 0.43) and abs(store - each / 1e3) < 0.3)

print(f"\n{sum(seen)} of {len(seen)} checks hold")
sys.exit(0 if all(seen) else 1)
