"""Figures of proofs/seed-engine-adaptive.md, seed-engine-cipher.md and seed-engine-coverings.md that the scripts of calc/variants do not print.

Run: python3 seed_engine_b.py
Bounds and chances are base-2 logarithms. Inputs come from stored outputs of calc/variants, or are stated with the page that gives them.
"""
import re
import sys
from math import ceil, comb, exp, lgamma, log, log1p, log2
from pathlib import Path

OUT, bad = Path(__file__).resolve().parent.parent / "variants", []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds: bad.append(name)


def read(name, pattern): return [float(x) for x in re.search(pattern, (OUT / name).read_text(), re.M).groups()]


both, share = read("exact_seeds_rates.out", r"both with ([\d.]+); over 55 hints in ([\d.]+)%")
ATT = 1 / (both * (1 - share / 100))      # attempts for a signature
core, = read("exact_seeds_rates.out", r"the middle term is 2\^(-[\d.]+),")
delta, = read("exact_seeds_rates.out", r"^\[26, 17, 15\] 77 ; (-[\d.]+);")
Q = 64 + log2(ATT)
check("inputs, exact_seeds_rates.out: %.2f attempts, Q = 2^%.2f, core 2^%.1f, delta 2^%.1f" % (ATT, Q, core, delta), round(Q, 1) == 66.4)

print("\nseed-engine-adaptive.md, section 6, Prices: the sums of engine_adaptive_costs.py at Q = 2^66.4 and at 2^64 batches of 32")
q, p, key = 8380417, 1021, 2.0 ** -128
call, link = 14 * (2.0 ** -256 + q ** -11.0 + p ** -26.0), q ** -9.0 + p ** -20.0 + (q + 1) * 2.0 ** (43 - 256)
once, tests, lk = 3 * 2.0 ** -256 + 2.0 ** 128 * call, 2.0 ** 75 * (2.0 ** -256 + q ** -11.0), 2.0 ** 64 * link
pairs = lambda h: h * (h - 1) * key
cell = lambda N, f: pairs(N - f) + key + tests
two = lambda th, c: once + tests + lk + 4 * key + th * c
three_a = lambda N, T, f: lambda th, c: once + tests + lk + 4 * key + th * comb(N, f) / comb(T - 1, f) * (c + tests)
three_b = lambda N, f: lambda th, c: once + pairs(N) + 2 * key + comb(N, f) * (cell(N, f) + lk + key + th * (c + cell(N, f)))
guess = lambda N, f: lambda th, c: sum(comb(N, j) * (once + tests + lk + th * c + pairs(N - j) + 3 * key) for j in range(f + 1))
SIZES = ((3, 1), (10, 3), (17, 8), (25, 8), (25, 12))
SUMS = [("Theorem 2", two)] + [("Theorem 3 (a), all %d online, f = %d" % s, three_a(s[0], *s)) for s in SIZES if s[0] != 10]
SUMS += [("Theorem 3 (b), %d holders, f = %d" % s, three_b(*s)) for s in SIZES] + [("Proposition 1, %d holders, f = %d" % s, guess(*s)) for s in SIZES]
base, more = (1.07, 2.0 ** core), 2.0 ** (core + 69 - Q)      # the middle term is linear in Q
old = read("engine_adaptive_costs.out", r"in all (-[\d.]+)$") + read("engine_adaptive_costs.out", r"^13 of 25: static.*guess of the set (-[\d.]+) .*all send (-[\d.]+) .*in all (-[\d.]+)$")
check("control: the sums at Q = 2^66.4 are those of engine_adaptive_costs.out", old == [round(log2(g(*base)), 1) for g in (two, guess(25, 12), three_a(25, 25, 12), three_b(25, 12))])
theta = exp(2.0 ** 69 * (log1p(2.0 ** delta / 4) - log1p(-2.0 ** delta)))      # yedoma.md, Lemma 9
check("theta^Q at Q = 2^69 is %.2f, and under 1.52 in Lean (yedoma.md, section 6): about 1.5; core 2^%.1f" % (theta, log2(more)), round(theta, 1) == 1.5 and theta < 1.52)
rises = []
for name, g in SUMS + [("Theorem 3 (a), any 17 of 25", three_a(25, 17, 8))]:
    r = [log2(g(t, more) / g(*base)) for t in (theta, 1.52)]
    rises.append(r)
    print("%s: %.1f to %.1f; rise %.2f, and %.2f at 1.52" % (name, log2(g(*base)), log2(g(theta, more)), *r))
low, high = min(min(r) for r in rises[:-1]), max(max(r) for r in rises[:-1])
check("the sums rise by 0.5 to 1.7 bits (%.2f to %.2f), and by 3 for any 17 of 25" % (low, high), (round(low, 1), round(high, 1)) == (0.5, 1.7) and all(round(x) == 3 for x in rises[-1]))

print("\nseed-engine-adaptive.md, section 7, Theorem 4")
ask = 0.196      # chance that an attempt asks the signer, yedoma.md, section 6
calls = [Q, log2(25) + Q, log2(ask) + Q, log2(25 * ask) + Q]
check("mean calls of the signer among 25: 2^%.2f, under 2^68.7" % calls[3], 68.6 < calls[3] < 68.7)
rep = [2 * c - 256 for c in calls]      # calls^2 / 2^256, lean/Fips204/Statement/DerivedFixed.lean
check("repeats of 32 random bytes: %.1f to %.1f at one call for each simulated attempt, %.1f to %.1f at the mean" % tuple(rep), [round(x) for x in rep[:3]] + [round(rep[3], 1)] == [-123, -114, -128, -118.7])
fail = 2.0 ** -174.8 + 2.0 ** -249 + 2.0 ** -256      # for each place: failure of ML-KEM-1024 (security/machinery.md, section 6), an early key and the term for n_ct
four = lambda runs: two(*base) + 3 * key + 1.07 * tests + runs * 25 * 24 * fail
check("the terms that add at one fresh run, 600 places: %.2f, under -120" % log2(four(1)), -121 < log2(four(1)) < -120)
check("the sum reaches 2^-120 at 2^%.1f runs: under at 2^44, not at 2^45" % log2((2.0 ** -120 - four(0)) / (600 * fail)), four(2 ** 44) < 2.0 ** -120 < four(2 ** 45))
check("at 2^64 runs: %.1f, under -101" % log2(four(2 ** 64)), -102 < log2(four(2 ** 64)) < -101)

print("\nseed-engine-cipher.md, section 5, priced rows of Table 1 at 2^128 calls and one key generation")
up = lambda x: ceil(x * 10 - 1e-9) / 10
row = {}
for name, N, f, a in (("13 of 25", 25, 12, 32), ("8 among 25, slots", 25, 8, 36)):
    batches = log2(comb(N, f)) + Q - log2(a); n = batches + log2(3 + 2 * a); B = n + 31      # as in engine_cipher_terms.py
    plain, white = log2(2.0 ** 128 + 2.0 ** n) + n - 256, log2((2.0 ** 128 + 2.0 ** B) * 2.0 ** (B - 383) + 2.0 ** (2 * B - 383))
    n0, sigma, p0, w0 = read("engine_cipher_terms.out", "^" + name + r" \| [\d.]+ \| ([\d.]+); (-[\d.]+); (-[\d.]+); -[\d.]+; (-[\d.]+) \|")
    check("control, %s: streams %.2f, plain term %.2f, whitened term %.2f, which round up to engine_cipher_terms.out" % (name, n, plain, white), [up(n), up(plain), up(white)] == [n0, p0, w0])
    row[name] = batches, n, plain, white, exp(2.0 ** sigma)
for name, bits in (("13 of 25", -37), ("8 among 25, slots", -39)):
    x = row[name][1] - 128 + log2(row[name][4] * (1 + 1.07))      # each key at 2^128 / 2^256, as the page prices it
    check("Theorem 2, the term for the cipher at both places, %s: %.2f, under %d" % (name, x, bits), bits - 1 < x < bits)
batches, n, plain, white, e = row["13 of 25"]
for name, P, bits in (("Theorems 2 and 4 of the frame", 1, -133.1), ("Theorem 3 (a) of the frame, all send", 25 / 13, -132.6)):
    x = white + log2(1 + 2.0 ** 128 * call + e * 1.07 * P)
    check("Theorem 1, both whitened terms at 13 of 25, %s: %.2f, rounded up %.1f" % (name, x, bits), up(x) == bits)

print("\nseed-engine-cipher.md, section 5, lists of refusals over 19,000 strings")
r, m, k = 8191 / 2 ** 23, 19000, 19
h = -r * log2(r) - (1 - r) * log2(1 - r)
check("entropy %.4f for a string, %.0f bits for a list" % (h, m * h), round(h, 4) == 0.0112 and round(m * h) == 212)
same = m * log2(r * r + (1 - r) ** 2)
check("two independent lists are equal: %.1f" % same, round(same, 1) == -53.5)
kept = 1 - sum(exp(lgamma(m + 1) - lgamma(j + 1) - lgamma(m - j + 1) + j * log(r) + (m - j) * log1p(-r)) for j in range(k))
mass = k * log2(r) + (m - k) * log2(1 - r)
check("lists with 19 refusals or more: a share of %.3f, each of mass at most %.2f" % (kept, mass), round(kept, 2) == 0.49 and mass < -216)
check("one stream of sources for each seed and batch: %.1f, under 84; a false match: %.2f, under -4" % (batches, 128 + 84 + mass), batches < 84 and 128 + 84 + mass < -4)
gap = log2(m * 23 / 128), n - batches, -log2(kept)      # blocks of 128 bits for strings of 23 bits
check("the gap to the plain term: calls %.1f, other streams %.1f, lists left out %.1f, so %.1f less the gap is %.1f" % (*gap, plain, plain - sum(gap)), [round(x) for x in gap] == [12, 6, 1] and round(plain - sum(gap)) == -57)

print("\nseed-engine-coverings.md, Tables 2 and 3")
ratio = []
for name in ("Frazil", "Serac", "Yedoma"):
    aes, one = read("coverings_adaptive_work.out", "^" + name + r", 25 holders, f = 8, d = 10: .* on AES ([\d.]+), at 0.45 GB/s ([\d.]+),")
    ratio.append(one / aes)
check("work on Keccak in one lane over work on AES at d = 10, Frazil, Serac, Yedoma: %.1f, %.1f, %.1f" % tuple(ratio), (round(min(ratio)), round(max(ratio))) == (4, 8))
floor = [comb(T - 1, f) for T, f in ((19, 9), (21, 10), (23, 11))]
check("seeds of the second family at a signer, at least: %s" % ", ".join(f"{x:,}" for x in floor), floor == [48620, 184756, 705432])
for name, fits in (("Serac, under 2^23", lambda x: x < 2 ** 23), ("Frazil, at most 5,200,300", lambda x: x <= 5200300)):      # section 4; T is 2f + 1 or more
    check("%s: sets of 12 among 25, 26: %s; of 13 among 27: %s; only the first fits" % (name, ", ".join(f"{comb(T, 12):,}" for T in (25, 26)), f"{comb(27, 13):,}"), [fits(comb(*x)) for x in ((25, 12), (26, 12), (27, 13))] == [True, False, False])
sys.exit(1 if bad else 0)
