"""Counts and single terms in proofs/stateless-seeded.md, proofs/stateless-seven.md and security/ladder-stock.md.

Run: python3 stateless_seeded.py
Levels and prices are read from ../margins/tables.out, bytes from ../variants/stateless_seeded_costs.out and pass rates from
../variants/stateless_seven_windows.out and four_count.out. Other inputs are stated with their source. No estimator is run.
"""
import os
import re
import sys
from math import ceil, comb, floor, log2

HERE = os.path.dirname(os.path.abspath(__file__))
read = lambda name: open(os.path.join(HERE, "..", name)).read()
Q = 8380417
missed = []


def show(label, value, printed, digits=0, how=round):
    """Prints a figure at the digits of the page and checks it against the page."""
    got = round(value, digits) if how is round else how(value * 10 ** digits) / 10 ** digits
    met = abs(got - printed) < 10 ** -digits / 100
    if not met:
        missed.append(label)
    print("%s %s: %.*f (page %.*f)" % ("ok  " if met else "FAIL", label, digits + 2, value, digits, printed))
    return met


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


tables = read("margins/tables.out")
cells = lambda start: [x.strip() for x in re.search(r"^\| %s \|.*$" % re.escape(start), tables, re.M)[0].split("|")]
strong = {m: float(cells(m)[3]) for m in ("gates", "q40", "q64")}
key, masks = cells("ML-DSA-65, MLWE"), cells("Gyre's masks | 1,280 unknowns, $2^{10.6}$ samples; secret uniform on 576; error uniform on 18")
gap = {"gates": float(masks[6]) - float(key[7]), "sieve": float(masks[7]) - float(key[8])}

print("1. proofs/stateless-seeded.md, the terms of the theorem, at 2^64 messages of 1,024 attempts each")
terms = 64 + log2(1024)
show("log2 of the MLWE terms", terms, 74)
show("log2 of n^2 / 2^257 for a repeated rnd at as many calls", 2 * terms - 257, -109)
show("Gyre's masks over the key, gates (estimated)", gap["gates"], 83.9, 1)
show("Gyre's masks over the key, quantum sieve (estimated)", gap["sieve"], 75.4, 1)
show("bits left, gates (estimated)", gap["gates"] - terms, 9.9, 1)
show("bits left, quantum sieve (estimated)", gap["sieve"] - terms, 1.4, 1)
show("terms for F: one seed, pair keys and cookie keys of 17 honest parties", 1 + comb(17, 2) + 17, 154)
show("adaptive corruption, log2 binom(25, 8)", log2(comb(25, 8)), 20)

print("2. proofs/stateless-seeded.md, costs: the coordinator's 25 links, one attempt at a time")
costs = read("variants/stateless_seeded_costs.out")
rate = float(re.search(r"passes with chance (\S+)", costs)[1])
sent, received = map(float, re.search(r"packed digits \| (\S+); (\S+) \|", costs).groups())
again = float(re.search(r"(\S+) on the second", costs)[1])
show("MB that it sends for a signature", 25 * received / rate / 1000, 153)
show("MB that it receives for a signature", 25 * sent / rate / 1000, 111)
show("MB that it sends for an attempt to parties that keep no state", 25 * again, 730)

print("3. proofs/stateless-seven.md, Theorem 1")
for n, f, printed in ((7, 2, 15), (10, 3, 28)):
    show("PRF terms for pair keys and cookie keys at N = %d" % n, comb(n - f, 2) + n - f, printed)
links, proofs = -add(9 * log2(2 / Q), -189), 230  # bits per call of G: Lemma A2 of nunatak-wider.md, and Theorem 1
# security/margins.md, Table 1 and below: a call costs 2^18 gates, a quantum search over 2^k values 2^(k + 29) gates over the depth
show("links, gates (estimated)", links + 18, 207)
show("a standard key in the strong form, gates", strong["gates"], 201.2, 1)
for depth, level, under, proof in ((40, 178, 11.8, 219), (64, 154, 35.1, 195)):
    show("links, depth 2^%d (estimated)" % depth, links + 29 - depth, level)
    show("  under the standard key's %.1f" % strong["q%d" % depth], strong["q%d" % depth] - (links + 29 - depth), under, 1)
    show("proofs, depth 2^%d (estimated)" % depth, proofs + 29 - depth, proof)

print("4. proofs/stateless-seven.md, costs: the mean bound (1/p_psi + 3)(1/p_low + 15) on attempts in reach")
windows = read("variants/stateless_seven_windows.out")
rows = [(int(m[1]), int(m[2]), *map(float, m.groups()[2:])) for m in re.finditer(r"^   (\d+); (\d+) \| (\S+) \| (\S+) \| (\S+) \|", windows, re.M)]
low4, psi4 = map(float, re.search(r"low part with (\S+) .* psi with (\S+),", windows).groups())
share = float(re.search(r"p1 \* (\S+) exceeds", read("variants/four_count.out"))[1])  # Lemma C7 of stateless-four-signing.md
mean = lambda low, psi: (1 / psi + 3) * (1 / low + 15)
show("four parties", mean(low4, psi4), 88)
for (n, values, t1, low, psi), plain, kept in zip(rows, (90, 93, 97, 106), (112, 118, 126, 145), strict=True):
    show("N = %d, %d values, uniform views" % (n, values), mean(low, psi), plain)
    show("  at %.4f of the chance to pass (T1)" % share, mean(share * t1, psi), kept)
for n, printed in ((7, 0.082), (10, 0.085)):
    psi = next(r[4] for r in rows if r[0] == n)
    show("least pass rate of the low part for a mean of 128 at N = %d, rounded up" % n, 1 / (128 / (1 / psi + 3) - 15), printed, 3, ceil)
show("bits more at 160 attempts in place of 128, about a third", log2(160 / 128), 0.3, 1)
show("bits by which a count falls at 2^20 pairs a message", 20 - log2(128), 13)

print("5. security/ladder-stock.md")
show("Gyre on a coordinator: log2 of the values of y, 1,280 coefficients of 20 bits", 1280 * 20, 25600)
show("  log2 of the uniform vectors, q^1536, rounded down", 1536 * log2(Q), 35325, 0, floor)
hybrid = lambda d: d + log2(9) + 64 + 2 * add(1 + (128 + d) / 2, 80 / 2) - 256  # nunatak-quantum.md: Theta at n = 2^80, 9 N_b keys
print("     Nunatak, imported keys: log2 of D times the hybrid over the keys of 2^64 batches at 2^128 queries: %.2f at D = 2^29, %.2f at 2^30"
      % (hybrid(29), hybrid(30)))
show("  log2 of the least power of two D at which it passes 1", next(d for d in range(1, 65) if hybrid(d) >= 0), 30)
delta = -174.8  # ML-KEM-1024, FIPS 203, Table 1
show("Varve keys: log2 of Q_h^2 delta / 2 at 2^64 queries", 2 * 64 + delta - 1, -47.8, 1)
show("  log2 of the queries at which it reaches 1", (1 - delta) / 2, 88)

print("control: the mean with 16 in place of 15 must miss 112: %s" % (round((1 / rows[0][4] + 3) * (1 / (share * rows[0][2]) + 16)) != 112))
if missed:
    sys.exit("FAIL: " + "; ".join(missed))
print("all figures are met")
