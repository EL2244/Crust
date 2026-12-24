"""Figures of proofs/correlated-parts.md, proofs/counted-premises.md (sections 5, 8, 9) and proofs/counted-reductions.md (row 9, limits 2, 5, 7).

Run: python3 correlated_parts.py   (under a minute)
Prices and reserves are read from margins/tables.out, the pass rate from gyre/circuit.out. The step counts are the definitions
steps in lean/Cost/Statement, at the caps of their claims Steps and the largest forms that Ok admits. Logarithms are to base 2.
Each line gives the value, then the figure of the page; a check is that the value meets this figure.
"""
import re
import sys
from fractions import Fraction as Fr
from hashlib import sha3_512
from math import comb, e, log2, pi, sqrt
from pathlib import Path

calc = Path(__file__).resolve().parents[1]
tables = (calc / "margins/tables.out").read_text()
GATES, SIEVE = map(float, re.search(r"^\| ML-DSA-65, MLWE \|.*\| ([\d.]+) \| ([\d.]+) \|$", tables, re.M).groups())
RESERVE = float(re.search(r"^\| collisions on 512 bits \|.*\| \+([\d.]+) \|$", tables, re.M)[1])  # depth 2^64
RATE = float(re.search(r'"accept": ([\d.]+)', (calc / "gyre/circuit.out").read_text())[1])
STEP, g0 = log2(72), 2**13  # gates for a step at g = 2^13 (counted-reductions.md, The machine)
held = []


def show(label, x, page, how, digits=1):
    """how: '<' or '>' if the page bounds the value (within one unit of its last digit), '~' if it rounds it, '<<' for a loose upper bound."""
    unit = 10.0 ** -len(str(page).partition(".")[2])
    ok = {"<": page - unit < x <= page, ">": page <= x < page + unit, "~": abs(x - page) <= unit / 2 + 1e-9, "<<": x < page}[how]
    held.append(ok)
    print("ok  " if ok else "FAIL", f"{label}: {x:.{digits}f} | {dict([('<', 'at most'), ('>', 'at least'), ('~', 'about'), ('<<', 'under')])[how]} {page}")


def check(label, ok):
    held.append(bool(ok))
    print("ok  " if ok else "FAIL", label)


print("1. correlated-parts.md, N = 25, f = 8")
N, f = 25, 8
h = N - f
beta = sqrt((N - 2) * f / ((N - 1) * (h - 1)))
dealt = min((sqrt((1 - p)**2 + p * p / (N - 1)) + abs(p) * beta)**2 for p in (k / 10**5 for k in range(-10**5, 2 * 10**5)))
dealer = h * (1 + sqrt((N - 1) * f / h))**2 / N**2
seeds = {c: Fr(N * c * comb(h, c), comb(N, c)) for c in range(1, h + 1)}
best = max(seeds, key=seeds.get)
show("gain in % if each party deals parts", 100 * (1 - dealt), 34.2, "<", 2)
show("gain in % with a dealer (Proposition 2)", 100 * (1 - dealer), 48, "~")
show("variance over 1/h under Proposition 2", dealer, 0.52, "~", 3)
show(f"variance over 1/h under Proposition 3, at sets of size {best}", float(h / seeds[best]), 0.75, "~", 3)
check("pairs are best, and C(h, c)/C(N, c) = C(N - c, f)/C(N, f) at each c", best == 2 and all(Fr(comb(h, c), comb(N, c)) == Fr(comb(N - c, f), comb(N, f)) for c in seeds))

print("2. counted-premises.md, (P6): log of Q' + n' up to which the collision on mu lies below the search, 8 (Q' + n') / 2^512 <= 1 / challenges")
for name, tau, page in (("ML-DSA-65", 49, 283), ("ML-DSA-87", 60, 251)):
    show(f"{name}, 2^{log2(comb(256, tau)) + tau:.2f} challenges", 509 - log2(comb(256, tau)) - tau, page, ">", 2)
grid = [2.0**k for k in range(0, 200, 7)]
check("4 (2 sqrt(2 x) + sqrt(n))^2 <= 8 (2 sqrt(x) + sqrt(n))^2 on a grid", all(4 * (2 * sqrt(2 * x) + sqrt(n))**2 <= 8 * (2 * sqrt(x) + sqrt(n))**2 * (1 + 1e-12) for x in grid for n in [0] + grid))

print("3. counted-premises.md, section 8: reading values from words of 512 bits, 2^140 solvers with two terms each, level 250, k < 2^11")
tail = -36**2 / 2 * log2(e)
cut = 34 + tail
least = tail - 64 - log2(sqrt(2 * pi))  # the weights sum to at most 1 + sigma sqrt(2 pi)
show("log zeta, a matrix at two words", log2(2 * 7680 * 8380417) - 1024, -987, "<")
show("log zeta', 2^33 Gaussians cut at 36 deviations", cut, -900, "<")
# Theta^2 <= 2 (2 (k + 1) Q)^2 + 2 n^2, with Q <= 2^250 / 2^18 and n = 2^135
show("log of the share of 8 Theta^2 zeta' (PRF: -60)", 1 + 140 + 3 + 1 + 2 * (12 + 232) + cut, -260, "<<")
show("log of its fixed part (PRF: -420)", 1 + 140 + 3 + 1 + 2 * 135 + cut, -480, "<<")
show("log of the least kept mass, sigma < 2^64", least, -1001, ">")
show("log zeta at four words an entry", 1 + 33 - 2048 - least, -1013, "<")
show("log rho: two passes, two calls, four words, 2^33 entries", log2(2 * 2 * 4) + 33, 37, "~")
show("section 9: bits for rho squared and for 2 * 2^11 * 8 layers", 2 * 40 + log2(2 * 2**11 * 8), 95, "<")
show(f"section 9: twice the reserve +{RESERVE} of collisions on 512 bits", 2 * RESERVE, 117, "~")

toll = lambda g, j: g * (j // 1088 + 2)  # Range.toll and Gyre.price
wide = lambda g, j: g * (j // 1088 + 2**16 // 1088 + 1)  # Oracles.toll at answers of 2^16 bits
Q, L, cap, M, o = 2**64, 1000, 4640, 2**13, 2**29  # moves, passes, largest cap of ShortLived.rows, signatures and bits of an output
last = lambda t, g: (M + 1)**2 * (2**31 + 2**9 * o + 2**4 * t(g, o + 2**19))


def nilas(g, n=2**10, U=2**40, c=2**10, w=2**26):
    t = lambda j: wide(g, j)
    return (2**42 + cap * 2**36 + 2**14 * t(2**11) + n * 2**31 + Q * (2**37 + L * (2**31 + 2**5 * t(2**13)) + 2**14 * t(2**11) + 2**9 * t(w + 2**19) + 2**16 * w)
            + c * U * (cap + 1) * 2**30 + last(wide, g) + 2**7 * (o + 2**13)**2)


def flurry(g, n=128, t=2**32, W=2**19, o=2**26, w=2**10):
    sign = L * (2**31 + 2**6 * toll(g, 2**13)) + 2**31 + 2**7 * toll(g, 2**17)
    return (2**47 + n * (2**31 + 2 * t) + Q * (2**47 + sign + (n + 2) * (2 * t + 2**7 * toll(g, 4 * W + 2**21) + 2**15 * W))
            + n**2 * (sign + 2 * t + 2**5 * toll(g, 4 * W + 2**21) + 2**12 * W)
            + (n + (w + 1)**2) * (2**34 + 2**16 * (o + W) + 2**14 * toll(g, 2 * (o + W) + 2**20)) + (Q + 1) * 2**12 * (o + W + 2**19))


def keys(g, w=2**30, n=128, lots=2**13):
    return (2**42 + cap * 2**36 + 2**14 * toll(g, 2**11) + n * 2**31 + last(toll, g) + Q * ((n + 8) * lots * 2**33 + 2**42 + L * (2**31 + 2**6 * toll(g, 2**13))
            + ((n + 2) * lots + 2**8) * 2**10 * g + 2**7 * toll(g, w + 2**19) + 2**14 * w))


def seeded(g, w=2**33, n=128, lots=2**13):
    return keys(g, w) + 2**48 + 2 * o + Q * (lots * 2**32 + 2**30 + 2**7 * w) + Q * n * lots * 2**39


def lists(g, w=2**33, n=128, lots=2**13, pool=2**20):
    return (2**49 + cap * 2**36 + 2**14 * toll(g, 2**11) + pool * 2**31 + 4 * o + Q * n * lots * 2**39 + last(toll, g) + Q * ((n + 8) * lots * (2**35 + 2**12 * g)
            + L * (2**31 + 2**6 * toll(g, 2**13)) + (n + 4) * (2**44 + 2**19 * g + 2**7 * toll(g, w + 2**24) + 2**15 * w)))


gyre = lambda g, n=Q, P=814, w=2**20: (n + 1) * (208 * P**2 * (2**28 + 10 * g) + 2**7 * w + 2 * toll(g, w + 2**14))
caps = ((nilas, 110), (gyre, 120), (flurry, 112), (keys, 118), (seeded, 124), (lists, 124))
check("the six counts at g = 2^20 lie within a bit under the caps that Lean proves", all(c - 1 < log2(s(2**20)) <= c for s, c in caps))

print(f"4. counted-reductions.md, row 9, at g = 2^13, 72 gates a step, prices {GATES} and {SIEVE}, pass rate {RATE}")
worst = log2(gyre(g0))
show("log of the steps", worst, 119.1, "<", 2)
for price, page in ((GATES, -14), (SIEVE, -2)):
    show(f"log of the plateau at {price}", 64 + worst + STEP - price, page, "<")
show(f"log of the signatures at which it reaches 1 at {SIEVE}", (SIEVE - STEP - (worst - 64)) / 2 + log2(RATE), 63, "~")
P, w = 814, 2**20  # hybridHost_made and asking in lean/Cost/Proof/Gyre; a round costs 300 steps more, and at most P rounds run in the mean
one, own, rest = 182000200 + 10 * g0, 686000100 + 10 * g0, 18320000000 + 1358 * g0 + 10 * w + toll(g0, w + 2**14) + 300 * P
mean_passes = lambda x: (P - sum(x**i for i in range(P))) / (1 - x) / sum(x**i for i in range(P))
check("the mean of the simulated passes is at most 813 for x = 0 to 0.999 and near 1", all(mean_passes(x) <= P - 1 for x in [k / 1000 for k in range(1000)] + [1 - 2.0**-k for k in range(10, 20)]))
show("log of the steps for a simulated pass", log2(one), 27.5, "<", 2)
show("log of the steps for a pass of the solver's signer", log2(own), 29.4, "<", 2)
show("log of the steps for the rest", log2(rest), 34.2, "<<", 2)
show("log of the steps of an attempt, in the mean", log2((P - 1) * one + P * own + rest), 39.5, "<<", 2)
show("log of the steps of an attempt, always", log2(208 * P * ((P - 1) * one + 300) + P * own + rest), 55.1, "<<", 2)
show("Azuma-Hoeffding, log of 2 t^2 / (2^64 c^2) at t = 2^104 - 2^103.5, c = 2^55.1", 1 + 2 * log2(2**104 - 2**103.5) - 64 - 2 * 55.1, 31, ">", 2)
for price, a, b in ((GATES, -29, -24), (SIEVE, -17, -12)):
    show(f"log of the plateau with one budget at {price}", 168 + STEP - price, a, "<")
    show("   at 2^64 signatures", 168 - 2 * log2(RATE) + STEP - price, b, "<")

print("5. counted-reductions.md, limit 5: log of the steps at g = 2^13, then of the plateau at 2^40 guesses and the two prices")
designs = (("row 8", nilas, 1.004, -50, -38, 89, -27, None), ("Flurry", flurry, 1.64, -45, -33, 90, -25, None), ("range keys", keys, 1.004, -40, -28, 94, -22, 62),
           ("range keys with seeds", seeded, 1.004, -34, -22, 95, -21, 61), ("range keys with chosen lists", lists, 1.004, -34, -22, 101, -15, 55))
for name, s, factor, a, b, *_ in designs:
    for price, page in ((GATES, a), (SIEVE, b)):
        show(f"{name}, 2^{log2(s(g0)):.2f} steps, factor {factor}, at {price}", 40 + log2(factor * s(g0)) + STEP - price, page, "<", 2)

print("6. counted-reductions.md, limit 7: Lemma 10 of ladder-lemmas.md loses D/2^156 + D^2/2^397 + D^3/2^383 at D = 2q + h + 2")
show("log q at which D^3/2^383 is 1, one solver", 383 / 3 - 1, 127, "~")
show("the same for 2^40 solvers", 343 / 3 - 1, 113, "~")
for k in (2, 3):
    show(f"   in the usual model, {2 * k} queries for each", 343 / 3 - 1 - log2(2 * k), 111, "~")
for name, s, factor, _, _, calls, floor, void in designs:
    slope = log2(s(1) - s(0))  # the steps are linear in g
    show(f"{name}, log of steps over g as g grows", slope, calls, "~", 2)
    show(f"   log of the floor at 2^40 guesses, factor {factor}", 40 + slope + log2(factor) - 156, floor, "~", 2)
    if void:
        show("   log of the sessions at which it reaches 1", 156 - slope - log2(factor), void, "~", 2)

print("7. counted-reductions.md, other figures")
string, listed = lambda n: 8 * n + 2, lambda sizes: sum(sizes) + len(sizes) + 1  # sizes of codes (lean/Cost/Statement/Machine.lean)
code = 3 * 3 + string(64) + listed([2] * 2 + [1] * 126) + listed([string(64)] * 128) + string(32) + string(17) + 4  # three tags; Opening in Flurry.lean
real = (64 + 3 + 2 * 64 + 32 + 17) // 136 + 1  # key in specs/flurry.md, at the shortest terms and with the block of the label kept
show(f"Flurry, a key of two makers among 128: {code:,} bits against {real} blocks, two passes over the call", 2 * ((code - 1) // 1088 + 1) / real, 62, "~")
xs = [1 + Fr(k, 1000) for k in range(601)]
check("draws by rejection: x / (2 - x) <= x^3 on a grid from 1 to 1.6, below the root (1 + sqrt 5)/2 of x^2 - x - 1", all(x / (2 - x) <= x**3 for x in xs) and 1.6 < (1 + sqrt(5)) / 2)
show("draws by rejection: log of 1.6^-400", -400 * log2(1.6), -271, "<")
show("limit 2: log sqrt(S T / 2^256) at S = 2^31, T = 2^117 / 2^13", (31 + 117 - 13 - 256) / 2, -60, "~")


def chains(bits, m, k, cut, targets):
    """The share of targets f(d) for which a table of m chains gives d, for f of SHA3-512 cut to bits. A chain ends at the
    first point with k low zero bits, and the table keeps cut bits of each end. A search makes one look-up."""
    f = lambda x: int.from_bytes(sha3_512(x.to_bytes(32, "little") + b"\4").digest()[:8], "little") % 2**bits

    def walk(x, stop=None):
        for _ in range(8 * 2**k):
            x, before = f(x), x
            if x == stop or x % 2**k == 0:
                return x, before
        return None, None

    ends = {}
    for start in range(m):
        x, _ = walk(start)
        if x is not None:
            ends.setdefault((x >> k) % 2**cut, start)
    found = 0
    for n in range(targets):
        d = int.from_bytes(sha3_512(b"target%d" % n).digest()[:8], "little") % 2**bits
        y = f(d)
        end = y if y % 2**k == 0 else walk(y)[0]
        if end is not None and (end >> k) % 2**cut in ends:
            found += walk(ends[(end >> k) % 2**cut], y) == (y, d)
    return found / targets


print("8. counted-reductions.md, limit 2: Rime's terms for ML-KEM, a search on the seed d with one table of m = 2^20 chains")
show("toy, 22 bits, 2^6 chains of mean length 2^6, ends cut to 12 bits: log of the share found, against m t / 2^22", log2(chains(22, 2**6, 6, 12, 100000)), -10, "~")
show("   control: with one chain in the table", log2(chains(22, 1, 6, 12, 100000) + 2**-22), -13, "<<")
check("the table fits: 2^20 ends cut to 64 bits in 96 * 2^20 symbols, one for a bit, and m t^2 < 2^256 at t = 2^103", 64 < 96 and 20 + 2 * 103 < 256)
for steps, g, page in ((116, 13, -133), (122, 20, -134)):
    show(f"one term at 2^{steps} steps and g = 2^{g}", 20 + steps - g - 256, page, "~")
summed = lambda term, runs: term + 2 * runs + log2(25)
show("summed over Q_g N^2 Q_run at N = 5, 2^24 runs of both kinds", summed(-133, 24), -80, "~")
show("   F at the same counts, 16 keys a run, one counted party", -116.5 + 4 + 24, -88.5, "~")
show("   at 2^64 runs", summed(-133, 64), 0, "~")
show("   at 2^64 runs, a search with no table", summed(-153, 64), -20, "~")
show("   runs at which a search with no table passes 1 at 2^128 queries (2^154 steps)", (256 - 154 + 13 - log2(25)) / 2, 55, "~")
show("Moulin, one game on 2^40 keys, 2^126 steps at g = 2^13", 40 + 126 - 13 - 256, -103, "~")
show("   with identification, 2^136 steps", 40 + 136 - 13 - 256, -93, "~")
sys.exit(0 if all(held) else 1)
