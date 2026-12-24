"""The programs of Serac's specification (proofs/serac-programs.md): fields, rows, chains, gates, tables, noise and counts.

Run: python3 serac_programs.py   (it reads specs/serac.md, specs/nunatak-cores.md and two source files of the crates, and needs mpmath)
"""
import random
import re
from fractions import Fraction as Fr
from functools import reduce
from itertools import combinations, product
from math import comb, isqrt, log2
from operator import xor
from pathlib import Path

from mpmath import exp, mp, mpf, pi, sqrt

mp.prec = 500
TOP = Path(__file__).resolve().parents[3]
q = 8380417
P = 330 * 2 ** 17 * q + 1
rng = random.Random(1)
say = lambda good, text: print(("ok   " if good else "FAIL ") + text)
lg = lambda x: log2(x.numerator) - log2(x.denominator)
up = lambda a, b: -(-a // b)

print("1. Fields and constants")
lucas = lambda n, primes: any(pow(g, n - 1, n) == 1 and all(pow(g, (n - 1) // r, n) != 1 for r in primes) for g in range(2, 99))
say(all(q % d for d in range(2, isqrt(q) + 1)) and P - 1 == 2 ** 18 * 3 * 5 * 11 * q and lucas(P, (2, 3, 5, 11, q)), "q is prime, and P is prime by an element of order P - 1")
say(pow(7, (P - 1) // 2, P) != 1 and pow(7, (P - 1) // 3, P) != 1 and (P - 1) % 6 == 0, "6 divides P - 1 and 7 is no square and no cube, so X^6 - 7 is irreducible")
e3, d3 = 80552121248427, 16231567131392
trits = [{(a * pow(s, -1, P) - a * a * pow(s, -2, P)) * pow(d3, -1, P) % P for a in (x, x * w % P, x * w * w % P) for s in [pow(a ** 3, e3, P)]}
         for w in [pow(7, (P - 1) // 3, P)] for x in (rng.randrange(1, P) for _ in range(200))]
say(3 * e3 % ((P - 1) // 3) == 1 and (d3 * d3 + 3) % P == 0 and all(t == {0, 1, P - 1} for t in trits), "the three roots of a cube modulo P give the trits 0, 1 and -1")
say(329 * 2 ** 40 < P < 2 ** 49 and all(330 * q * r + (r >> 16) == (2 * P * r + 2 ** 17) >> 18 for r in range(2 ** 17)), "329 2^40 < P < 2^49, and 330 q r + floor(r / 2^16) rounds P r / 2^17 with halves up")
say(all(330 * 2 ** 16 % k == 0 for k in (320, 384, 480)) and 64 * Fr(905, 100) * 843 * 3 / 2 ** 17 == Fr(2288745, 204800), "g is an integer, and 64 times the level over the circle is 2288745/204800")
miss = {"P": Fr(2 ** 64 - P * ((2 ** 64 - 1) // P), 2 ** 64) ** 17, "q": Fr(2 ** 23 - q, 2 ** 23) ** 33}
say(miss["P"] < Fr(1, 2 ** 273) and miss["q"] < Fr(1, 2 ** 330), "a string and all its spares are refused: modulo P %.1f, modulo q %.1f" % (lg(miss["P"]), lg(miss["q"])))

print("\n2. Rows. T of N, f | slots | lines, dealers; least weight of a word of the code | kappa'- and kappa'+ by line | share of the window | chains of the noise | least places of a line in a slot, last round of attempts")
spec, cores = ((TOP / "specs" / x).read_text() for x in ("serac.md", "nunatak-cores.md"))
terms = lambda s: [[(int(n), -1 if bar else 1) for bar, n in re.findall(r"(overline\{)?(\d+)", g)] for g in re.findall(r"\(([^()]*)\)", s)]
nine, six = re.search(r"\| 4 \| 9 \| (.*?) \| (.*?) \|", cores), re.search(r"\| 3 \| 20, 15, 14 .*? \| 6 \| (.*?) \| (.*?) \|", cores)
wide = re.search(r"inner additions are (.*?), and the lines (.*?)\. In the first kind", spec)
CHAIN = {d: (terms(m[1]), terms(m[2])) for d, m in ((9, nine), (6, six), (20, wide))}
src = (TOP / "code" / "nunatak-cores" / "src" / "profile.rs").read_text()
built = lambda name: [[(int(a), int(b)) for a, b in re.findall(r"\((\d+), (-?1)\)", r)] for r in re.search(r"const %s: .*?= \[\n(.*?)\n\];" % name, src, re.S)[1].split("\n")]
say(all(sum(CHAIN[d], []) == built(n) for d, n in ((9, "FOUR"), (6, "SPARE_THREE"), (20, "WIDE_EIGHT"))), "the three chains of the specifications are those of the crate")


def matrix(D, chain):
    """The rows of E, and n_c: a complement maps x to -x - 1."""
    words = [([int(i == j) for j in range(D)], 0) for i in range(D)]
    join = lambda t: ([sum(s * words[w][0][j] for w, s in t) for j in range(D)], sum(s * words[w][1] - (s < 0) for w, s in t))
    for t in chain[0]:
        words.append(join(t))
    return [join(t)[0] for t in chain[1]], [-join(t)[1] for t in chain[1]]


def det(m):
    return 1 if not m else sum((-1) ** j * x * det([r[:j] + r[j + 1:] for r in m[1:]]) for j, x in enumerate(m[0]) if x)


def weight(E):
    """A word of least weight vanishes on k - 1 independent columns, and its coefficients are their minors."""
    k, best = len(E), len(E[0])
    for cols in combinations(range(len(E[0])), k - 1):
        y = [(-1) ** i * det([[E[r][c] for c in cols] for r in range(k) if r != i]) % q for i in range(k)]
        if any(y):
            best = min(best, sum(sum(a * r[c] for a, r in zip(y, E)) % q != 0 for c in range(len(E[0]))))
    return best


def ranges(E, nc, b):
    cell = 2 ** (23 - b)
    both = [(sum(x for x in r if x > 0), -sum(x for x in r if x < 0), c) for r, c in zip(E, nc)]
    return [(up((p + m * cell) * 2 ** b - c * q, 2 ** b) + 16, up((p * cell + m) * 2 ** b + (c - 1) * q, 2 ** b)) for p, m, c in both]


def add(cols, ones):
    """Algorithm 1 of the specification of Nunatak on cores, on lanes of bits."""
    cols, n = [list(c) for c in cols], len(cols)
    for i in range(n - 2):
        while len(cols[i]) > 1:
            x, y, z = (cols[i][:3] + [None])[:3]
            cols[i] = cols[i][3:] + [x ^ y ^ (z or 0)]
            cols[i + 1].append(x & y if z is None else (x ^ z) & (y ^ z) ^ z)
    c = cols[n - 2]
    if len(c) > 1:
        cols[n - 1].append(reduce(xor, (c[j] & reduce(xor, c[:j]) for j in range(1, len(c)))))
    return [reduce(xor, c, 0) for c in cols]


def late(cols):
    """The same algorithm on rounds: a kept value stands one round after its wires, and a sum with its last operand."""
    cols, n = [list(c) for c in cols], len(cols)
    for i in range(n - 2):
        while len(cols[i]) > 1:
            first = [cols[i].pop(cols[i].index(min(cols[i]))) for _ in range(min(3, len(cols[i])))]
            cols[i].append(max(first))
            cols[i + 1].append(max(first) + 1)
    if len(cols[n - 2]) > 1:
        cols[n - 1].append(max(cols[n - 2]) + 1)
    return [max(c) for c in cols]


def rounds(D, chain, b, r2, f):
    """The last round of a batch of attempts on new blocks before its check: inputs in round 1, the cut in round 2, tags after the top, the link up to round 5."""
    words, b2 = [[1] * (b + 4) for _ in range(D)] + [[0] * (b + 4)] * (len(chain[1]) == 1), r2 - 4
    run = lambda t: late([[words[w][i] for w, _ in t] for i in range(b + 4)])
    for inner in chain[0]:
        words.append(run(inner))
    d = [max(x) for x in zip(*map(run, chain[1]))]
    y, carry = d[b - b2:b], None
    for i in range(0, b2, 2):
        here = max(max(y[i:i + 2]) + (i + 1 < b2), 2)
        carry = here if carry is None else max(here, carry) + 1
    return max(max(late([[d[b + e]] + [0] * (f + 1) + [carry] * (e == 0) for e in range(4)])) + 1, 5)


plane = lambda v, i: sum((x >> i & 1) << l for l, x in enumerate(v))
lane = lambda w, l: sum((x >> l & 1) << i for i, x in enumerate(w))


def lifts(D, chain, b, r2, f, lanes=500):
    """Algorithm 2 and steps 6 and 7 of Algorithm 3 there, on any preimages, near the cut: the least lift of each line, and the largest less q."""
    ones, b2, out = (1 << lanes) - 1, r2 - 4, []
    for t, row in zip(chain[1], matrix(D, chain)[0]):
        J, u, at = [rng.randrange(2 ** r2) for _ in range(lanes)], [[rng.randrange(16) for _ in range(lanes)] for _ in range(f + 1)], next(i for i, x in enumerate(row) if abs(x) == 1)
        B = [[rng.choice([rng.randrange(2 ** 23), rng.randrange(2 ** b) << (23 - b), (rng.randrange(1, 2 ** b + 1) << (23 - b)) - 1]) for _ in range(lanes)] for _ in range(D)]
        for l in range(lanes):      # one summand puts the residue within 300 of the cut
            x = row[at] * (rng.randrange(-300, 300) - 16 * ((q - 1) >> r2) * J[l] - sum(a * (v[l] - (v[l] >> 10)) for i, (a, v) in enumerate(zip(row, B)) if i != at)) % q
            B[at][l] = rng.choice([y for y in (x + x // 1023 - 1, x + x // 1023) if 0 <= y < 2 ** 23 and y - (y >> 10) == x])
        xi = [[x - (x >> 10) for x in v] for v in B]
        words = [[plane(v, i) for i in range(23 - b, 23)] + [plane([-x % 16 for x in y], i) for i in range(4)] for v, y in zip(B, xi)]
        run = lambda t: add([[words[w][i] ^ (ones if s < 0 else 0) for w, s in t] for i in range(b + 4)], ones)
        for inner in chain[0]:
            words.append(run(inner))
        d = run(t)
        y, j, carry = d[b - b2:b], [plane(J, i) for i in range(b2)], None
        for i in range(0, b2, 2):
            if i + 1 < b2:
                s = y[i] & y[i + 1] ^ j[i + 1] & y[i]
                g, p = j[i] & s ^ j[i + 1] & y[i + 1], s ^ j[i] & (y[i + 1] ^ j[i + 1])
            else:
                g, p = j[i] & y[i], y[i] ^ j[i]
            carry = g if carry is None else p & carry ^ g
        W, n = add([[d[b + e]] + [plane(v, e) for v in u] + [carry] * (e == 0) for e in range(4)], ones), []
        for l in range(lanes):
            x, w1 = (sum(a * v[l] for a, v in zip(row, xi)) + 16 * ((q - 1) >> r2) * J[l]) % q, (lane(W, l) + (J[l] >> b2)) % 16
            X = x + q * ((sum(v[l] for v in u) - x) % 16)      # q is 1 modulo 16
            n.append((X - q * w1 + 8 * q) % (16 * q) - 8 * q)
        out.append((min(n), max(n) - q))
    return out


A = [1, 6]
while len(A) < 14:
    A.append(7 * A[-1] - A[-2])


def noise(k, h):
    """For both parts m, the last weight, whether the conditions of the lemma on samplers hold, and the logarithm of the factor."""
    out = []
    for want, most in ((170 * (k * q) ** 2 + 3200 * 1183 ** 2 * 2 ** 34, 11), (100 * 1200 ** 2, 3)):
        least = up(want, 17424 * h)
        m = max(i for i in range(14) if sum(x * x for x in A[:i]) < least)
        last = isqrt(least - sum(x * x for x in A[:m]) - 1) + 1
        steps = [mpf("13.2") / sqrt(1 + mpf(x * x) / sum(y * y for y in A[:i])) for i, x in enumerate(A[1:m] + [last], 1)]
        good = m <= most and last <= A[m] and min(steps) > mpf("1.9258") and 17424 * h * (sum(x * x for x in A[:m]) + last * last) >= want
        out.append((m, last, good, (m + 1) * mpf(2) ** mpf("-104.04") + sum(mpf("2.0001") * exp(-2 * pi ** 2 * s * s) for s in steps)))
    return out


rows = []
for head, kappa, b, r, r2, k, lines, D in re.findall(r"\n\| (\d[^|]*of[^|]*) \| (\d+) \| (\d+) \| (\d+), (\d+) \| (\d+) \| (\d+), ([^|]*) \|", spec):
    for ts, N, f in re.findall(r"([\d or]+) of (\d+), (\d+)", head):
        rows += [(int(T), int(N), int(f), int(kappa), int(b), int(r), int(r2), int(k), int(lines), int(D) if D.isdigit() else int(f)) for T in re.findall(r"\d+", ts)]


def test(T, N, f, kappa, b, r, r2, k, lines, D):
    chain = CHAIN[D] if lines > 1 else ([], [[(i, 1) for i in range(f + 1)]])
    E, nc = matrix(D + (lines == 1), chain)
    field, rg, ns = 4 if N + kappa - 1 == 3 else 16 if N + kappa - 1 <= 15 else 256, ranges(E, nc, b), noise(k, T - f)
    opens = []
    for nB in (1, 2, 3):
        n, runs = 1536 // nB, [{(i + j) % T for j in range(T // 2 + 1)} for i in range(T)]
        size = [(i + 1) * n // T - i * n // T for i in range(T)]
        opens.append(T == f + 1 or min(size) > 0 and min(len(x) for x in runs) > f and all(any({i, j} <= x for x in runs) for i, j in combinations(range(T), 2))
                     and min(nB * sum(s for s, x in zip(size, runs) if j in x) for j in range(T)) >= 768)
    narrow = [(list(range(T, N)) + [(turn + i) % T for i in range(T)][start:])[:f + 1] for turn in range(T) for start in (0, f)]
    places = min(min(l * g + min((s + 1) * up(g, kappa), g), n) - l * g - s * up(g, kappa) for n in (1536, 768, 512) for g in [up(n, lines)] for l in range(lines) for s in range(kappa))
    last = rounds(D, chain, b, r2, f)
    checks = {"kind": T == f + 1 and N == 2 * f + 1 or T == 2 * f + 1 <= N,
              "slots": (kappa == 1 and N == 2 * f + 1 or kappa == f + 1 and N == 3 * f + 1 and T == 2 * f + 1) and N + kappa <= field,
              "seeds": N <= 25 and comb(N, f) < 2 ** 22 and comb(N, f) * (2 ** 26 - 1) + 8 < P,
              "cells": 5 <= r <= 13 and 4 < r2 <= min(r, b + 4) and (q - 1) % 2 ** r == 0,
              "code": len(E) == lines and (lines > 1 or D == f) and D <= N and {x for y in E for x in y} <= {0, 1, -1} and weight(E) > f,
              "numbers": 128 * D * max(nB * up(1536 // nB, lines) for nB in (1, 2, 3)) < 2 ** 20,
              "openers": all(opens),
              "panels": 2 * f + 1 <= N and f + 1 <= T and all(len(set(x)) == f + 1 for x in narrow),
              "lanes": places > 0,
              "rounds": last < 64,
              "lifts": all(-lo <= x and y < hi for (lo, hi), (x, y) in zip(rg, lifts(D + (lines == 1), chain, b, r2, f))),
              "noise": k in (320, 384, 480) and all(x[2] for x in ns) and 1280 * ns[0][3] + 1536 * ns[1][3] < mpf(2) ** -89}
    share = sum(log2(1 - (lo + hi + 32 * 196) / q) for lo, hi in rg) * 1536 / lines
    return [x for x, v in checks.items() if not v], "%d | %d, %d; %d | %s | %.2f | %s | %d, %d" % (kappa, lines, D, weight(E), rg, 2 ** share, [x[:2] for x in ns], places, last)


for x in rows:
    bad, text = test(*x)
    say(not bad, "%d of %d, %d | %s%s" % (*x[:3], text, "".join(" " + y for y in bad)))
say(len(rows) == 10 and "code" in test(9, 13, 5, 5, 18, 10, 10, 480, 3, 9)[0] and "slots" in test(3, 4, 1, 3, 18, 10, 9, 480, 1, 1)[0], "ten rows; controls: the chain on nine dealers at f = 5 and three slots among four are refused")
coin = [50] * 29 + [51] * 11 + [47]      # two rounds of products, 47 carries, the choice, and one more where the top bit clears
kit = max(late([[max(2, i + 1), coin[i]] for i in range(41)])[35:]) + 3
say(kit < 256, "the places of a kit end by round %d" % kit)
width = lambda m, a: 13.2 * (sum(x * x for x in A[:m]) + a * a) ** 0.5
print("     widths of the chains by scale and T - f: " + ", ".join("%d; %d: %.0f, %.0f" % (k, h, width(*x[0][:2]) / 2 ** 17, width(*x[1][:2])) for k, h in sorted({(y[7], y[0] - y[2]) for y in rows}) for x in [noise(k, h)]))
seen = lifts(20, CHAIN[20], 19, 10, 8, 4000)
say(all(y > 0 for x, y in seen) and any(x < 0 for x, y in seen), "control: on 20 dealers lifts do leave [0, q); the least, and the largest less q, by line: %s" % seen)

print("\n3. Gates, on all inputs or on lanes of random bits")
claims = lambda B, a: [(a >> e ^ B >> 10 + e ^ B >> e) & 1 for e in range(4)]
say(all((all(o[e] == (1 ^ h >> e - 1 & 1 ^ o[e - 1]) & (l >> e - 1 & 1 ^ o[e - 1]) ^ o[e - 1] for e in (1, 2, 3))) == (a == (h - l) % 16)
        for h, l, a in product(range(16), repeat=3) if not (a ^ h ^ l) & 1 for o in [claims(h << 10 | l, a)]), "the three claims of a dealer hold exactly for a = -gamma(B) modulo 16")
data = (TOP / "code" / "serac" / "src" / "tables" / "data.rs").read_text()
const = {k: eval(v) for k, v in re.findall(r"const (\w+): \[.*?\] = (\[.*?\]);", data, re.S)}


def normal(values):
    out = list(values)
    for i in range(len(out).bit_length() - 1):
        out = [x ^ (out[j ^ 1 << i] if j >> i & 1 else 0) for j, x in enumerate(out)]
    return out


def products(bits, ones):
    """Step 1 of Algorithm 1: the lowest 1, 2 or 4 factors, the most that lie under d, times the others."""
    out = [ones]
    for a in range(1, 2 ** len(bits)):
        own = [i for i in range(len(bits)) if a >> i & 1]
        cut = sum(1 << i for i in own[:max([x for x in (1, 2, 4) if x < len(own)] + [0])])
        out.append(out[cut] & out[a ^ cut] if cut else bits[own[0]])
    return out


def draw(cells, index, fair, ones):
    """Steps 2 and 3: the last carry and the bits of the value."""
    pr, carry = products(index, ones), None
    form = lambda v: reduce(xor, (pr[a] for a, x in enumerate(normal(v)) if x), 0)
    for k, y in enumerate(fair):
        tau = form([t >> k & 1 for t, _ in cells])
        carry = y & tau if carry is None else (y ^ carry) & (tau ^ carry) ^ carry
    return carry, [carry & (index[i] ^ form([a >> i & 1 for _, a in cells])) ^ form([a >> i & 1 for _, a in cells]) for i in range(len(index))]


lanes = 3000
ones, bits = (1 << lanes) - 1, lambda n: [rng.getrandbits(lanes) for _ in range(n)]


def near(cells, t):
    """Indices, and fair bits whose complements lie at, beside or far from the threshold."""
    j = [rng.randrange(len(cells)) for _ in range(lanes)]
    z = [min(max(cells[x][0] + rng.choice([-1, 0, 1, rng.randrange(-2 ** t, 2 ** t)]), 0), 2 ** t - 1) for x in j]
    return j, z, [plane(j, i) for i in range(len(cells).bit_length() - 1)], [plane(z, k) ^ ones for k in range(t)]


good = True
for cells, t in [(const["NONCE"], 60)] + [(c, 47) for k in const["DIGITS"] for c in k] + [([(x, 0)], 47) for x in const["TOP"]]:
    j, z, index, fair = near(cells, t)
    carry, v = draw(cells, index, fair, ones)
    good &= all((carry >> l & 1) == (z[l] < cells[j[l]][0]) and lane(v, l) == (j[l] if z[l] < cells[j[l]][0] else cells[j[l]][1]) * (len(cells) > 1) for l in range(lanes))
say(good and 1 + sum(map(len, const["DIGITS"])) + len(const["TOP"]) == 34, "Algorithm 1 on all 34 tables keeps the index under its threshold and else takes the alias")
beta, e, E = bits(41), bits(41), bits(41)
carry, cols = e[0] & beta[0], [[beta[0] ^ e[0], E[0]]]
for i in range(1, 41):
    cols.append([beta[i] ^ carry ^ e[i], E[i]])
    carry = beta[i] & carry ^ e[i] & (beta[i] ^ carry)
o = add(cols, ones)
pr, top = products(o[35:], ones), [(lane(beta, l) + lane(e, l) + lane(E, l)) % 2 ** 41 for l in range(lanes)]
arc = lambda j0: reduce(xor, (pr[a] for a, x in enumerate(normal([int((j - j0) % 64 <= 32) for j in range(64)])) if x), 0)
say(all(lane(o, l) == top[l] for l in range(lanes)) and all(arc(j0) == plane([((x >> 35) - j0) % 64 <= 32 for x in top], 0) for j0 in range(64)), "steps 5 and 6 of a kit give beta + e + E modulo 2^41, and each arc of 33 cells is a sum of 1 and the 63 products")


def below(x, y, n):
    nodes = [(1 - (x >> i & 1), x >> i & 1) if y >> i & 1 else (0, 1 - (x >> i & 1)) for i in range(n)]
    while len(nodes) > 1:
        nodes = [(h[1] * l[0] + h[0], h[1] * l[1]) for l, h in zip(nodes[::2], nodes[1::2])] + nodes[len(nodes) // 2 * 2:]
    return nodes[0][0]


test_bit = lambda Y, y, R: (lambda D: below(R, D + 1, 49) - below(R, (D - y) % P, 49) + (D < y))((Y + R) % P)
say(all(below(x, 329, 9) == (x < 329) for x in range(512)) and all(test_bit(Y, y, R) == (Y <= y) for y in (9125, 10212485) for Y in (0, y - 1, y, y + 1, 2 ** 36 - 1) for R in [0, 1, y, 329 * 2 ** 40 - 1] + [rng.randrange(329 * 2 ** 40) for _ in range(40)]),
    "trees compare, and b_i is 1 exactly if Y_i is at most y_i")
root = lambda th, n: next(x for x in range(0, 2 ** n, 2) if (x * x + x - th) % 2 ** n == 0)
good = True
for _ in range(300):      # four lifted bits modulo 16, 8, 4 and 2, held modulo 16, on any even replies
    rho, told = [rng.randrange(16) for _ in range(4)], [2 * rng.randrange(max(2 ** (3 - i), 1)) % 2 ** (4 - i) for i in range(4)]
    both = [[x for x in range(16) if (x * x + x - r * r - r) % 2 ** (4 - i) == 0] for i, r in enumerate(rho)]
    sums = {}
    for pick in product(*both):
        sums.setdefault(sum((x & 1) << i for i, x in enumerate(pick)), set()).add(sum((x - root(th, 4)) * pow(-1 - 2 * root(th, 4), -1, 16) << i for i, (x, th) in enumerate(zip(pick, told))) % 16)
    good &= len(sums) == 16 and all(len(v) == 1 for v in sums.values()) and len(set().union(*sums.values())) == 16
say(good, "a number of lifted bits is one to one in their parities on any even replies, and reads no higher digit")

print("\n4. Tables of the crate against the masses of the proof")


def masses(cells, t):
    m = [0] * len(cells)
    for j, (th, a) in enumerate(cells):
        m[j], m[a] = m[j] + th, m[a] + 2 ** t - th
    return m


w = [exp(-mpf(x * x) / 18) for x in range(200)]
want = [int(2 * x / (2 * sum(w) - 1) * 2 ** 65) for x in w[1:32]]
say(masses(const["NONCE"], 60) == [2 ** 65 - sum(want)] + want and all(t < 2 ** 60 for t, _ in const["NONCE"]), "the nonce: masses of 1 to 31 rounded down to multiples of 2^-65, and the rest at 0")
for i, k in enumerate((320, 384, 480)):
    unit, good = mpf(2 ** 34) / (9 * k * q) / 2 ** 41, len(const["DIGITS"][i]) == 10
    for g, cells in enumerate(const["DIGITS"][i]):
        w = [exp(-unit * j * 16 ** g) for j in range(16)]
        want = [int(x / sum(w) * 2 ** 51 + mpf(1) / 2) for x in w[1:]]
        good &= masses(cells, 47) == [2 ** 51 - sum(want)] + want and all(t < 2 ** 47 for t, _ in cells)
    say(good and const["TOP"][i] == int(exp(-unit * 2 ** 40) * 2 ** 47 + mpf(1) / 2), "the coin at the scale %d: ten digits and the top bit" % k)
cells = list(const["NONCE"])
cells[3] = (cells[3][0] + 1, cells[3][1])
say(masses(cells, 60) != masses(const["NONCE"], 60), "control: one threshold raised by one changes the masses")

print("\n5. Terms, as base-2 logarithms")
K2, F11, P6 = Fr(1, 2 ** 256), Fr(1, q ** 11), Fr(1, P ** 6)
call = {"attempts": 14 * (K2 + F11), "nonces and kits": 28 * K2, "key generation": 14 * (K2 + F11 + P6)}
say(max(call.values()) < Fr(1, 2 ** 249), "a call of the chain: " + ", ".join("%s %.2f" % (k, lg(v)) for k, v in call.items()))
link = Fr(1, q ** 9) + Fr((q + 1) * 2 ** 43, 2 ** 256 - 1)
say(lg(link) < -189.9, "a link: %.2f" % lg(link))
nodes = lambda n: 0 if n == 1 else 2 * (n // 2) + nodes((n + 1) // 2)
check = lambda size, N, levels: size * (14 * levels + 1 + 3 * N)
count = {"a kit, modulo P": 1 + 6 + 6 * 5 + 6, "an attempt, modulo q": max(nB * up(1536 // nB, x[8]) * (x[9] + 1) + 9 * x[9] + 11 * x[0] + 11 * x[1] for x in rows for nB in (1, 2, 3)),
         "key generation, modulo P": 2 * 2568 + 196 + 129 + 12 * nodes(9) + 4 * nodes(49) + check(6, 25, 6), "modulo q": 2 * 3080 + 2 * 9 * 256 * 11 + check(11, 25, 6)}
say(count["a kit, modulo P"] <= 64 and count["an attempt, modulo q"] < 2 ** 13 and count["key generation, modulo P"] < 2 ** 13 and count["modulo q"] < 2 ** 16, "strings with spares under one seed: " + ", ".join("%s %d" % x for x in count.items()))
most = {"a kit": 43 * miss["P"], "an attempt": 2 ** 13 * miss["q"], "a run": 2 ** 13 * miss["P"] + 2 ** 16 * miss["q"]}
say(count["a kit, modulo P"] == 43 and 25 * max(most["a kit"], most["an attempt"]) < Fr(2 ** 6, 2 ** 265) and 25 * most["a run"] < Fr(2 ** 13, 2 ** 265),
    "25 times the chance that spares run out, against -259 for a kit or an attempt and -252 for a run: " + ", ".join("%s %.1f" % (k, lg(25 * v)) for k, v in most.items()))
print("     a second form on all four bytes of a piece: " + ", ".join("%.1f at the scale %d" % (lg(Fr(49 * 2 ** 15 * 2 ** 34, 9 * k * q * P)), k) for k in (384, 480)))
gone = Fr(2 ** 23 - q, 2 ** 23)
fill = 30 * sum(comb(336, j) * gone ** j * (1 - gone) ** (336 - j) for j in range(81, 337))
out = sum(comb(n + 8, 9) * Fr(1, m) ** 9 for n, m in ((2560, P), (3072, q), (188, P)))
print("     an honest key generation stops: spares run out %.0f, ExpandA runs out %.0f, fewer than two candidates pass %.1f" % (lg(out), lg(fill), lg(Fr(183, 512) ** 12 + 12 * Fr(329, 512) * Fr(183, 512) ** 11)))
for name, sets in (("two hidden seeds", 2), ("all 1,081,575 seeds", comb(25, 8))):
    print("     the term for spares at 2^70 attempts and kits and 2^30 runs, %s: %.1f" % (name, lg(sets * Fr(2 ** 6 * 2 ** 70 + 2 ** 13 * 2 ** 30, 2 ** 265))))
