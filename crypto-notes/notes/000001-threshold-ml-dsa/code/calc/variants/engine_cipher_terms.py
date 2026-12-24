"""Checks and figures of proofs/seed-engine-cipher.md.

Run: python3 engine_cipher_terms.py      (about a minute)
Part 1 checks Lemmas 2 and 3 exactly on small domains. Parts 2 to 4 give base-2 logarithms.
Lengths of streams come from the counts of exact_seeds_costs.py and exact_slots_costs.py, with each input mask counted under each seed.
For batches these take 40 and 16 bits for a string, which hold twice the mean number of spare blocks. A whitened stream counts 2^31 numbers, also as calls of its reader.
"""
import sys
from collections import Counter
from fractions import Fraction as Fr
from itertools import permutations, product
from math import ceil, comb, lgamma, log, log2
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds: bad.append(name)


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def up(x): return "%.1f" % (ceil(x * 10 - 1e-9) / 10)


def written(base, pairs):
    """The cipher E^J of Lemma 2, by the walk."""
    to, back, out = dict(pairs), {v: u for u, v in pairs}, []
    for x in range(len(base)):
        if x in to: out.append(to[x]); continue
        y = base[x]
        while y in back: y = base[back[y]]
        out.append(y)
    return tuple(out)


def marked(m, n):
    """Lists of n blocks on m values under marks, with their masses and whether a mark fell."""
    out = Counter()
    for base in permutations(range(m), n):
        def go(i, got, w, mark):
            if i == n: out[tuple(got), mark] += w; return
            if mark:
                for y in range(m): go(i + 1, got + [y], w / m, True)
                return
            go(i + 1, got + [base[i]], w * (1 - Fr(i, m)), False)
            for y in got: go(i + 1, got + [y], w / m, True)
        go(0, [], Fr(1, len(list(permutations(range(m), n)))), False)
    return out


print("1. Small cases")
m = 6
J, H = [(0, 3), (4, 0)], [(1, 5), (3, 1)]
all_ = list(permutations(range(m)))
check("the walk gives a permutation with the written values, and each one equally often", set(Counter(written(b, J + H) for b in all_).values()) == {len(all_) // 2})
check("writing two lists in turn gives the same cipher, in either order", all(written(written(b, J), H) == written(b, J + H) == written(written(b, H), J) for b in all_))
check("the two ciphers differ only at hidden inputs and at preimages of hidden values",
      all(x in (1, 3) or written(b, J)[x] in (5, 1) for b in all_ for x in range(m) if written(b, J)[x] != written(b, J + H)[x]))
check("control: they do differ outside the hidden inputs", any(written(b, J)[x] != written(b, J + H)[x] for b in all_ for x in (2, 5)))
got = marked(5, 3)
check("marked lists are independent blocks, and a mark falls exactly if two are equal",
      len(got) == 125 and set(got.values()) == {Fr(1, 125)} and all(mark == (len(set(l)) < 3) for l, mark in got))
check("the factor is 1 / Pr[no mark] = 25/12", 1 / sum(w for (_, mark), w in got.items() if not mark) == Fr(25, 12))

print("\n2. Tails")
worst = min((t * log(t / r) - t + r) / log(2) for r in (x / 4 for x in range(1, 40000)) for t in [2 * r + 256])
check("over twice the mean and 256 refusals: at most 2^-%.0f" % worst, worst > 460)
k, rate, among = 32, 3 / 1024, 2**20 + 256
two = (lgamma(among + 1) - lgamma(k + 1) - lgamma(among - k + 1)) / log(2) + k * 4 * log2(rate)
check("%d first spare blocks with no good string, among %d refusals: at most 2^%d" % (k, among, ceil(two)), two < -500)

sys.argv = sys.argv[:1]
S = {"__file__": str(HERE / "exact_slots_costs.py"), "__name__": "slots"}
src = (HERE / "exact_slots_costs.py").read_text().split('\nif __name__ == "__main__":')[0]
src = src.replace("share = (M - f) / M                                            #", "share = 1  #").replace("link=8 * link * (M - f)", "link=8 * link * M").replace("aes=sum(x * x for x in aes) / 2**14 / 2**129", "aes=aes")
exec(src, S)
OLD, SE, EG = S["OLD"], S["SE"], S["EG"]
SPARE, ATT, KEPT, GATES = 2 * 480, *[OLD["wave"](1)[i] for i in (0, 1, 4)]


def plain(code, M, a, y, gates):
    f, t = code[1], OLD["load"](code, OLD["MAIN"], True, a, y)
    x = SE["batch"](M, f, int(t["products"]), t["in_q"] + t["in_p"] + gates * 15360 * f + 620 * M)
    drawn = 40 * t["lines"] + 1.6 * t["in_p"] / f if EG.CODES[code].get("set") else t["in_q"] * 40 / 23 + t["in_p"] * 1.6
    return drawn + gates * 1536 * 50, t["kept"] + 16 * t["prod_p"] + t["in_q"] + t["in_p"] + 8 * x["parts"]["link"] * M, 8 * M * 400


def slots(M, f, k, K, m, gates): return S["Row"](M, f, k, K=K).batch(m, gates)["aes"]


def sigma(bits): return 1.01 * sum((b / 128 + SPARE) ** 2 for b in bits) / 2**129


RUN = lambda N: (128 * (52 + 34 + 20 + 58 + 94 + 16), 128 * (N * 18 + 32))      # masks and blinds of an attempt at their longest, and twice the mean of spare blocks
ROWS = [("2 of 3", 3, 1, (3, 1), 1), ("3 of 5", 5, 2, (5, 2), 1), ("any 7 of 10", 10, 3, (7, 3), 1), ("9 of 17", 17, 8, (17, 8), 1), ("13 of 25", 25, 12, (25, 12), 1), ("4 among 13, slots", 13, 4, None, 5), ("8 among 25, slots", 25, 8, None, 9)]
print("\n3. Classical, 2^128 calls. Priced: 2^64 signatures in batches of 32. Caps: 2^64 batches of 64 attempts, parts and gates, each attempt started")
print("row | sets | priced: streams, sigma, plain term, its part with no call, whitened term | caps: the same | batches at which the factor is 2 | the guess")
Q, out = 128, {}
for name, N, f, code, k in ROWS:
    L, row = log2(comb(N, f)), []
    for K, nb in ((32, None), (64, 64)):
        if nb is None:
            a = ceil(K / k) * k; nb = 64 + log2(ATT / a)
            b = plain(code, N, a, a * KEPT / ATT, a * GATES / ATT) if code else slots(N, f, k, K, ceil(ceil(K / k) * KEPT / ATT), a * GATES / ATT)
        else:
            a = 64; b = plain(code, N, 64, 64, 64) if code else slots(N, f, k, 64, ceil(64 / k), 64)
        each = sigma(b) + a * sigma(RUN(N)); n = L + nb + log2(3 + 2 * a); B = n + 31
        row.append((n, L + nb + log2(each), add(add(Q, n) + n - 256, n - 450), 2 * n - 256, add(add(Q, B) + B - 383, 2 * B - 383, n - 450), log2(log(2) / each) - L))
    out[name] = row
    print("%s | %.1f | %s | %s | %.1f | %.1f" % (name, L, *["; ".join(up(x) for x in r[:5]) for r in row], row[1][5], log2(sum(comb(N, j) for j in range(f + 1)))))
check("the largest batch has squares near 2^38 under one seed, as the specification counts: 2^%.1f" % log2(sigma(plain((25, 12), 25, 64, 64, 64)) * 2**129), 37 < log2(sigma(plain((25, 12), 25, 64, 64, 64)) * 2**129) < 39.5)
print("priced squares, summed over all seeds:", "; ".join("%s %s" % (name, up(r[0][1] + 129 - log2(1.01))) for name, r in out.items()))
print("2^64 of the largest batches at each of 25 callers, 13 of 25: the factor costs %.1f bits" % (25 * 2 ** out["13 of 25"][1][1] / log(2)))
check("the factor costs under 0.002 bit on all priced rows and under 0.2 at the caps", all(2 ** r[0][1] / log(2) < 0.002 and 2 ** r[1][1] / log(2) < 0.2 for r in out.values()))

print("\n4. Quantum queries, 2^128 of them: the square of the root term at depths 2^40 and 2^64, and the term beside it; priced | caps")
for name, r in out.items():
    w = ["%s, %s; %s" % (up(2 + 40 + Q + x[0] + 31 - 383), up(2 + 64 + Q + x[0] + 31 - 383), up(add(add(100, x[0] + 31) + x[0] + 31 - 383, 2 * (x[0] + 31) - 383))) for x in r]
    print("%s | whitened %s | %s | plain, priced, at depth 2^40: %s" % (name, *w, up(min(0, 2 + 40 + Q + r[0][0] - 256))))
x = 2 + 64 + Q + out["8 among 25, slots"][1][0] + 31 - 383
print("8 among 25, depth 2^64: the oracle terms of -49.3 in engine_quantum_terms.out become at most %s at the caps, with the pair taken twice" % up(2 * add(-49.3 / 2, 1 + x / 2)))
raise SystemExit(1 if bad else 0)
