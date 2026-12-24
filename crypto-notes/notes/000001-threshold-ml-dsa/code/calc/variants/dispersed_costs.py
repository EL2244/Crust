"""Numbers for proofs/generic-dispersed.md: weights of windows, the simulator's shift, bytes, moduli and work.

Run:  python3 dispersed_costs.py              prints the figures and checks each printed one
      python3 dispersed_costs.py --controls   changes the model; each check must then fail

N parties sit at consecutive integers around zero, f are corrupt, n = f + l answer, T approve.
Nothing here is measured. The counts and times of one evaluation, and the sizes of the scheme as proved, are read from bounds/feasible.out.
Cycles take a clock of 3 GHz. A share in a ring scheme has degree 32,768, the degree that bounds/feasible.py takes from the Homomorphic
Encryption Standard for moduli of this size, and the bits of P / B', with those of B' left out.
"""
import random
import re
import sys
from functools import lru_cache
from itertools import combinations
from math import ceil, comb, factorial, lcm, log2, prod
from pathlib import Path

import numpy as np

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def weight(nodes):
    """The sum of the sizes of the cleared weights of one window."""
    pi = [abs(prod(a - b for b in nodes if b != a)) for a in nodes]
    d = lcm(*pi)
    return sum(d // x for x in pi) * (2 if CONTROLS else 1)


@lru_cache(None)
def widest(f, gap):
    """W: the largest weight over windows of f + 1 nodes that skip at most gap nodes. A mirrored window has the same weight."""
    best = 0
    for rest in combinations(range(1, f + gap + 1), f):
        steps = (rest[0],) + tuple(b - a for a, b in zip(rest, rest[1:]))
        if steps <= steps[::-1]:
            best = max(best, weight((0,) + rest))
    return best


def climb(f, gap, tries=6000):
    """A search for a wide window where there are too many to list. It gives a lower bound on W."""
    rng, best = random.Random(1), 0
    for _ in range(4):
        nodes = set(rng.sample(range(f + gap + 1), f + 1))
        now = log2(weight(nodes))
        for t in range(tries):
            out, new = rng.choice(sorted(nodes)), rng.choice([x for x in range(f + gap + 1) if x not in nodes])
            other = log2(weight(nodes - {out} | {new}))
            if other >= now - 3 * (1 - t / tries) * rng.random():
                nodes, now = nodes - {out} | {new}, other
            best = max(best, now)
    return best


def shift_bound(N, f, l, serve=1):
    """Gamma of Lemma 1(3), also where one sharing serves several values."""
    tops = [(serve - 1 + j - j % serve, j % serve) for j in range(l)]
    return factorial(N - 1) // factorial(N - 1 - f) * sum(comb(f + u, u) * (N // 2) ** (u + j) for u, j in tops)


def shift_exact(N, f, l):
    """The largest sum of sizes of the shifts over all sets C of f nodes and all other nodes, in floating point."""
    nodes = np.arange(N) - N // 2
    sets = nodes[np.array(list(combinations(range(N), f)))].astype(float)
    h = np.zeros((len(sets), l))
    h[:, 0] = 1
    for k in range(f):  # complete symmetric polynomials, one variable at a time
        for j in range(1, l):
            h[:, j] += sets[:, k] * h[:, j - 1]
    best = 0.0
    for x in nodes:
        g = h.copy()
        for j in range(1, l):
            g[:, j] += x * g[:, j - 1]
        best = max(best, (np.abs(np.prod(x - sets, axis=1)) * np.abs(g).sum(axis=1)).max())
    return best


SIG, KEY, FLOOD = 8 * 3309, 256, 192


def out_bits(N, T, form, checks=0):
    return SIG + {"any": KEY * (N - T), "named": KEY, "open": 0}[form] + checks * N


def price(N, f, T, n, form, word=256, asked=None, checks=0, w=None, serve=1):
    """Bytes of one party (answer and token), polynomials, bits in a word and in a value, and bits of P / B'."""
    l, bits = n - f - serve + 1, out_bits(N, T, form, checks)
    polys = ceil(bits / (l * word))
    k = ceil(bits / (l * polys))
    w = w or widest(f + serve - 1, N - n)
    spare = (w * 17 // 16).bit_length()  # the least b - k with W / 2^(b - k) at most 16/17
    flood = 2 ** FLOOD * polys * shift_bound(N, f, l, serve) * k
    ratio = (2 ** (k + 1) * w * flood * 18).bit_length()
    mine = polys if asked is None else ceil(polys * n / asked)
    return ceil(mine * (k + spare) / 8) + (0 if form == "open" else KEY // 8), polys, k, k + spare, ratio


print("1. Windows and shifts")
cases = [(25, 8, 17), (25, 8, 25), (25, 8, 9), (25, 8, 10), (25, 8, 11), (25, 8, 13), (25, 12, 25), (25, 12, 19), (25, 16, 17)]
logs = {c: log2(widest(c[1], c[0] - c[2])) for c in cases}
for c in cases:
    print(f"   N = {c[0]}, f = {c[1]}, n = {c[2]}: W = 2^{logs[c]:.1f}, Gamma at most 2^{log2(shift_bound(c[0], c[1], c[2] - c[1])):.1f}")
check("W is 2^23.4 for any 17 of 25 at f = 8, and 2^42.3 at f = 16", [round(logs[c], 1) for c in ((25, 8, 17), (25, 16, 17))] == [23.4, 42.3])
check("W is 2^f when all answer", logs[25, 8, 25] == 8 and logs[25, 12, 25] == 12)
exact = shift_exact(25, 8, 9) * (2 ** 20 if CONTROLS else 1)
print(f"   largest shift over all sets of 8 among 25, nine values: 2^{log2(exact):.1f}")
check("the bound 2^77.2 of Lemma 1(3) holds for all 1,081,575 sets", exact <= shift_bound(25, 8, 9) and round(log2(shift_bound(25, 8, 9)), 1) == 77.2)
wide = climb(33, 33)
print(f"   67 of 100 at f = 33: a search finds a window of 2^{wide:.1f}")

print("\n2. Bytes of one party: answer and token; polynomials, bits in a word and in a value; bits of P/B'; the bound 3,159 B over n - f")
rows = {}
for name, args, kw in [
        ("17 of 25, f = 8, any T, 17 answer", (25, 8, 17, 17, "any"), {}),
        ("17 of 25, f = 8, named, 17 answer", (25, 8, 17, 17, "named"), {}),
        ("17 of 25, f = 8, named, 17 answer, words of 1,024", (25, 8, 17, 17, "named"), {"word": 1024}),
        ("17 of 25, f = 8, any T, 25 answer", (25, 8, 17, 25, "any"), {}),
        ("17 of 25, f = 8, named, 25 answer", (25, 8, 17, 25, "named"), {}),
        ("17 of 25, f = 8, any T, 9 answer", (25, 8, 17, 9, "any"), {}),
        ("17 of 25, f = 8, any T, one sharing, 17 take turns", (25, 8, 17, 9, "any"), {"asked": 17}),
        ("17 of 25, f = 8, any T, three sharings, 17 take turns", (25, 8, 17, 11, "any"), {"asked": 17}),
        ("17 of 25, f = 8, checks, sets of 10", (25, 8, 17, 10, "any"), {"checks": 128}),
        ("17 of 25, f = 8, checks, sets of 13", (25, 8, 17, 13, "any"), {"checks": 128}),
        ("17 of 25, f = 8, checks, sets of 17", (25, 8, 17, 17, "any"), {"checks": 128}),
        ("13 of 25, f = 12, any T, 25 answer", (25, 12, 13, 25, "any"), {}),
        ("13 of 25, f = 12, named, 25 answer", (25, 12, 13, 25, "named"), {}),
        ("13 of 25, f = 12, any T, 19 answer", (25, 12, 13, 19, "any"), {}),
        ("17 of 25, f = 16, no wrap", (25, 16, 17, 17, "open"), {}),
        ("17 of 25, f = 16, any T", (25, 16, 17, 17, "any"), {}),
        ("3 of 5, f = 1, any T, 3 answer", (5, 1, 3, 3, "any"), {}),
        ("3 of 5, f = 2, any T, 5 answer", (5, 2, 3, 5, "any"), {}),
        ("7 of 10, f = 3, any T, 7 answer", (10, 3, 7, 7, "any"), {}),
        ("67 of 100, f = 33, any T, 100 answer", (100, 33, 67, 100, "any"), {})]:
    rows[name] = price(*args, **kw)
    b, polys, k, bits, ratio = rows[name]
    honest = (25 if "checks" in kw else kw.get("asked", args[3])) - args[1]
    print(f"   {name}: {b} B; {polys}, {k}, {bits}; {ratio}; {3159 // honest - (8 * 32 if name.endswith(', 9 answer') else 0)} B")
sent = {name: r[0] for name, r in rows.items()}
check("17 answer: 468 B for any T, 440 B named, 413 B with long words", [sent[n] for n in list(sent)[:3]] == [468, 440, 413])
check("25 answer: 250 and 237 B at f = 8, 332 and 305 B at f = 12", [sent[n] for n in list(sent)[3:5] + list(sent)[11:13]] == [250, 237, 332, 305])
check("nine answer 4,120 B; turns take 2,222 and 920 B; 19 helpers and signers 623 B", [sent[n] for n in list(sent)[5:8] + list(sent)[13:14]] == [4120, 2222, 920, 623])
check("with check values 2,303, 926 and 515 B", [sent[n] for n in list(sent)[8:11]] == [2303, 926, 515])
check("unaided 3,874 and 4,204 B; small groups 1,735, 1,171 and 907 B; 110 B at 100", [sent[n] for n in list(sent)[14:]] == [3874, 4204, 1735, 1171, 907, 110])
check("P/B' of 554, 558, 1,300, 588 and 573 bits", [rows[n][4] for n in (list(rows)[0], list(rows)[1], list(rows)[2], list(rows)[11], list(rows)[14])] == [554, 558, 1300, 588, 573])
few = [price(25, 8, 17, 17, "any", serve=5), price(25, 8, 17, 16, "any", serve=3, asked=17), price(25, 8, 17, 17, "any", serve=2),
       price(25, 8, 17, 25, "any", serve=9), price(25, 12, 13, 25, "any", serve=7)]
print("   one, two and four sharings among 17; one among 25 at f = 8 and 12: " + ", ".join(f"{r[0]} B ({r[4]} bits)" for r in few))
check("846, 674, 529, 457 and 602 B with fewer sharings", [r[0] for r in few] == [846, 674, 529, 457, 602])
first = [price(*a, "open")[0] for a in ((25, 8, 17, 17), (25, 12, 13, 25), (25, 16, 17, 17))]
print(f"   two rounds: tokens first {first[0] + 32}, {first[1] + 32} and {first[2] + 32} B; tags {first[0] + 32 * 16} and {first[1] + 32 * 24} B")
check("tokens first 437, 300 and 3,906 B; tags 917 and 1,036 B", [x + 32 for x in first] + [first[0] + 512, first[1] + 768] == [437, 300, 3906, 917, 1036])
masked = ceil(ceil(112 * 9 / 17) * (255 + (2 * 10).bit_length() + CONTROLS) / 8) + 32
print(f"   one sharing under pairwise masks, nine named for each value: {masked} B")
check("1,982 B under masks", masked == 1982)

print("\n3. Reduced bases in place of windows")


def reduce(b):
    """Integral LLL with the factor 0.99."""
    n, dot = len(b), lambda u, v: sum(x * y for x, y in zip(u, v))
    d, lam, k, top = [1] * (n + 1), [[0] * n for _ in range(n)], 1, 0
    d[1] = dot(b[0], b[0])

    def size(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            b[k] = [x - q * y for x, y in zip(b[k], b[l])]
            lam[k][l] -= q * d[l + 1]
            for i in range(l):
                lam[k][i] -= q * lam[l][i]
    while k < n:
        if k > top:
            top = k
            for j in range(k + 1):
                u = dot(b[k], b[j])
                for i in range(j):
                    u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d[k + 1] = u
        size(k, k - 1)
        if 100 * d[k + 1] * d[k - 1] < 99 * d[k] ** 2 - 100 * lam[k][k - 1] ** 2:
            b[k], b[k - 1] = b[k - 1], b[k]
            for j in range(k - 1):
                lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
            l = lam[k][k - 1]
            new = (d[k - 1] * d[k + 1] + l * l) // d[k]
            for i in range(k + 1, top + 1):
                t = lam[i][k]
                lam[i][k] = (d[k + 1] * lam[i][k - 1] - l * t) // d[k]
                lam[i][k - 1] = (new * t + l * lam[i][k]) // d[k + 1]
            d[k], k = new, max(1, k - 1)
        else:
            for l in range(k - 2, -1, -1):
                size(k, l)
            k += 1
    return b


def reduced(N, f, S):
    """The largest sum of sizes in a reduced basis of the integer vectors on S that kill all degrees under f."""
    shifts = [[0] * r + [(-1) ** i * comb(f, i) for i in range(f + 1)] + [0] * (N - f - 1 - r) for r in range(N - f)]
    b = reduce([[x if i in S else x << N for i, x in enumerate(row)] for row in shifts])
    kept = [row for row in b if all(x == 0 for i, x in enumerate(row) if i not in S)]
    assert len(kept) == len(S) - f
    return log2(max(sum(map(abs, row)) for row in kept)) + 3 * CONTROLS


rng = random.Random(2)
sample = [reduced(25, 8, set(rng.sample(range(25), 17))) for _ in range(1000)]
lone = reduced(25, 8, set(range(16)) | {24})
big = [reduced(100, 33, set(rng.sample(range(100), 67))), reduced(100, 33, set(range(66)) | {99})]
print(f"   17 of 25: at most 2^{max(sample):.1f} on 1,000 random sets, 2^{lone:.1f} with one far party; 67 of 100: 2^{big[0]:.0f} and 2^{big[1]:.0f}")
est = [(price(25, 8, 17, 17, "any", w=int(2 ** lone))[0], price(25, 8, 17, 17, "named", w=int(2 ** lone))[0]), price(100, 33, 67, 67, "any", w=int(2 ** big[1]))[0], price(100, 33, 67, 67, "named", w=int(2 ** big[1]))[0]]
print(f"   at these weights: {est[0][0]} B, or {est[0][1]} B named, at 17 of 25; {est[1]} and {est[2]} B at 67 of 100")
check("2^13.7 with one far party, above all random sets", round(lone, 1) == 13.7 and max(sample) < lone)

print("\n4. False answers, approvals with no wrap, work and storage")
sets = [comb(25, n) / comb(17 + CONTROLS, n) for n in (9, 10, 13, 17)]
print("   sets to try in the mean, for 9, 10, 13 and 17 answers: " + ", ".join(f"{s:,.0f}" for s in sets))
print(f"   sets of 17 listed with no repeat: {(sets[3] + 1) / 2:,.0f} in the mean; at f = 12, {comb(25, 12):,} sets and {price(25, 12, 13, 13, 'any')[0]:,} B")
check("84, 168, 2,185 and 1,081,575", [round(s) for s in sets] == [84, 168, 2185, 1081575])


def covers(X):
    """Whether parties X fill, for each place p, the nine cyclic places from p on of some sorted set of 17 among 25."""
    upto = [0]
    for i in range(25):
        upto.append(upto[-1] + (i in X))
    need = 9 + CONTROLS
    return all(upto[p + 17] - upto[p] >= need for p in range(9)) and \
        all(any(upto[a] >= b and upto[25] - upto[a + 8] >= need - b for a in range(18)) for b in range(1, 9))


least = next(m for m in range(9, 18) if any(covers(set(X)) for X in combinations(range(25), m)))
print(f"   values shared out by a cyclic rule with no wrap: {least} parties fill all places, so {least - 8} honest approvals sign")
check("13 parties, so five honest approvals", least == 13)
generic = (Path(__file__).resolve().parent.parent / "bounds" / "feasible.out").read_text().replace(",", "")
whole, deep = map(int, re.search(r"(\d+) a signature (\d+) of them in sequence", generic).groups())
fast = float(re.search(r"CKKS on a CPU: (\d+) core-seconds", generic)[1])
proved = [tuple(map(float, x)) for x in re.findall(r"one level a round .* P (\d+) bits n (\S+) .* hash (\S+) core-seconds", generic)]  # at 128 and 192 bits
widened = [float(x) for x in re.findall(r"bits n \S+ 2\^(\S+) steps", generic)][1::2]  # steps of one evaluation where LWE keeps 192 bits
perms = {"any": 25 + 25, "named": 1 + 17 + 25}
gates = 9 * 32 * 17 * 32 + 8 * 256 + SIG
print(f"   more work: {perms['any']} or {perms['named']} permutations beside {whole:,}, and {gates:,} gates beside {24 * 6400:,} in a permutation")
check("under 0.2% more work", (perms["any"] + gates / 153600) / whole < (0.001 if CONTROLS else 0.002))
print(f"   depth of the new branch: 3 permutations (token key, token, stream) and {ceil(log2(17 * 8))} gates, beside {deep} permutations")
wide = rows["17 of 25, f = 8, any T, 17 answer"][4]
share = 32768 * wide / 8
print(f"   nine shares: {9 * share / 1e6:.0f} MB at ring degree 32,768 and {wide} bits; " + " to ".join(f"{9 * n * p / 8e9:.0f}" for p, n, _ in proved) + " GB as proved")
print(f"   eight further sharings: a dealer sends {8 * 16 * share / 1e6:.0f} MB if eight parties get seeds, or each party {(9 * 16 / 17 + 1) * share / 1e6:.0f} MB by extraction")
print(f"   one evaluation: 2^{log2(fast * 3e9):.1f} cycles on the faster scheme, 2^{log2(proved[0][2] * 1e10):.0f} word operations as proved")  # feasible.py counts 10^10 operations a second
eps = 1 / 16
c = (1 + eps) ** 2 / (4 * eps)
gap = min(eps * (1 - p / 1000) + c * (p / 1000) ** 2 * (0.9 if CONTROLS else 1) - p / 1000 for p in range(1001))
print(f"   eps = 1/16: c = {c:.2f}, loss on ML-DSA {log2(1 + eps):.2f} bit, level of the stream term at 2^64 messages {256 - 64 - log2(1 + eps + c):.1f} bits")
# The level is work over chance. The work is at least one evaluation a message. A trial of a key is one hash call, 2^18 gates in the
# model Gates of security/margins.md, so 2^12 word operations or cycles. As proved we take the dimension that keeps 192 bits.
TRIAL = 0 if CONTROLS else 12
room = 256 + TRIAL - log2(1 + eps + c)
honest = [128 + t - room for t in [log2(fast * 3e9)] + widened]
void = [(room - widened[1]) / 2] + [(room - log2(comb(25, 8)) - t) / 2 for t in widened]
print("   the stream term on the evaluations alone, at 2^64 messages: " + ", ".join(f"2^{x:.1f}" for x in honest) + " (faster scheme, one level a round, gate by gate)")
print(f"   it passes 1 at 2^{void[0]:.1f} messages gate by gate, and with the guess of 8 among 25 at 2^{void[1]:.1f} and 2^{void[2]:.1f}")
check("2^-88 and 2^-6; above 1 from 2^60 messages, and from 2^57 and 2^50 with the guess", [round(x) for x in honest[:2] + void] == [-88, -6, 60, 57, 50])
print(f"   keys of 34 bytes: {272 - 64 - log2(1 + eps + c):.1f} bits for {2 + 2 * 8 / 9:.0f} bytes more")
for size in (48, 56):  # adaptive form: 2^20 sets, and as many messages as steps
    print(f"   keys of {size} bytes: 2^{(8 * size - 20 - log2(1 + eps + c)) / 2:.1f} steps for {(size - 32) * 17 / 9:.0f} bytes more")
check("p <= eps (1 - p) + c p^2 on [0, 1]", gap > -1e-12)
print(f"   guessing the corrupt set: {log2(comb(25, 8)):.1f} and {log2(sum(comb(25, j) for j in range(9))):.1f} bits at f = 8, "
      f"{log2(comb(25, 12)):.1f} and {log2(sum(comb(25, j) for j in range(13))):.1f} at f = 12")
print(f"\n{count - len(failed)} of {count} checks hold")
sys.exit(0 if len(failed) == (count if CONTROLS else 0) else 1)
