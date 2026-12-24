"""Serac under adaptive corruption (proofs/serac-adaptive.md): losses, and four small exact tests with controls.

Run: python3 code/calc/variants/engine_adaptive_serac.py
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, exp, log, log2, pi, sqrt

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


# 1. Losses. Constants as printed in the static proof: Lemmas 3 and 4, with the widest circle (k = 320) and the highest pass rate (k = 480).
q = 8380417
P = 330 * 2 ** 17 * q + 1
L = 2 ** 17 / (9 * 320 * q / 2 ** 17)
B = 843 / (3 * 480 * q / 2 ** 17)
top = exp(-9.05 * B + 2.0 ** -17)
kappa = (1 + 2.0 ** -23) ** 1280 * (P / (329 * 2 ** 40)) ** 2


def loss(level, cells=1, eps_t=2.0 ** -41.5, keys=True):
    eps = eps_t + 2.0 ** -69.5 + 2 * 2.0 ** -68.7 + 2.0 ** -100
    best = min((2.0 ** 65 * 1.01 * (2 * a * 2.0 ** -81.5 + 2.0 ** -68.7 + a * eps * eps * (1 + top / (2 * (1 - top)))) / log(2)
                + (level + log2(cells)) / a, a) for a in range(2, 1025))
    return best[0] + (log2(kappa) + 2.0 ** -17 / log(2) if keys else 0), best[1]


print("1. Bits lost on key-only forgery, beside log2 n_key")
s128, s192 = loss(128, keys=False)[0], loss(192, keys=False)[0]
check(f"control: the static loss is {s128:.3f} and {s192:.3f}, printed as 0.31 and 0.38", s128 < 0.31 and s192 < 0.38 and s128 > 0.30 and s192 > 0.36)
print("   T of N, f | guess: the sum, and log2 of the far end times it | this proof at 2^-128, 2^-192 (order) | static")
for T, N, f in ((3, 5, 2), (5, 7, 2), (7, 10, 3), (5, 9, 4), (9, 13, 4), (9, 17, 8), (17, 17, 8), (17, 25, 8), (9, 25, 8), (13, 25, 12), (25, 25, 12)):
    g = log2(sum(comb(N, j) for j in range(f + 1)))
    a, b = loss(128, comb(N, f)), loss(192, comb(N, f))
    print(f"   {T} of {N}, {f} | {g:.2f}, {g + 68 - 167 + 0.01:.2f} | {a[0]:.4f} ({a[1]}), {b[0]:.4f} ({b[1]}) | {loss(128)[0]:.4f}, {loss(192)[0]:.4f}")
wide = 2.0 ** -41.5 + L / 2 ** 42 + 24.5 * L / P
print(f"   with no moving piece for the coin, eps_t is 2^{log2(wide):.1f}, and 13 of 25 loses {loss(128, comb(25, 12), wide)[0]:.3f}, {loss(192, comb(25, 12), wide)[0]:.3f}")
print(f"   early answers: 25 answers at 2^-255 and 2^-289 give 2^{log2(25 * (2.0 ** -255 + 2.0 ** -289)):.1f} a kit")
print("   a set B with T - f members in each signer set, all sets of T admitted: |B| and log2 C(N, f) / C(N - |B|, f)")
for T, N, f in ((3, 5, 2), (9, 17, 8), (17, 25, 8), (25, 25, 12)):
    b = N - T + (T - f)
    print(f"   {T} of {N}, {f} | {b}, {log2(comb(N, f) / comb(N - b, f)):.1f}")
print("   one fixed set, log2 C(T, f):", {f"{T} of {N}": round(log2(comb(T, f)), 1) for T, N, f in ((3, 5, 2), (9, 17, 8), (17, 25, 8), (13, 25, 12))})
ends = lambda n, a: (1280 * log2(1 + 2.0 ** -23 * (2.0 ** (a - 1) - 1)) + log2(n) + 128) / a
print("   e from all pieces, plus or minus 4: bits lost at 2^-128 (order)", {f"{f} of {N}": min((round(ends(comb(N, f), a), 1), a) for a in range(2, 40)) for N, f in ((5, 2), (17, 8), (25, 8), (25, 12))})
last = 2 * exp(-2 * pi ** 2 * 13.2 ** 2 / 37)
chain = lambda step: (1280 * 12 + 1536 * 4) * 2.0 ** -104.04 + (1280 * 10 + 1536 * 2) * 2.0 ** -104.6 + (1280 + 1536) * step
check(f"the step with weight 6 costs 2^{log2(last):.1f}, so an attempt costs 2^{log2(chain(last)):.2f}; control: at 2^-104.6 it is 2^{log2(chain(2.0 ** -104.6)):.2f}", chain(last) < 2.0 ** -89 < chain(2.0 ** -104.6))

# 2. Coins behind a chain. A chain e = g1 + a2 g2 + a3 g3 from a cut table; draw e first, then g3, g2, and solve g1.
print("\n2. Coins behind a chain: largest ratio of real to explained mass, against the factor of the lemma")


def normal(s, x):
    return exp(-x * x / (2 * s * s)) / (s * sqrt(2 * pi))


def chain(s, cut, weights):
    table = {g: normal(s, g) for g in range(-cut, cut + 1)}
    total = sum(table.values())
    draw = max(1 / total, 1)
    widths = [s * sqrt(sum(w * w for w in weights[:i + 1])) for i in range(len(weights))]
    ripple = [1 + 2 * sum(exp(-2 * pi * pi * (s * widths[i - 1] / widths[i]) ** 2 * k * k) for k in range(1, 9)) for i in range(1, len(weights))]
    worst = 0
    for gs in product(table, repeat=len(weights)):
        v = sum(w * g for w, g in zip(weights, gs))
        real, sim = 1.0, normal(widths[-1], v)
        for g in gs:
            real *= table[g] / total
        for i in range(len(weights) - 1, 0, -1):
            norm = sum(normal(s, g) * normal(widths[i - 1], v - weights[i] * g) for g in range(-60, 61))
            sim *= normal(s, gs[i]) * normal(widths[i - 1], v - weights[i] * gs[i]) / norm
            v -= weights[i] * gs[i]
        worst = max(worst, real / sim)
    bound = draw ** len(weights)
    for r in ripple:
        bound *= r
    return worst, bound


w, b = chain(2.0, 7, (1, 2, 3))
check(f"weights 1, 2, 3: {w:.6f} against {b:.6f}", w <= b * (1 + 1e-9) and b < 1.01)
w, b = chain(2.0, 7, (1, 9, 3))
check(f"control, weights 1, 9, 3: the ratio is {w:.3f}, far from 1", w > 1.5)

# 3. The move of the key. Three holders, one falls, pieces in [0, W), s in [-1, 1]. The adversary sees e and picks its victim j by any rule,
# and then sees the pieces of the two sets without j. We compare masses of (s, e, j's two pieces) for each j, which covers each rule.
print("\n3. The opened sum e = s + r with integer pieces: largest ratio of real to simulated mass")
W, S = 6, (-1, 0, 1)


def real(s, e, two):
    return Fr(1, 3) * Fr(1, W * W) * (Fr(1, W) if 0 <= e - s - sum(two) < W else 0)


def moving(s, e, two):  # e is two pieces plus a uniform value on W + 2 points; a fall is given these two pieces
    return Fr(1, 3) * Fr(1, W * W) * (Fr(1, W + 2) if -1 <= e - sum(two) < W + 1 else 0)


def plain(s, e, two):  # e is the sum of a run on another key
    return Fr(1, 3) * Fr(1, W * W) * sum(Fr(1, 3 * W) for t in S if 0 <= e - t - sum(two) < W)


cases = [(s, e, two) for s in S for e in range(-1, 3 * W) for two in product(range(W), repeat=2) if real(s, e, two)]
check(f"a piece that moves: {max(real(*c) / moving(*c) for c in cases)}, the factor (W + 2) / W", max(real(*c) / moving(*c) for c in cases) == Fr(W + 2, W))
check(f"control, a run on another key: {max(real(*c) / plain(*c) for c in cases)}, the number of values of s", max(real(*c) / plain(*c) for c in cases) == 3)

# 4. Covers. Four preparers, one falls, two slots, over GF(7). For each order of sends with a fall at each moment, the view
# (messages and exposed values) has one distribution for all polynomials that agree on what the simulator is given.
print("\n4. Covers that are set late")
p, pts, slots = 7, (1, 2, 3, 4), (0, 6)


def word(Bset):
    out = []
    for x in pts:
        v = 1
        for a in slots:
            v = v * (x - a) % p
        for l in pts:
            if l not in Bset:
                v = v * (x - l) % p
        out.append(v)
    return out


def views(keys, vals, before, k, after):
    words, count = [word(Bs) for Bs in keys], {}
    for ws in product(range(p), repeat=len(keys)):
        m = [(vals[i] + sum(w * z[i] for w, z in zip(ws, words))) % p for i in range(4)]
        v = (tuple(m[i - 1] for i in before), tuple(w for w, Bs in zip(ws, keys) if k in Bs), tuple(m[i - 1] for i in after))
        count[v] = count.get(v, 0) + 1
    return count


def at(vals, x):
    t = 0
    for i, xi in enumerate(pts):
        n = d = 1
        for xj in pts:
            if xj != xi:
                n, d = n * (x - xj) % p, d * (xi - xj) % p
        t += vals[i] * n * pow(d, -1, p)
    return t % p


def covers(keys, give_slots):
    """True if the views agree whenever the given data agree. The slots are given once 2 of the 3 parties that stay have sent."""
    base = (1, 5, 2, 3)
    for k in pts:
        for nb in range(0, 4):
            for before in combinations(pts, nb):
                rest = [x for x in pts if x not in before and x != k]
                for na in range(len(rest) + 1):
                    after = tuple(rest[:na])
                    complete = len([x for x in before + after if x != k]) >= 2 or len(before) >= 3
                    ref = views(keys, base, before, k, after)
                    for other in ((1, 5, 2, 3), (2, 5, 2, 3), (1, 0, 4, 3), (6, 1, 2, 0)) + tuple(tuple((base[i] + c * word([x for x in pts if x != k])[i]) % p for i in range(4)) for c in (1, 3)):
                        if other[k - 1] != base[k - 1]:
                            continue
                        if complete and give_slots and any(at(other, a) != at(base, a) for a in slots):
                            continue
                        if views(keys, other, before, k, after) != ref:
                            return False
    return True


full = list(combinations(pts, 3))
check("four keys: views agree", covers(full, True))
check("control, slots not given at a completion: views differ", not covers(full, False))
check("control, a key is missing: views differ", not covers(full[:3], True))

# 5. Split, then corrupt. T signers in a cycle, blocks opened by runs of r. Each signer calls Top on message 1 or 2, falls come in any order.
# In each reachable state from which message 1 can still settle, count the blocks that have not opened.
print("\n5. Blocks still shut while an attempt can settle")


def fewest(T, f, r):
    blocks = [frozenset((i + d) % T for d in range(r)) for i in range(T)]
    start = ((0,) * T, frozenset(), frozenset())
    seen, todo, least = {start}, [start], T
    while todo:
        calls, down, opened = todo.pop()
        honest = [j for j in range(T) if j not in down]
        if all(calls[j] == 1 for j in honest):
            continue
        if sum(calls[j] == 2 for j in honest) <= f - len(down):
            least = min(least, T - len(opened))
        nxt = [(calls[:j] + (m,) + calls[j + 1:], down) for j in honest if calls[j] == 0 for m in (1, 2)]
        nxt += [(calls, down | {j}) for j in honest if len(down) < f]
        for c, d in nxt:
            o = opened | {i for i, blk in enumerate(blocks) if any(all(c[j] == m for j in blk - d) for m in (1, 2))}
            if (c, d, o) not in seen:
                seen.add((c, d, o))
                todo.append((c, d, o))
    return least


for T, f in ((3, 1), (5, 2), (7, 2), (7, 3)):
    r = T // 2 + 1
    check(f"T = {T}, f = {f}, runs of {r}: {fewest(T, f, r)} blocks of {T}", fewest(T, f, r) == r)
check(f"control, T = 5, f = 2, runs of 2: {fewest(5, 2, 2)} blocks", fewest(5, 2, 2) < 2)
raise SystemExit(1 if bad else 0)
