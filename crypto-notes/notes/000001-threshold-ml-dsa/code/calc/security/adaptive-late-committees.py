#!/usr/bin/env python3
# Command: python3 calc/security/adaptive-late-committees.py   (from code/)
# Toys and counts for proofs/adaptive-late-committees.md. Each test has controls that must fail.
from fractions import Fraction as Fr
from itertools import product, combinations
from collections import defaultdict
from functools import lru_cache
from math import log2, comb
import random

bad = 0
def report(name, ok, control=False):
    global bad
    good = (not ok) if control else ok
    bad += 0 if good else 1
    word = ("fails, as it must" if not ok else "PASSES, WHICH IS WRONG") if control else ("pass" if ok else "FAIL")
    print(f"  {'control: ' if control else ''}{name}: {word}")

# ---------------------------------------------------------------- A. weak keys
print("A. A KEM with weak keys: a key is weak with chance a and shows it, and a ciphertext to a weak key shows its secret with chance b")
def weak(n, m, a, b):
    leak = lambda c: a * (1 - (1 - b) ** c)
    fixed = 1 - (1 - leak(m // n)) ** n
    @lru_cache(None)
    def birth(k, left):                      # the cap of each key is named before the key is shown
        if k == 0: return Fr(0)
        return max(leak(c) + (1 - leak(c)) * birth(k - 1, left - c) for c in range(left + 1))
    late = (1 - (1 - a) ** n) * (1 - (1 - b) ** m)
    return fixed, birth(n, m), late
def simulate(n, m, a, b, runs, rnd):
    wins = 0
    for _ in range(runs):
        if any(rnd.random() < a for _ in range(n)): wins += any(rnd.random() < b for _ in range(m))
    return wins / runs
for n, m, a, b in ((8, 16, Fr(1, 64), Fr(1, 64)), (16, 32, Fr(1, 256), Fr(1, 256))):
    fixed, birth, late = weak(n, m, a, b); adv = a * b
    print(f"  n = {n} keys, m = {m} ciphertexts, advantage {adv}: chance over advantage is {float(fixed / adv):.1f} (fixed caps), {float(birth / adv):.1f} (caps at birth), {float(late / adv):.1f} (a total only)")
    report("fixed caps stay under m", fixed <= m * adv)
    report("caps at birth stay under m", birth <= m * adv)
    report("a total only stays under n m", late <= n * m * adv)
    report("a total only stays under m", late <= m * adv, control=True)
fixed, birth, late = weak(8, 16, Fr(1, 64), Fr(1, 64))
est = simulate(8, 16, 1 / 64, 1 / 64, 200000, random.Random(1))
report("a simulation meets the formula for a total only", abs(est - float(late)) < 0.002)
report("the simulation meets the formula for fixed caps", abs(est - float(fixed)) < 0.002, control=True)

print("  four counts that miss this adversary (n keys are shown, then m ciphertexts go to a weak one)")
late_chance = lambda n, m, a, b: (1 - (1 - a) ** n) * (1 - (1 - b) ** m)
for name, n, m, a, short in (("copies with no slot, cap 1 at birth", 8, 64, Fr(1, 64), lambda n, m, a: n * a * a),
                             ("a pending key in m lists with one run each, counted by approvals", 16, 16, Fr(1, 128), lambda n, m, a: (n + m) * a * a),
                             ("a replayed first message, one term per dial and answer", 16, 16, Fr(1, 128), lambda n, m, a: (n + m) * a * a),
                             ("slots of a cell given late, r = m / n", 16, 256, Fr(1, 1024), lambda n, m, a: n * a * (1 - (1 - a) ** (m // n)))):
    x = late_chance(n, m, a, a)
    report(f"{name}: {float(x):.5f} <= keys times ciphertexts, {float(n * m * a * a):.5f}", x <= n * m * a * a)
    report(f"the same <= {float(short(n, m, a)):.5f}", x <= short(n, m, a), control=True)

# ---------------------------------------------------------------- B. a dealt coin
print("B. A dealt coin over F_5: dealers 1, 2, 3, holders 1 to 4, degree 1; the view picks who lies outside J")
P = 5
def line(x1, y1, x2, y2, x):                 # the polynomial of degree 1 through two points, at x
    return (y1 + (y2 - y1) * pow(x2 - x1, -1, P) * (x - x1)) % P
def coin_test(pads, outside):
    counts = defaultdict(lambda: [0] * P)
    follow = {1: (2, 3), 2: (3, 1), 3: (1, 2)}
    for e in product(range(P), repeat=6):
        edge = {(1, 2): e[0], (1, 3): e[1], (2, 3): e[2], (2, 1): e[3], (3, 1): e[4], (3, 2): e[5]}
        pt = {i: {x: line(follow[i][0], edge[i, follow[i][0]], follow[i][1], edge[i, follow[i][1]], x) for x in range(5)} for i in follow}
        coin = sum(pt[i][0] for i in follow) % P
        other = sum(i * pt[i][0] for i in follow) % P
        for pad in (product(range(P), repeat=3) if pads else [(0, 0, 0)]):
            msg = tuple((pt[i][4] + pad[i - 1]) % P for i in follow)
            first = 1 + sum(msg) % 4         # the set is chosen after the messages of the deal
            out = tuple(sorted({1 + (first - 1 + k) % 4 for k in range(outside)}))
            state = []
            for j in out:
                state.append(pad if j == 4 else (pad[j - 1],) + tuple(v for (a, b), v in edge.items() if j in (a, b)))
            counts[msg, out, tuple(state), other][coin] += 1
    return all(len(set(c)) == 1 for c in counts.values()), len(counts)
ok, views = coin_test(True, 1); report(f"uniform in each of {views} views", ok)
report("no pads on the deal", coin_test(False, 1)[0], control=True)
report("two parties outside J", coin_test(True, 2)[0], control=True)

# ---------------------------------------------------------------- C. late addresses
print("C. Four hidden keys of 3 bits, two calls at one address, which is given to a key afterwards")
def hits(leak, readers):
    best = Fr(0); space = list(product(range(8), repeat=4))
    for calls in combinations(range(8), 2):
        seen = defaultdict(lambda: defaultdict(int))
        for keys in space:
            view = tuple(k & 1 for k in keys) if leak else ()
            for pick in combinations(range(4), readers):
                seen[view][pick] += any(keys[i] in calls for i in pick)
        best = max(best, Fr(sum(max(v.values()) for v in seen.values()), len(space)))
    return best
report(f"one reader: {hits(False, 1)} <= 2/8", hits(False, 1) <= Fr(2, 8))
report(f"two readers: {hits(False, 2)} <= 4/8", hits(False, 2) <= Fr(4, 8))
report(f"two readers under the bound for one: {hits(False, 2)} <= 2/8", hits(False, 2) <= Fr(2, 8), control=True)
report(f"one bit of each key shown before the choice: {hits(True, 1)} <= 2/8", hits(True, 1) <= Fr(2, 8), control=True)

# ---------------------------------------------------------------- D. pooled approvals
print("D. Transferable approvals at T = 3: a member echoes on T signatures under identity keys of its record")
T = 3
def forgeries(K, corrupt, fresh, signs_record, tests_record):
    ident = lambda p, k: (p, k) if fresh else p
    record = {k: (k, tuple(ident(p, k) for p in K[k])) for k in K}
    acts = [(p, k) for k in K for p in K[k] if p not in corrupt]; found = []
    for r in range(4):
        for log in combinations(acts, r):    # the commands to sign: party p, for the key as committee k holds it
            sigs = [(ident(p, k), record[k] if signs_record else None) for p, k in log]
            for at in K: sigs += [(ident(p, at), record[at] if signs_record else None) for p in corrupt if p in K[at]]
            signed = any(len({v for v, d in sigs if v in record[at][1] and (not tests_record or d == record[at])}) >= T for at in K)
            excused = any(len({p for p, k in log if k == at} | (corrupt & set(K[at]))) >= T for at in K)
            if signed and not excused: found.append(log)
    return found
for K, corrupt in (({1: "abce", 2: "adge"}, {"e"}), ({1: "abcd", 2: "efgh", 3: "abex"}, set())):
    f = forgeries(K, corrupt, False, False, False)
    print(f"  committees {', '.join(K.values())}, corrupt {''.join(corrupt) or 'none'}: {len(f)} logs sign with no excuse at level 1, such as {f[0]}")
    report("key and message only, lasting keys: none", not f, control=True)
    report("the record is signed and tested: none", not forgeries(K, corrupt, False, True, True))
    report("the record is signed and not tested: none", not forgeries(K, corrupt, False, True, False), control=True)
    report("fresh identity keys for each purpose: none", not forgeries(K, corrupt, True, False, False))

# ---------------------------------------------------------------- E. counts
print("E. log2 of the slots of the ML-KEM term")
def row(name, N, committees, times, lam):
    keys = committees * N; birth = keys * times * (3 * N - 1); parts = committees * times * 2 * N
    made = committees * times * (N * (N - 1) + 2 * N * N)
    print(f"  {name}: keys {log2(keys):.1f}, made {log2(made):.1f}, caps at birth {log2(birth):.1f}, cap on parts {log2(lam * keys * parts):.1f}, cap on ciphertexts {log2(keys * made):.1f}")
row("2^22 resharings among 128, run once, no key in both lists", 128, 2 ** 22, 1, 1)
row("2^22 resharings among 25, run once, no key in both lists", 25, 2 ** 22, 1, 1)
row("daily for a century among 25, run 16 times", 25, 36525, 16, 1)
row("2^15 resharings among 25, run once", 25, 2 ** 15, 1, 1)
print(f"  majority Moulin, 2^20 keys and 2^31 parts in key runs, a key in both lists: {log2(2 * 2 ** 20 * 2 ** 31):.1f}")
print(f"  changing committees, all pairs of places of 2^13 committees of 100: {log2((2 ** 13 * 100) ** 2):.1f}")
print(f"  the same with r = 2: {log2(2 * (2 ** 13 * 100) ** 2):.1f}; with a key in 2^13 lists: {log2(2 * (2 ** 13 * 100) ** 2) + 13:.1f}")
print(f"  2^29 keys times the printed caps 2^38 and 2^64: {29 + 38}, {29 + 64}")
print(f"  Gyre, 2 N N_L at 2^22 sharings among 128: {log2(2 * 128 * 128 * 2 ** 22):.1f}")
print(f"  failures at 2^-174.8 in the first row: {log2(2 ** 29 * 383) - 174.8:.1f} and {59 - 174.8:.1f}")
n = lambda m, f: sum(comb(m, j) for j in range(f + 1))
shapes = [(T, N, (T - 1) // 2) for N in range(3, 129) for T in range(3, N + 1)]
print(f"  majority Moulin, largest n(N, f) over all shapes: {log2(max(n(N, f) for T, N, f in shapes)):.1f} bits; largest binom(N, g), g <= min(N - T, T - 1): "
      f"{log2(max(comb(N, min(N - T, T - 1)) for N in range(2, 129) for T in range(2, N + 1))):.1f} bits")
print("all as expected" if bad == 0 else f"{bad} unexpected results")
