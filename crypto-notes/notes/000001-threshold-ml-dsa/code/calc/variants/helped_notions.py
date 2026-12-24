"""The figures of proofs/pingo-helpers-notions.md, on the 22 parameter sets that are specified for Pingo with helpers online and on dealt masks.

Run: python3 helped_notions.py   (about a minute)

Section 1 prices the guess of the corrupt set. Section 2 gives the count that the lower bound forces, with its instance of MSIS.
Sections 3 to 5 give the share of attempts in reach and the price of each reading of the strong form. Section 6 reads the table of
levels off all complete contents of small groups, by the predicates of lean/Common/Threshold.lean, and section 7 checks the budget.
Controls: the ramp 3 of 5 returns the figures of adaptive_costs.py and pingo_strong.py, a linear program over all sets of victims
returns the closed forms on small keys, sets of victims that share a team force less, an open key loses level 1 at release if
Approve announces no release, and the step for the budget fails if the approvers in the signer set can all be corrupt.
"""
import importlib
import sys
from fractions import Fraction
from itertools import combinations, product
from math import ceil, comb, erfc, log, log2, prod, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from _helped_rows import ROWS, margin_of, name, whole
from _shared_lack import CUT, DITHER, ENDS, EPS, STEP, WINDOW, add, cheater, honest as score, totals

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "margins"))
sis = importlib.import_module("_coresvp").sis
Q, GAMMA2, SMOOTH = 8380417, (8380417 - 1) // 32, 2.0**-109
SETS = [r for r in ROWS if "o" in r[10] or "d" in r[10]]
LOSS = dict(zip(SETS, (0.51, 0.53, 0.51, 0.44, 0.46, 0.46, 0.54, 0.52, 0.56, 0.56, 0.57, 0.53, 0.52, 0.49, 0.57, 0.60, 0.55, 0.49, 0.48, 0.64, 0.35, 0.39)))  # helped_terms.out
assert len(SETS) == 22
mask = lambda s: sum(1 << i for i in s)


def free_of_calls(r, qs, qa, qp):
    """The terms of one key that read no call of a hash function."""
    f, a = r[3], r[4]
    if "d" in r[10]:
        return 2.0**-219 + qs * a * (2.0**-159 + 2.0**-170) + qp * (a * 2.0**-170 + f * 2.0**-160) + qa * (f * 2.0**-169.9 + 2.0**-350)
    return 2.0**-219 + qs * (a * 2.0**-159 + 2.0**-240) + qa * (f * 2.0**-169.9 + 2.0**-350)


print("1. Set | bits for sets of f; for all sets up to f | log2 of the terms free of calls: static, times the larger factor, the same at 2^40 blocks, 2^48 attempts and 2^38 pools")
for r in SETS:
    n, f = r[2], r[3]
    one, every = comb(n, f), sum(comb(n, j) for j in range(f + 1))
    cap, low = free_of_calls(r, 2.0**64, 2.0**72, 2.0**62), free_of_calls(r, 2.0**40, 2.0**48, 2.0**38)
    print(f"   {name(r)} | {log2(one):.1f}; {log2(every):.1f} | {log2(cap):.1f}, {log2(every * cap):.1f}, {log2(every * low):.1f}")
    assert cap < 2.0**-90.1 and (n != 2 * f + 1 or every == 2**(n - 1)) and (n == r[1] or log2(every / one) < 0.8)
assert (round(log2(comb(5, 2)), 1), round(log2(comb(25, 8)), 1)) == (3.3, 20.0)  # adaptive_costs.out


def forced(n, f, active, victims=None):
    """One over the least, over weights on sets of f victims, of the largest weight inside a set that holds no active set; and the same for equal weights."""
    free = [u for u in range(1 << n) if not any(u & w == w for w in active)]
    known = set(free)
    top = [u for u in free if not any(u | 1 << i in known for i in range(n) if not u >> i & 1)]
    ks = victims or [mask(k) for k in combinations(range(n), f)]
    rows = np.array([[float(u & k == k) for k in ks] + [-1.0] for u in top])
    return 1 / linprog([0] * len(ks) + [1], rows, [0] * len(top), [[1.0] * len(ks) + [0]], [1]).fun, len(ks) / rows[:, :-1].sum(axis=1).max()


windows = lambda n, a: {mask((p + j) % n for j in range(a)) for p in range(n)}
across = lambda teams: {mask(w) for w in product(*teams)}
triangle = lambda f: {mask(w + s) for w in product(*[(2 * i, 2 * i + 1) for i in range(f - 1)]) for s in combinations(range(2 * f - 2, 2 * f + 1), 2)}
print("2. Controls by a linear program over all sets of victims: key | best count; closed form")
for what, n, f, active, form in (("pairs and a triangle, f = 2", 5, 2, triangle(2), 4), ("f = 3", 7, 3, triangle(3), 5), ("f = 4", 9, 4, triangle(4), 6),
                                 ("one piece each, 9 holders", 9, 4, windows(9, 9), 9 / 5), ("teams of 2, 2, 2, 3, f = 3", 9, 3, across(((0, 1), (2, 3), (4, 5), (6, 7, 8))), 4),
                                 ("teams of 1, 1, 2, 2, 4, f = 2", 10, 2, across(((0,), (1,), (2, 3), (4, 5), (6, 7, 8, 9))), 5 / 3)):
    best = forced(n, f, active)[0]
    print(f"   {what} | {best:.3f}; {form:.3f}")
    assert abs(best - form) < 1e-6
shared = forced(9, 3, across(((0, 1), (2, 3), (4, 5), (6, 7, 8))), [mask(k) for k in ((0, 1, 2), (2, 3, 4), (4, 5, 6), (6, 7, 0))])[0]
print(f"   victims that share a team, on the teams of 2, 2, 2, 3: {shared:.3f}")
assert shared < 4 - 0.5 and [round(log2(x), 1) for x in forced(5, 2, windows(5, 3))] == [2.3, 1.7]
price = lambda b: sis(1536, 2816, log2(Q), b, "linf", "classical")["lattice"]["bits"]
print(f"   control, ML-DSA-65's own bound 1,048,184: {price(1048184):.1f} bits")
assert round(price(1048184), 1) == 176.1
print("   Set | count forced; bits | victims in the active set | bound of the first part; of the second, millions | classical core-SVP bits | honest values fail a test")
for r in SETS:
    kind, _, n, f, a = r[:5]
    plain = kind == "ramp" and a < n
    count = forced(n, f, windows(n, a))[0] if plain else f + 2 if kind in ("triangle", "stock") else a / (a - f)
    inside, sets = (max(1, f - n + a), n) if plain else (f, 3 if kind in ("triangle", "stock") else 1)
    width = (Q - 1) >> r[11]
    s1, s2, (w1, w2) = sqrt(r[5]**2 // a), sqrt(r[6]**2 // a - -(-4**(23 - r[11]) // 12)), map(sqrt, whole(r))
    first, second = 7 * s1 * (sqrt(a - inside) + a - inside) + 2**18, a * (7 * s2 + width) + 2**19 + 2**14
    miss = sets * (f * 2816 + 1280) * erfc(7 / sqrt(2)) + sets * 1536 * erfc((2**19 - a * width - 49 * 8 * w2) / (s2 * sqrt(2 * a)))
    print(f"   {name(r)} | {count:.2f}; {log2(count):.2f} | {inside} | {first / 1e6:.2f}; {second / 1e6:.2f} | {price(max(first, second)):.0f} | {miss:.0e}")
    assert max(first, second) < Q / 2 and 49 * 8 * w1 < 2**18 and 49 * 8 * w2 < 2**14 and miss < 1e-6


def kernel(b1, b2):
    """log2 of a union bound on the chance of a kernel vector in a box, as in adaptive_costs.py."""
    terms = [log2(comb(256, r)) + (256 - r) * (5 * log2(2 * b1 + 1) + (6 * log2(2 * b2 + 1) if Q**(r / 256) <= 16 * b2 else 0) - 6 * log2(Q))
             for r in range(256) if Q**(r / 256) <= 16 * b1]
    return max(terms) + log2(sum(2**(x - max(terms)) for x in terms))


worst = max(kernel(16 * ceil(sqrt(x)), 16 * ceil(sqrt(y))) for x, y in map(whole, SETS))
print(f"   two vectors within 8 deviations of the whole key with one image: 2^{worst:.0f} or less; control, the widest key of adaptive_costs.py: 2^{kernel(16 * 247, 16 * 51):.0f}")
assert worst < -1370 and round(kernel(16 * 247, 16 * 51)) == -713


def reach(total, v0, more):
    """A bound on the chance that coin plus total plus 'more' units is v0 or more."""
    x = v0 - more - (total[0] + np.arange(len(total[1])))
    return float((total[1] * np.minimum(1, (1 + EPS) * np.exp(-x * STEP))).sum())


move = max(ENDS[-1] * (1 + 2.0**-10) * r[7] / 1e4 * 2.0**-17.1 / STEP for r in SETS)
print(f"3. The rotation of step 4 in place of the Haar matrix moves an extreme score by {move:.4f} unit at most")
print("   Set | chain | share that passes with no cheater, at least | share in reach, at most | ratio | control: no cheater")
SHARE, PASS = {}, {}
for r in SETS:
    f, a, b, top, n = r[3], r[4], r[7] / 1e4, r[8] / 100, r[9]
    v0, v1, wide = ceil(top / STEP), ceil((top + WINDOW) / STEP), (1 + 1e-5) * (1 + a * (CUT + SMOOTH))
    static = [wide * reach(u, v0, 2 * c) for c, (u, _) in enumerate(totals(a, min(f, a - 1), b, margin_of(r, b)))]
    SHARE[r], PASS[r] = max(static), (np.exp(-v0 * STEP) - np.exp(-v1 * STEP)) * (1 - 1e-4)
    print(f"   {name(r)} | {n} | {PASS[r]:.3f} | {ceil(1000 * SHARE[r]) / 1000:.3f} | {SHARE[r] / PASS[r]:.3f} | {static[0] / PASS[r]:.4f}")
    assert 1 < static[0] / PASS[r] < 1.004 and SHARE[r] < 1.5 * PASS[r] and 256 * n > v1 and (1 + EPS) * (1 + 2**-21.5)**f < 1 + 1e-5
assert move < 0.011 and ceil(1000 * SHARE[SETS[0]]) == 366  # pingo_strong.out


def best(r, c, size, blocks):
    """A bound on the mean number in reach in the best of 'blocks' blocks, for c cheaters who see their largest scores at the toss."""
    a, b = r[4], r[7] / 1e4
    v0, wide = ceil(r[8] / 100 / STEP), (1 + 1e-5) * (1 + a * (CUT + SMOOTH))
    good, bad = (0, np.ones(1)), (0, np.ones(1))
    for _ in range(a - c):
        good = add(good, score(b, DITHER))
    for _ in range(c):
        bad = add(bad, cheater(b, margin_of(r, b), 1))
    g = np.minimum(1, wide * np.array([reach(good, v0, 2 * c + bad[0] + j) for j in range(len(bad[1]))]))
    most = g.max()
    return [min((log(m) + size * log(wide * (bad[1] * np.exp(x * (g - most))).sum())) / x + size * most for x in np.geomspace(0.1, 300, 400)) for m in blocks]


up = lambda x: ceil(100 * x) / 100
print("   Set | size of a block in the benchmarks | mean number in reach: a block named before the toss; the best of 2^20 and of 2^60 blocks | control: the best of one")
for k, size in ((0, 3), (7, 4), (10, 12), (15, 30), (16, 7), (17, 4), (19, 7), (20, 13), (21, 10)):
    r = SETS[k]
    many = np.max([best(r, c, size, (1, 2.0**20, 2.0**60)) for c in range(min(r[3], r[4] - 1) + 1)], axis=0)
    print(f"   {name(r)} | {size} | {up(SHARE[r] * size):.2f}; {up(many[1]):.2f}, {up(many[2]):.2f} | {up(many[0]):.2f}")
    assert SHARE[r] * size * 0.99 < many[0] < SHARE[r] * size * 1.05 < many[1] < many[2] < size

bits = lambda k: log2(2.72 * (2.0**k + 1))
grown = log2(2.0**(144 - 373) + 2.0**(-219 * (1 - 2.0**-10) + 0.5)) * (1 - 2.0**-14) * (1 - 2.0**-7) + 0.4
print(f"4. The terms with no advantage that the strong form adds for one key: 2^{grown:.1f}; bits for releases at 2^30 and 2^64 blocks: {bits(30):.1f}, {bits(64):.1f}")
assert grown < -215
MLWE, ST, MSIS = 203.8, 211.5, 201.5  # security/margins.md, Table 2, gates; the instance on Gaussian pieces lies 0.8 over the first
level = lambda *x: -log2(sum(2.0**-y for y in x))
stock = level(MLWE, ST, MSIS)
print(f"   Set | bits in gates against the strong form of one stock key ({stock:.1f}): O and R; S; A at 2^30 and 2^64 blocks")
for r in SETS:
    core = MLWE + (0 if r[0] == "stock" else 0.8) - LOSS[r]
    at = lambda x: level(core, ST - x - LOSS[r], MSIS) - stock
    print(f"   {name(r)} | {at(0):+.1f}; {at(log2(1 + 2**r[9])):+.1f}; {at(bits(30)):+.0f}, {at(bits(64)):+.0f}")
    assert abs(at(0)) < 0.15
assert round(stock, 1) == 201.2

tail = lambda x: erfc(x / sqrt(2))
print("5. Set | log2 of the chance that a shifted release misses the bound 724,481 (sums read as normal, the remainders of cells among them) | that a prover refuses"
      " | that 1,000 blocks have no pass | bits forced at 2^17, 2^20 and 2^23 indices | the same with all remainders at their worst, as in pingo_strong.py")
for r in SETS:
    a, (w1, w2), half = r[4], map(sqrt, whole(r)), (Q - 1) >> (r[11] + 1)
    v1, v2 = r[5]**2 + 16**2 * a + 32 * 1183**2 + 49 * (w1 + 1)**2 * 4, r[6]**2 + 16**2 * a + 1183**2 + 49 * (w2 + 1)**2 * 4
    refuse, none = a * (2.0**-159 + (2.0**-170 if "d" in r[10] else 2.0**-51)), 1000 * log2(1 - PASS[r])
    miss, gets = [], []
    for cells, v in ((0, v2), (a * half, v2 - a * (4**(23 - r[11]) // 12))):
        second = lambda low: tail((724481 - low - 2 - 2 * half - a - 1 - cells) / sqrt(v))
        miss.append(1280 * tail((724481 - 1) / sqrt(v1)) + 1530 * second(GAMMA2) + 6 * second(2 * GAMMA2))
        stop = miss[-1] + refuse + 2.0**none
        gets.append([log2((1 - (1 - stop)**2**k) / stop) for k in (17, 20, 23)])
    print(f"   {name(r)} | {log2(miss[0]):.1f} | {log2(refuse):.1f} | {none:.0f} | " + " | ".join(", ".join(f"{int(10 * x) / 10:.1f}" for x in g) for g in gets))
    assert refuse < 2.0**-46 and none < -75 and gets[0][0] > 16.8 and gets[0][1] > 18.6 and all(x < bits(k) for x, k in zip(gets[0], (17, 20, 23)))
print("   control, paid by reading A at these counts: " + ", ".join(f"{bits(k):.1f}" for k in (17, 20, 23)))


def trivial(at, t0, bad, runs, did, exact):
    """Model.Trivial. A run holds an honest party, its request (a name and a signer set) and the value toward which it released, or None."""
    took = {r: {i for i, s, y in runs if s == r and did(y)} for _, r, _ in runs}
    if at < 2:
        every = set().union(*took.values())
        return len(every | bad) >= t0 if at else bool(every)
    answered = lambda r: {i for i, s, y in runs if s == r and y is not None}
    return any(len(took[r] | bad) >= t0 and (at == 2 or r[1] - bad <= took[r] and (not exact or answered(r) <= r[1])) for r in took)


SENSES = (lambda *x: trivial(*x, lambda y: True, False),  # at approval
          lambda *x: trivial(*x, lambda y: y is not None, True),  # at release
          lambda *x: any(trivial(*x, lambda y: y == z, True) for z in ("mark", "outside")),  # per mark: some value excuses
          lambda *x: trivial(*x, lambda y: y == "mark", True))  # the strong form: the mark of the signature excuses


def lowest(n, f, t0, kind):
    """For each sense the highest level that excuses each released attempt, with only the commands that Lemma 1 asks for (-1 for none), and the fewest honest approvers in S beside f corrupt parties."""
    t, out, fewest = 2 * f + 1, [4] * 4, n
    for bad in (set(c) for j in range(f + 1) for c in combinations(range(n), j)):
        for v in map(set, combinations(range(n if "open" in kind else t), t0)):
            inner, outer = {i for i in v - bad if i < t}, {i for i in v - bad if i >= t}
            if not (outer and kind == "open, rule"):
                fewest = min(fewest, len(inner))
                runs = [(i, ("set", frozenset(v if kind == "closed, P" else range(t))), "mark") for i in inner]
                runs += [(i, ("outside", frozenset()), None if kind == "open, no note" else "outside") for i in outer]
                for s, excused in enumerate(SENSES):
                    while out[s] >= 0 and not all(excused(x, t0, bad, runs) for x in range(out[s] + 1)):
                        out[s] -= 1
    return out, fewest


print("6. N, f | key | for each T_0 from f + 1: the level at approval, at release, per mark and in the strong form")
for n, f in ((3, 1), (5, 1), (5, 2), (7, 2), (8, 2), (9, 3)):
    t = 2 * f + 1
    for kind in ("closed, S", "closed, P", "open", "open, rule", "open, no note")[:2 if n == t else 5]:
        got = {t0: lowest(n, f, t0, kind) for t0 in range(f + 1, (n if "open" in kind else t) + 1)}
        print(f"   {n}, {f} | {kind} | " + "; ".join(" ".join(map(str, x)) for x, _ in got.values()))
        last = lambda t0: 0 if t0 - n + t > f else -1
        want = {"closed, S": lambda t0: [4 if t0 == t else 2] * 4, "closed, P": lambda t0: [4] * 4, "open": lambda t0: [1, 1, 0, last(t0)],
                "open, no note": lambda t0: [1] + [last(t0)] * 3}.get(kind)
        assert all(x == want(t0) if want else min(x) >= 2 for t0, (x, _) in got.items())
        assert kind == "open, rule" or all(m == max(0, t0 - f - (n - t if "open" in kind else 0)) for t0, (_, m) in got.items())

share = lambda n, f, c, j: prod((Fraction(f - c - i, n - c - i) for i in range(j)), start=Fraction(1))
cases = lambda low: [(n, f, t1, c, j) for n in range(3, 26) for f in range(1, (n - 1) // 2 + 1) for t1 in low(f) for c in range(min(f, t1 - 1) + 1) for j in range(f - c + 1)]
holds = lambda x: share(x[0], x[1], x[3], x[4]) <= Fraction(x[2] - x[3] - x[4], x[2] - x[3])
good, bad = cases(lambda f: range(f + 1, 2 * f + 2)), cases(lambda f: [f])
print(f"7. The chance that D holds j given parties is at most (T_1 - c - j)/(T_1 - c) in {sum(map(holds, good))} of {len(good)} cases with T_1 > f;"
      f" control, T_1 = f: {sum(map(holds, bad))} of {len(bad)}")
assert all(map(holds, good)) and not all(map(holds, bad))
