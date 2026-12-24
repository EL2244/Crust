"""Counts for the five forms of the small circuit with secret tests (ideas/test-hidden/exact-tests.md).

Run: python3 exact_small_counts.py      (under a minute)
A value is a bit, a product or an inner product. The forms and the numbers of steps are those of
_exact_small.c, which exact_small_runs.py runs and holds against these counts.
Masks whose use varies stand at their mean use, under the worst key: three thresholds at each coefficient of the low part.
Each arc is charged two tests on seven bits, though one arc in 128 needs only one.
Spares are 14 slots for 1,536, 12 for 1,280, one for sorting and 8 groups of 11 bits for placing. Spares for an opened 0 are left out.
Masks for hints count for the attempts that pass the tests on norms. Rounds after the message are those of the layout below.
The last part counts fresh values in the unit of Gyre's tape: one for a bit, a scale or the mask of a product, and none for a product that opens whole.
"""
import json
import random
import re
import sys
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb, exp, log, log2
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
TABLES = json.loads((HERE / "_exact_constants.json").read_text())
Q, L, K, GAMMA2 = TABLES["q"], 1280, 1536, 261888
CUT, PLACES = 41, 45                                       # near coefficients that are tested, and places that are drawn
CAPS = dict(comparisons=552, spare=16, top=274)            # passed with chance under 2^-169 (exact_window.py)
NORMS = (1048183 / 2**20) ** L * (16 * (2 * GAMMA2 - 393) / Q) ** K      # the chance that both tests on norms pass
# With no product after the message: fresh values, beside those of an early factor, and openings, for each kind of late product.
LATE = {"early factor, opens whole": (2, 2), "early factor": (2, 1), "two bits": (2, 1), "late factors": (3, 2), "late factors, opens whole": (3, 3)}


def check(name, ok, control):
    print("pass" if ok else "FAIL", name, "| control", "PASSED" if control else "failed, as it must")
    if not ok or control:
        sys.exit(1)


# ---- the plan of a comparison
def plan_block(t, n, steps, limit):
    """For thresholds t on n bits: which of the steps are residue tests, which are products, and the cost."""
    reach, idx = np.zeros((n + 1, len(t)), dtype=np.int8), np.arange(len(t))
    for at in range(1, n):
        n0 = np.ones(len(t), dtype=np.int16); n1 = n0.copy(); k = np.zeros(len(t), dtype=np.int8); live = np.ones(len(t), dtype=bool)
        for j in range(at, n):
            one = (t >> j & 1).astype(bool)
            live &= n0 + n1 + np.where(one, n1, n0) <= limit
            if not live.any():
                break
            n0, n1 = np.where(live & one, n0 + n1, n0), np.where(live & ~one, n0 + n1, n1); k += live
        reach[at] = np.minimum(k + 2, n - at)
    cost = np.full((n + 1, len(t)), 99, dtype=np.int16); cost[n] = 0
    picks = []
    for _ in range(steps):
        new, pick = np.zeros_like(cost), np.zeros((n + 1, len(t)), dtype=bool)
        for at in range(1, n):
            a, b = 1 + cost[at + 1], 4 + cost[at + reach[at], idx]
            pick[at] = a <= b; new[at] = np.minimum(np.minimum(a, b), 99)
        cost = new; picks.append(pick)
    at = 1 + sum(((t & (1 << j + 1) - 1) == 0).astype(np.int64) for j in range(n))      # one above the lowest set bit
    total, tests, products = cost[at, idx], [], []
    for pick in reversed(picks):
        p = pick[at, idx] & (at < n); g = (at < n) & ~p
        tests.append(g); products.append(p); at = at + p + np.where(g, reach[at, idx], 0)
    assert (at == n).all()
    return np.array(tests), np.array(products), total


@lru_cache(None)
def plan(n, top, steps):
    """Over all thresholds 1 to top: mean tests and products at each step, the largest cost, and the distributions of the two counts."""
    tests, products, most, ht, hp = np.zeros(steps), np.zeros(steps), 0, np.zeros(steps + 1), np.zeros(steps + 1)
    for lo in range(1, top + 1, 2**19):
        g, p, total = plan_block(np.arange(lo, min(lo + 2**19, top + 1), dtype=np.int64), n, steps, TABLES["plan"]["lineLimit"])
        tests += g.sum(1); products += p.sum(1); most = max(most, int(total.max()))
        ht += np.bincount(g.sum(0), minlength=steps + 1); hp += np.bincount(p.sum(0), minlength=steps + 1)
    return tests / top, products / top, most, ht / top, hp / top


def cheapest(t, at, n, left, limit):
    """The cost of the plan by trying both steps at each bit."""
    if at == n or not left:
        return 0 if at == n else 99
    n0 = n1 = 1; k = 0
    while at + k + 2 < n and n0 + n1 + (n1 if t >> at + k & 1 else n0) <= limit:
        n0, n1 = (n0 + n1, n1) if t >> at + k & 1 else (n0, n0 + n1); k += 1
    return min(1 + cheapest(t, at + 1, n, left - 1, limit), 4 + cheapest(t, at + k + 2, n, left - 1, limit) if at + 2 <= n else 99)


def cap(chances, n, bits):
    """The least count that a sum of n draws with these chances of 0, 1, 2, ... passes with chance under 2^-bits, by Chernoff's bound."""
    return int(min((n * log(sum(p * exp(s * k) for k, p in enumerate(chances))) + bits * log(2)) / s for s in np.linspace(0.002, 6, 3000)))


# ---- the parts of a form
class Part:
    def __init__(self):
        self.bits = self.products = self.whole = self.fresh = self.spare = 0
        self.inner, self.late_inner, self.pools = [], [], []      # (count, length); (round, count, length, entries of the late vector, opens); (values, fresh values, mean, cap)
        self.late = defaultdict(Counter)                          # round: kind of opening

    def product(self, n, whole=0, fresh=0):
        self.products += n; self.whole += whole; self.fresh += fresh

    def mask(self, n):                                            # of a residue test
        self.bits += n; self.product(2 * n, fresh=n)

    def test(self, n):                                            # residue tests before the message
        self.mask(n); self.product(n, whole=n)

    def zero_test(self, n):
        self.product(n, whole=n, fresh=n)

    def slots(self, n, spare, again=0.0):
        self.bits += 23 * (n + spare); self.product(3 * (n + spare), whole=n + spare, fresh=n + spare)
        self.spare += 26 * (spare - n * (2**23 / Q - 1 + again))

    def late_test(self, r, n, made=None):
        self.mask(n if made is None else made); self.late[r]["early factor, opens whole"] += n


def tree(n, equal):
    return 0 if n == 1 else tree(n // 2, True) + tree(n - n // 2, equal) + 1 + equal


def placing():
    p = Part(); p.bits += 20 * L
    p.bits += 11 * 8; p.zero_test(L + 8); p.spare += 12 * (8 - L / 1023)                             # P1
    lead = [164 - int(h, 16).bit_length() for h in TABLES["count"]["values"]]
    p.bits += 164; p.test(11 + len({k + d for k in lead for d in (0, 1)} - {0, 1})); p.product(164 + tree(164, False) + CUT)      # P2
    draws = PLACES * 8 // 5
    p.bits += 3 * draws + 8 * PLACES; p.product(draws, whole=draws); p.zero_test(comb(PLACES, 2))    # P3
    p.pools.append((4, 3, draws, next(n for n in range(draws, 200) if sum(comb(n, j) * 5**j * 3 ** (n - j) for j in range(PLACES)) * 2**14 < 8**n)))
    p.product(CUT * ((4 + 4 + 7 * 4) + (4 + 1 + 4 * 7))); p.inner.append((L, CUT)); p.product(L)      # P4
    p.zero_test(1); p.fresh += 1; p.product(CUT * (37 + 4 + 37), fresh=CUT)                          # P5
    p.late_inner = [(2, CUT * 32, 40, L, False), (3, CUT, 32, CUT * 32, True), (4, 1, CUT * 38, CUT * 38, True)]      # P6 and P7
    return p


def sorting():
    p = Part(); p.bits += 20 * L
    prefix = lambda n: n // 16 + (-(-n // 256) - 1) + (-(-n // 256) - 2) + n // 16 - -(-n // 256)     # parities at the start of each group of 16
    p.test(L + prefix(L) + prefix(L // 2) + L // 4 + L // 8 + L // 16)                               # flags, and a parity for each block at levels 1 to 3
    p.product(3 * L // 2 + sum((h - 1) * L // (2 * h) for h in (2, 4, 8, 16, 32)))                   # settings of the switches
    p.product(4 * L // 2 + L // 32)                                                                  # flags pass levels 1 to 4; the parity at level 4
    p.zero_test(1); p.fresh += 1; p.slots(CUT, 1, 1416 / Q)
    p.late[2]["early factor"] += L
    for r in range(3, 9):
        p.late[r]["early factor"] += L // 2
    p.late[9]["plain"] += CUT; p.late_test(10, 2 * CUT); p.late_test(11, CUT); p.late[12]["early factor, opens whole"] += 1
    return p


def arcs(p, n, spare, third):
    """n arc tests; third is the mean number of middle blocks beyond two."""
    p.slots(n, spare); p.product(2 * n, fresh=n)
    p.late[2]["plain"] += n; p.late_test(3, 2 * n); p.late[3]["late factors"] += round(n * third)
    p.late[4]["late factors"] += n; p.late[5]["late factors, opens whole"] += n


def arcs_on_z():
    p = Part(); p.bits += 20 * L; arcs(p, L, 12, 8 / 128 + 393 / Q)
    return p


def rounding():
    """Steps 2 and 3, and the opening of step 5."""
    tests, products, _, ht, hp = plan(23, Q - 1, 5)
    p = Part(); p.slots(K, 14); g, m = round(K * tests.sum()), round(K * products.sum()); p.test(g); p.product(m)
    p.pools += [(3, 4, g, cap(ht, K, 14)), (0, 1, m, cap(hp, K, 14))]
    p.late[1]["plain"] += -(-K // 5)
    return p


def window(bits):
    p = rounding(); p.bits += (4 + bits) * K; p.test(K); p.late[2]["plain"] += K
    n, some, step = round(3 * K * 16 * (2**bits - 1) / Q), round(K * (32 * 2**bits + 6289) / Q), bits - 14
    p.late_test(3, n); p.late[3]["two bits"] += some
    if step:
        p.late[4]["two bits"] += n                                # one product on bit 7
    p.product(n, fresh=n); p.late[4 + step]["early factor, opens whole"] += n                        # public residue tests
    p.pools += [(4, 6, n, CAPS["comparisons"] + CAPS["spare"]), (1, 2, some, CAPS["top"]), (2, 4, n, CAPS["comparisons"] + CAPS["spare"])]
    p.comparisons = n, some
    return p


def arcs_on_low():
    p = rounding(); p.product(4 * K); arcs(p, K, 14, 129 / 16 / 128 + 393 * 16 / Q)
    return p


def hints(first):
    """After arcs on the low part: two comparisons of three steps for each coefficient, and 22 hints to an opening."""
    p, fine, coarse = Part(), plan(19, (Q - 1) >> 4, 3), plan(11, (Q - 1) >> 12, 3)
    for j in range(3):
        n = round(K * (fine[0][j] + coarse[0][j]))
        p.late_test(first + j, n, round(n * NORMS)); p.late[first + j]["two bits"] += round(K * (fine[1][j] + coarse[1][j]))
    p.late[first + 3]["plain"] += -(-K // 22)
    return p


def form(z, low, hinted=False):
    rejected = max([r for p in (z, low) for r in p.late] + [x[0] for x in z.late_inner])
    parts = [z, low] + ([hints(rejected + 1)] if hinted else [])
    accepted = max([rejected] + [r for p in parts for r in p.late]) + 1
    total = lambda name: sum(getattr(p, name) for p in parts)
    kinds = lambda early: sum((p.late[r] for p in parts for r in list(p.late) if (r <= rejected) == early), Counter())
    first, then = kinds(True), kinds(False)
    weigh = lambda c, i: sum(n * (1 if i is None else LATE[k][i]) for k, n in c.items() if k != "plain")
    count, length = sum(x[0] for x in z.inner) + sum(x[1] for x in z.late_inner), sum(a * b for a, b in z.inner) + sum(x[1] * x[2] for x in z.late_inner)
    base = total("bits") + total("products") + weigh(first, None) + round(weigh(then, None) * NORMS)
    opened = sum(first.values()) + sum(x[1] for x in z.late_inner)
    vectors = sum(x[3] for x in z.late_inner)
    fresh = total("bits") + total("products") - total("whole") + total("fresh") + weigh(first, 0) + round(weigh(then, 0) * NORMS) + vectors + count
    more = lambda i: sum((x[3] - x[2]) * x[i] for p in parts for x in p.pools)
    return dict(values=base + count, length=base + length, spare=total("spare"), rejected=opened, accepted=opened + sum(then.values()) + L, rounds=(rejected, accepted),
                fresh=fresh, late=first["plain"] + weigh(first, 1) + vectors + sum(x[1] for x in z.late_inner if x[4]), own=(base + count + more(0), fresh + more(1)),
                caps=[x[2:] for p in parts for x in p.pools])


rng = random.Random(1)
sample = np.array([rng.randrange(1, Q) for _ in range(3000)] + [1, 2, Q - 1, 2**22], dtype=np.int64)
fast = plan_block(sample, 23, 5, 16)[2]
slow = lambda limit: [cheapest(int(t), (int(t) & -int(t)).bit_length(), 23, 5, limit) for t in sample]
check("the plan by tables costs what a search of all plans costs, on 3,004 thresholds", list(fast) == slow(16), list(fast) == slow(15))
for n, top, steps in ((23, Q - 1, 5), (19, (Q - 1) >> 4, 3), (11, (Q - 1) >> 12, 3)):
    tests, products, most = plan(n, top, steps)[:3]
    print(f"a comparison on {n} bits in {steps} steps: {tests.sum():.3f} residue tests and {products.sum():.3f} products in the mean, {4 * tests.sum() + products.sum():.2f} values, at most {most}")
for bits in (14, 15):
    n, some = window(bits).comparisons
    print(f"window of 2^{bits}, worst key: {n} comparisons on {some} coefficients ({some / K:.1%})")
distinct = [1.0] + [0.0] * PLACES
for _ in range(PLACES):
    distinct = [distinct[j] * j / L + (distinct[j - 1] * (L - j + 1) / L if j else 0) for j in range(PLACES + 1)]
over = lambda n, spare, p: sum(comb(n + spare, j) * p**j * (1 - p) ** (n + spare - j) for j in range(spare + 1, spare + 40))
lost = 1 - Q / 2**23
print(f"an attempt is void: under {CUT} distinct places {sum(distinct[:CUT]):.5f}; spare groups of bits run out 2^{log2(over(L, 8, 2**-10)):.1f}; "
      f"spare slots run out 2^{log2(over(K, 14, lost)):.1f} for 1,536, 2^{log2(over(L, 12, lost)):.1f} for 1,280 and 2^{log2(over(CUT, 1, lost + 1416 / Q)):.1f} for the {CUT} cells of sorting")
signs = NORMS * (1 - float(re.search(r"more than 55 hints, %: ([\d.]+)", (HERE.parent / "bounds" / "reductions.out").read_text())[1]) / 100)
print(f"both tests on norms pass with chance {NORMS:.5f}, and the standard signs with {signs:.5f} (hints from bounds/reductions.out)")
print(f"an attempt signs with chance {signs * (1 - sum(distinct[:CUT])):.4f} if it places, {signs * (1 - over(CUT, 1, lost + 1416 / Q)):.4f} if it sorts, {signs * (1 - 1 / Q) ** L:.4f} with arcs on z and {signs * (1 - 1 / Q) ** K:.4f} with arcs on the low part, "
      "where a zero mask refuses it")

FORMS = {"placing; window 2^14": form(placing(), window(14)), "sorting; window 2^14": form(sorting(), window(14)), "arcs; window 2^15": form(arcs_on_z(), window(15)),
         "placing; arcs": form(placing(), arcs_on_low(), True), "sorting; arcs": form(sorting(), arcs_on_low(), True)}
print("\nFive forms. Values | with inner products at their length | spares left over in the mean | opened after the message, rejected and accepted | rounds, rejected and accepted")
for name, f in FORMS.items():
    print(f"{name}: {f['values']} | {f['length']} | {f['spare']:.0f} | {f['rejected']}, {f['accepted']} | {f['rounds'][0]}, {f['rounds'][1]}")
f = FORMS["placing; window 2^14"]
print(f"placing takes {f['length'] - f['values']} more values if inner products count at their length")
print("\nThe first form with no product after the message")
print(f"shared pools: {f['values']} values, {f['fresh']} fresh values")
print(f"own pools: {f['own'][0]} values, {f['own'][1]} fresh values, {f['own'][1] - f['fresh']} more")
print(f"a rejected attempt opens {f['late']} values")
print("mean use and cap of each pool (draws of P3, tests and products of the wrap, each passed with chance under 2^-14; tests, top bits and public tests of comparisons):", f["caps"])
band = int(re.search(r"values: (\d+)", (HERE / "band.out").read_text())[1])
tests, products = plan(23, Q - 1, 5)[:2]
new = 4 * round(K * tests.sum()) + round(K * products.sum()) + 4 * K
print(f"\nwrap and borrow take {new} values, against {24 * K} products in Gyre's rounding; band opening with them: {band - 24 * K + new}")
