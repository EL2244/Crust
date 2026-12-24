"""Yedoma on ML-DSA-44 and ML-DSA-87: the roads that did not pay, and the ratios of bytes between the sets (proofs/other-sets-yedoma.md).

Run:  python3 sets_yedoma_roads.py              (about a minute)
      python3 sets_yedoma_roads.py --controls   renews the last part of K only at a release; the check on the third stage must then fail

The counts are those of _sets_yedoma_costs.py. Rows on slots take its short count (Cost.row), which lies up to 3% under the count by rounds.
In the third stage each part takes its cheapest digits. Among 3f + 1, check 1 runs beside the second Mark as in two stages, or waits for the third.
"""
import re
import sys
from itertools import product
from math import ceil, log2
from pathlib import Path

from sympy import primerange

ONCE, sys.argv = "--controls" in sys.argv, sys.argv[:1]      # a script that the model reads has a control of its own under this flag

import exact_slots_costs as SL
from _sets_profile import FIVE
from _sets_yedoma import Par, overflow, place_counts
from _sets_yedoma_costs import Cost, Slots

bad = []
FULL, SPARE = ((3, 1, 1), (5, 2, 1), (9, 4, 1), (17, 8, 1), (25, 12, 1)), ((4, 1, 2), (7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


print("1. ML-DSA-44 on two ranges of 2^13 values")
P = Par(44)
near = sorted({sum(x % 44 == w for x in range(-8192, 8192)) for w in range(44)})
least = 4 * P.S.BETA + 1
primes = list(primerange(least, near[0] + 1))
delta = lambda X: log2(sum(overflow(X, x) for x in "wKF"))      # an overflow in any part, given a pass
now, fewer = P.parts["w"][1], lambda J: Par(44, near=(P.near[0], near[-1]), parts=dict(P.parts, w=(P.nw, J, 5, 5)))
need = [next(J for J in range(15, now) if delta(fewer(J)) <= bound) for bound in (delta(P), -70.5)]
print(f"   a cell has {near} near values, and a zone needs {least}; primes {primes}; the nearest lies {min(min(p - 256, 512 - p) for p in primes)} from a power of two")
print(f"   three ranges take {now} slots, at delta 2^{delta(P):.2f}; two take {need[0]} for a delta that is no larger (2^{delta(fewer(need[0])):.2f}) and {need[1]} for one under 2^-70.5 (2^{delta(fewer(need[1])):.2f}),"
      f" so {1 - need[0] / now:.2f} to {1 - need[1] / now:.2f} of the slots go")

print("2. Kept bits for a place of the rounding on 44 cells, on 16 cells (ML-DSA-65 and ML-DSA-87), and how many more")
print("   " + "; ".join(f"{code}: {a:g}, {b:g}, {c:g}, {a - b:g}" for code in ((3, 1), (5, 2), (9, 4), (17, 8), (25, 8), (25, 12)) for a, b, c in [[place_counts(Par(n), code)["rounding"]["kept"] for n in (44, 65, 87)]]))


class Staged(Cost):
    """ML-DSA-87 with K in one part or in two. Each part has slots of its own and a stage of its own."""

    def __init__(s, *parts):
        s.each = [Cost(Par(87, parts=dict(Par(87).parts, K=x)), FIVE) for x in parts]
        super().__init__(s.each[0].P, FIVE)
        s.a = 1 / (s.P.p1 * (1 - s.miss))
        for c in s.each:
            s.a /= c.P.p2
        s.reach = [s.a * s.P.p1]                               # attempts for a signature that reach each part, and then the checks
        for c in s.each:
            s.reach.append(s.reach[-1] * c.P.p2)
        s.pp += sum(j * h + b for j, h, b in (c.sh["K"] for c in s.each[1:]))
        s.pb += sum(c.P.rows_of("K") for c in s.each[1:])
        s.delta = overflow(s.P, "w") + overflow(s.P, "F") + sum(overflow(c.P, "K") for c in s.each)

    def wave(s, k): return s.a, s.last, s.a - s.reach[0], s.reach[0] - s.reach[-1], s.reach[-1]

    def fetch(s, ps, k):
        if ps != s.two: return super().fetch(ps, k)
        return sum(c.fetch(ps, k) * (1 if s.flat else y / s.last) for y, c in zip(s.reach, s.each))      # among 3f + 1 it runs beside Low

    def later(s, M, f, slots, waits=True):
        """kB sent and rounds after the message, as Cost.row counts them."""
        code, s.flat, n = SL.CODE.get((M, f), (M, f)), M > 3 * f, ceil(32 / slots) * slots / s.a
        s.last = s.reach[-2] if waits or not s.flat else s.reach[0]      # attempts that reach the Mark beside which check 1 starts
        s.j2 = sum(y * c.J["K"] for y, c in zip(s.reach, s.each)) / s.last
        t = s.each[0].load(code, s.a, s.reach[0])
        for y, c in zip(s.reach[1:], s.each[1:]):
            t.update(c.load(code, 0, s.reach[-1] if ONCE else y))
        u = s.ahead(M, f, t, s.reach[-1], slots, code)[0]
        b = s.batch(M, f, t["products"] * n, (t["in_q"] + t["in_p"] + s.reach[-1] * s.gate * f) * n, t["prod_p"] * n, s.flat, slots)
        p = s.after(M, M, f, 1, s.flat, slots, slots > 1)
        return (u + b["up"] / n + p["up"]) / 1e3, p["rounds"] + (2 if s.flat else 3) * sum(s.reach[1:-1])      # Shift and Mark, or Fetch, Shift and Mark


print("3. A third stage on ML-DSA-87")
two, plain = Staged(Par(87).parts["K"]), Cost(Par(87), FIVE)
check("with K in one part the count returns the rows of Cost.row", all(abs(x - plain.row(M, f, None, k, 32, 1, k > 1)[key]) < 1e-9 for M, f, k in FULL + SPARE for x, key in zip(two.later(M, f, k), ("up", "rounds"))))
check("on slots these rows lie within 3% of the count by rounds", all(0.97 < two.later(*r)[0] / Slots(Par(87), FIVE, *r).later()["up"] < 1 for r in SPARE))
DIGITS = {768: ((5, 5), (6, 4)), 512: ((5, 4), (4, 5), (6, 4))}
pairs = [(a, b) for a in range(9, 17) for b in range(9, 17) if Staged((768, a, 5, 5), (512, b, 5, 4)).delta <= 2 ** -70.5]
slots = dict(zip((768, 512), min(pairs, key=sum)))
print(f"   K has {two.J['K']} slots and is spent {two.reach[0]:.2f} times, at delta 2^{log2(two.delta):.2f}; parts of three and two polynomials need {slots[768]} and {slots[512]} slots for delta under 2^-70.5")
most = [0, 0]
for order in ((768, 512), (512, 768)):
    forms = [Staged(*[(n, slots[n], *d) for n, d in zip(order, ds)]) for ds in product(*[DIGITS[n] for n in order])]
    print(f"   {order[0] // 256} polynomials and then {order[1] // 256}, spent {forms[0].reach[0]:.2f} and {forms[0].reach[1]:.2f} times. M, f, slots: kB in two stages | in three, saved | the same if check 1 waits | rounds more")
    for r in FULL + SPARE:
        (x, y), (u, v), (w, _) = two.later(*r), *(min(c.later(*r, waits) for c in forms) for waits in (False, True))
        most = [max(most[0], 1 - u / x), max(most[1], 1 - w / x)]
        print(f"      {r}: {x:.1f} | {u:.1f}, {100 * (1 - u / x):.2f}% | {w:.1f}, {100 * (1 - w / x):.2f}% | {v - y:.1f}")
check("with check 1 where two stages have it, the third stage saves under 1%% in each row (%.2f%% at most; %.2f%% if check 1 waits)" % (100 * most[0], 100 * most[1]), most[0] < 0.01)
if ONCE:
    sys.exit(len(bad) != 1)

print("4. kB sent on ML-DSA-44 and on ML-DSA-87 over those on ML-DSA-65, from sets_yedoma_costs.out: least and most")
blocks = {b.split("\n")[0]: b.split("\n")[1:] for b in (Path(__file__).resolve().parent / "sets_yedoma_costs.out").read_text().split("\nML-DSA-")}
FORMS = (("no spare party", r"^\(\d+, \d+\) ([\d.]+);"), ("all online on slots", r"^\(\d+, \d+, \d+\) ([\d.]+);"), ("any 2f + 1 online", r"2f \+ 1 sign ([\d.]+);"), ("with the levers", r"levers ([\d.]+);"),
         ("robust, calm", r"^robust \d+ ([\d.]+);"), ("robust, f left out", r"f left out ([\d.]+);"))
sent = lambda block, form: [float(m[1]) for line in blocks[block] for m in [re.search(form, line)] if m]
every = {44: [], 87: []}
for name, form in FORMS:
    base = sent("65, profile built", form)
    ratios = {n: [a / b for a, b in zip(sent(block, form), base, strict=True)] for n, block in ((44, "44, profile two"), (87, "87, profile five"))}
    print(f"   {name}, {len(base)} sizes: " + "; ".join(f"{min(v):.2f} to {max(v):.2f}" for v in ratios.values()))
    for n in every:
        every[n] += ratios[n]
print("   these 30 cells, one attempt at a time: " + "; ".join(f"{min(v):.2f} to {max(v):.2f}, mean {sum(v) / len(v):.2f}" for v in every.values()))
MANY = r"at once (\d+) in [\d.]+, (\d+) in [\d.]+, (\d+) in [\d.]+ .* first from 6 and 8: \d+, [\d.]+; (\d+), ([\d.]+)"
many = {n: [[float(x) for x in m.groups()] for line in blocks[block] for m in [re.search(MANY, line)] if m] for n, block in ((44, "44, profile two"), (65, "65, profile built"), (87, "87, profile five"))}
for name, here, there in (("four at once", lambda x: x[0], lambda x: x[0]), ("six at once", lambda x: x[1], lambda x: x[1]), ("eight at once", lambda x: x[2], lambda x: x[2]),
                          ("six at once against eight, at about equal rounds", lambda x: x[1], lambda x: x[2]), ("a first batch of eight, over its chance to sign", lambda x: x[3] / x[4], lambda x: x[3] / x[4])):
    print(f"   {name}, {len(many[65])} sizes: " + "; ".join("%.2f to %.2f" % (min(v), max(v)) for n in (44, 87) for v in [[here(a) / there(b) for a, b in zip(many[n], many[65], strict=True)]]))
sys.exit(1 if bad else 0)
