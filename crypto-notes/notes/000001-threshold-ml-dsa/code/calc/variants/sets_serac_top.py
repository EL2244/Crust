"""The rounding on 44 cells: tables, counts, ranges and what a dither hides (proofs/other-sets-serac.md, section 2).

Run:  python3 sets_serac_top.py   (about a minute)
"""
import json
import sys
from itertools import product
from math import lgamma, log, log2

import numpy as np

import _cores as CO
import _sets_serac_top as TOP
from _sets_serac import Q, core44, rank11, through, top44
from _sets_serac_round import Rounding, crt, picked, value

bad, rng = [], np.random.default_rng(44)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def right(counts):
    x = np.array(list(product((0, 1), repeat=sum(counts)))).T
    at = np.cumsum((0,) + counts)
    code, read = TOP.table([list(x[at[i]:at[i + 1]]) for i in range(5)], 3)
    want = (3 + sum(x[at[i]:at[i + 1]].sum(0) << i for i in range(5))) % 11
    return all(read[w] == v for w, v in zip(sum(c << i for i, c in enumerate(code)).tolist(), want.tolist())) and sum(r is not None for r in read) == 11


print("1. Tables: counts in the five columns | Shows, products, rounds")
for c, t in TOP.TABLES.items():
    print("  ", c, "|", len(t["shows"]), sum(len(s["products"]) for s in t["shows"]), t["rounds"])
check("each table gives one code word for each residue, on all inputs and in all five turns", all(right(c[-r:] + c[:-r] if r else c) for c in TOP.TABLES for r in range(5)))
t = TOP.TABLES[2, 1, 1, 1, 1]["shows"][0]["products"]
keep = t.pop()
check("control: with one product left out the table for six bits fails", not right((2, 1, 1, 1, 1)))
t.append(keep)

print("\n2. Shows for one place: f, lines, dealers, rank modulo 11 | a core at b = 18 with 5, 6, 7 kept bits, on 16 cells | the top of an attempt with f + 1 dithers; through the chain of this matrix; with none; on 16 cells")
used = [dict(k=1, dealers=f + 1, weight=f + 1, f=f) for f in (1, 2, 3)] + [m for m in CO.MATRICES if (m["f"], m["k"], m["dealers"], m["weight"]) in ((3, 2, 6, 4), (4, 3, 9, 5), (8, 4, 17, 9), (8, 5, 20, 10), (12, 5, 25, 14))]
for m in used:
    text, f = json.dumps(m), m["f"]
    cs = [core44(text, 18, k) for k in (5, 6, 7)]
    print("  ", f, m["k"], m["dealers"] - (m["k"] == 1), rank11(text, f), "|", ", ".join("%.1f" % c[0] if c[0] < 300 else "-" for c in cs), ", %.1f |" % CO.shows(m, 22),
          ", ".join("%.1f" % (1 + top44(c[2], f + 1)[0]) if c[0] < 300 else "-" for c in cs), "; %s; %.1f;" % ("%.1f" % (1 + through(text, cs[1][2])[0]) if m["k"] > 1 else "-", 1 + top44(cs[1][2], 0)[0]), CO.column_shows([f + 3] + [f + 2] * 3))
check("control: two equal lines have no rank modulo 11", not rank11(json.dumps(dict(k=2, cols=[[[1, 1], 9]])), 1))
weak = [m for m in CO.MATRICES if not rank11(json.dumps(m), m["f"])]
print("   listed matrices that fail the rule modulo 11 (f, lines, dealers, weight):", [(m["f"], m["k"], m["dealers"], m["weight"]) for m in weak])
signs = lambda m: (np.array([x for x in product((-1, 0, 1), repeat=m["k"]) if any(x)]) @ np.array([col for col, c in m["cols"] for _ in range(c)]).T % 11 != 0).sum(1).min()
check("each of them passes a test on sums and differences of lines alone", all(signs(m) > m["f"] for m in weak))

print("\n3. Gates on values: the lift lies in the range of the lemma, for honest strings and for strings that cheaters choose")


def trial(m, b, j, j2, groups, n, cheat=False, grid=True, wrong=0, chain=False):
    R, f = Rounding(m, b, j, j2, 6, groups), m["f"]
    D = R.E.shape[1]
    B = rng.integers(0, 2 ** 23, (D, n))
    if cheat:      # ends of the range, and digits under the cut all ones or all zeros
        B = np.where(rng.random((D, n)) < 0.5, B | (2 ** (23 - b) - 1), B >> (23 - b) << (23 - b))
        B = np.where(rng.random((D, n)) < 0.2, rng.choice([0, 1023, 1024, 2 ** 23 - 1, 2 ** 23 - 1025], (D, n)), B)
    xi = B - (B >> 10)
    a = -xi % 44
    four, eleven = a % 4, a % 11
    if cheat:      # any bits for the first f dealers: a known shift
        four[:f], eleven[:f] = rng.integers(0, 4, (f, n)), rng.integers(0, 16, (f, n))
    shift = R.E @ (crt(four, eleven) + xi)
    lines, made = R.core(list(B), list(four), list(eleven)), R.shows
    low, high, gap = 0, 0, (Q - 1) // (44 << j)
    h = rng.integers(0, 16 if cheat else 11, (D, n))
    via = R.through(list(h), through(json.dumps(m), core44(json.dumps(m), b, 6)[2])[2]) if chain else None
    for l, line in enumerate(lines):
        J = rng.integers(0, 44 << j2, n) << j - j2 if grid else rng.integers(0, 44 << j, n)
        u4, u11 = rng.integers(0, 4, (f + 1, n)), rng.integers(0, 16 if cheat else 11, (f + 1, n))
        w1 = R.attempt(line, J, list(u4), via[l] if chain else list(u11))[1]
        u11 = np.vstack([R.E[l] @ h % 11, np.zeros((f, n), int)]) if chain else u11
        x = (R.E[l] @ xi + 44 * gap * J) % Q
        X = x + Q * ((crt(u4, u11).sum(0) + shift[l] + wrong - x) % 44)      # x modulo q and the dithers modulo 44
        lift = (X - Q * w1 + 22 * Q) % (44 * Q) - 22 * Q
        low, high = max(low, int((-lift - R.minus[l]).max())), max(high, int((lift - Q - R.plus[l]).max()) + 1)
    return low <= 0 and high <= 0, made / m["k"], (R.shows - made) / m["k"], (R.plus + R.minus).max()


for m, (b, j, j2, groups) in zip(used, ((17, 5, 5, (3, 2)), (17, 6, 5, (3, 2)), (18, 6, 5, (3, 2)), (18, 6, 5, (3, 2)), (18, 6, 5, (3, 2)), (18, 7, 5, (3, 2)), (18, 7, 5, (3, 2)), (19, 6, 6, (3, 3)), (18, 7, 5, (2, 2, 1)))):
    x, y, c = trial(m, b, j, j2, groups, 200000), trial(m, b, j, j2, groups, 200000, cheat=True), core44(json.dumps(m), b, 6)
    pre = sum(2 ** g - g - 1 for g in groups)
    check(f"f {m['f']}, {m['k']} lines, b {b}, cells {j}, {j2}: in range; {x[1]:.1f} and {x[2]:.1f} Shows by the plan; widest cut {x[3]}",
          x[0] and y[0] and abs(x[1] - c[0] - pre) < 1e-9 and abs(x[2] - top44(c[2], m["f"] + 1)[0] - len(groups)) < 1e-9)
for m in (used[3], used[4], used[7]):
    x, y = trial(m, 18, 7, 5, (3, 2), 100000, chain=True), trial(m, 18, 7, 5, (3, 2), 100000, cheat=True, chain=True)
    check(f"picks through the chain, f {m['f']}, {m['k']} lines: in range; {x[2]:.1f} Shows ran for an attempt", x[0] and y[0] and abs(x[2] - through(json.dumps(m), core44(json.dumps(m), 18, 6)[2])[0] - 2) < 1)
core, dither = (Rounding(next(m for m in CO.MATRICES if (m["f"], m["k"], m["dealers"]) == key), 19, 6, 6, 7, (3, 3)) for key in ((8, 5, 17), (8, 4, 17)))
B, h, off = rng.integers(0, 2 ** 23, (17, 20000)), rng.integers(0, 16, (17, 20000)), 0
xi = B - (B >> 10)
for (l, line), (e, via) in product(enumerate(core.core(list(B), list(-xi % 4), list(-xi % 11))), zip(dither.E, dither.through(list(h), 2))):
    J, four = rng.integers(0, 44 << 6, 20000), rng.integers(0, 4, (9, 20000))
    x = (core.E[l] @ xi + 44 * ((Q - 1) // (44 << 6)) * J) % Q
    lift = (x + Q * ((crt(four.sum(0) % 4, e @ h % 11) - x) % 44) - Q * core.attempt(line, J, list(four), via)[1] + 22 * Q) % (44 * Q) - 22 * Q
    off += int(((lift < -core.minus[l]) | (lift >= Q + core.plus[l])).sum())
check("a core on five lines beside picks on four, as at 17 of 25: in range on all 20 pairs of lines", off == 0)
check("controls: a sum of cells off its grid, and a dither that is off by one, leave the range", not trial(used[4], 18, 7, 5, (3, 2), 50000, grid=False)[0] and not trial(used[4], 18, 7, 5, (3, 2), 1000, wrong=1)[0])

print("\n4. What one hidden dither hides: the largest ratio of the chances of an arc on two carries")
ratio = {}
for name, law in (("picked under 11", lambda n: crt(rng.integers(0, 4, n), picked(rng, n)[0])), ("four bits with no pick", lambda n: crt(rng.integers(0, 4, n), rng.integers(0, 16, n))), ("modulo 4 only", lambda n: crt(rng.integers(0, 4, n), 0))):
    p = np.bincount(law(4400000), minlength=44) + 1e-9
    ratio[name] = float((p / np.roll(p, 1)).max())
    print(f"   {name}: {ratio[name]:.3g}")
check("a picked dither hides the carry, and the two controls show it", ratio["picked under 11"] < 1.02 and min(ratio["four bits with no pick"], ratio["modulo 4 only"]) > 1.9)
tail = lambda n, count: log2(sum(2.718281828459045 ** (lgamma(count + 1) - lgamma(i + 1) - lgamma(count - i + 1) + i * log(11 / 16) + (count - i) * log(5 / 16) + 300) for i in range(max(n - 3000, 0), n))) - 300 / log(2)
short = {n: tail(n, picked(rng, n)[1]) for n in (1, 16, 256, 4096, 65536)}
check("too few candidates pass with chance, log2, at n places: " + ", ".join(f"{n}: {v:.0f}" for n, v in short.items()), max(short.values()) < -114)

print("\n5. The option: two tops on one block, modulo 11, less the public parts")
R = Rounding(used[4], 18, 7, 5, 6, (3, 2))
B, alpha = rng.integers(0, 2 ** 23, (R.E.shape[1], 20000)), rng.integers(0, 11, (R.E.shape[1], 20000))
line, near = R.core(list(B), list(-(B - (B >> 10)) % 4), list(alpha))[0], {}
for name, new in (("new picks by all dealers of the group", R.through(list(rng.integers(0, 11, B.shape)), 2)[0]), ("no new pick", [])):
    J = rng.integers(0, 44 << 5, (2, 20000)) << 2
    w = [R.attempt(line, x, list(rng.integers(0, 4, (9, 20000))), k)[1] - (x >> 7) for x, k in zip(J, ([], new))]
    carry = [(value(line[0]) + (x % 2 ** 7 >> 2)) >> 5 for x in J]
    near[name] = float(((w[1] - w[0] - carry[1] + carry[0]) % 11 == 0).mean())
    print(f"   {name}: the difference is that of the two carries at a share {near[name]:.3f} of the places, and the carries differ at {(carry[0] != carry[1]).mean():.3f}")
check("new picks hide the difference of two carries (1/11), and the control shows it", abs(near["new picks by all dealers of the group"] - 1 / 11) < 0.01 and near["no new pick"] == 1)

print("\n6. The own tie modulo 11 on values")
B = rng.integers(0, 2 ** 23, (40000, 8))
form = lambda B, a: sum((B >> i & 1) * (2 ** i % 11) for i in range(10)) + a
true = -(B - (B >> 10)) % 11
false = true.copy()
false[:, 3] = (true[:, 3] + rng.integers(1, 11, 40000)) % 11
rate = lambda a, n: float(np.all([(rng.integers(0, 11, B.shape) * form(B, a)).sum(1) % 11 == 0 for _ in range(n)], axis=0).mean())
check("true bits pass all sums; one false number passes one sum with %.4f and two with %.4f; the form is at most %d" % (rate(false, 1), rate(false, 2), sum(2 ** i % 11 for i in range(10)) + 15),
      rate(true, 3) == 1 and abs(rate(false, 1) - 1 / 11) < 0.01 and abs(rate(false, 2) - 1 / 121) < 0.003)
sys.exit(1 if bad else 0)
