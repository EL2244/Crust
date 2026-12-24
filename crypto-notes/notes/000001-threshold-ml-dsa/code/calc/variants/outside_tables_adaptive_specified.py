"""Roles, terms and the late draw of bytes in proofs/outside-tables-adaptive-specified.md.

Run:  python3 outside_tables_adaptive_specified.py        (about two minutes; it reads specs/outside-tables.md)
"""
import re
import sys
from collections import Counter
from fractions import Fraction as Fr
from itertools import permutations, product
from math import ceil, comb, exp, log, log2, sqrt
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []
q = 8380417
P = 60392640 * q + 1


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


text = (HERE.parents[2] / "specs" / "outside-tables.md").read_text().split("\n")
cells = lambda start: [[int(x) for x in re.findall(r"\d+", c)] for c in next(x for x in text if x.startswith(start)).strip("| ").split("|")[1:]]
ROWS = [(M, h, T1, T2) for (M, h), (T1, T2, _) in zip(cells("| $`M; h"), cells("| $`T_1, T_2"))]
arc = lambda M, c, x: [(x + i) % M for i in range(c)]

print("1. Roles, for each turn and index")
for M, h, T1, T2 in ROWS:
    k, n = M - 2 * h, h + 1
    lists = [arc(M, c, x) for x in range(M) for c in (n, T1, T2, M - h, 2 * h + 1, M)]
    check("%d helpers, %d: lists of %d, %d, %d, %d, %d and %d distinct helpers" % (M, h, n, T1, T2, M - h, 2 * h + 1, M),
          all(len(set(x)) == len(x) > h for x in lists) and n <= T1 <= T2 and M - h == h + k and M == 2 * h + k)
check("ten rows; the point -1 modulo q and the slots modulo P lie apart from the points of helpers",
      len(ROWS) == 10 and all(M < q - 1 and M < P - (M - 2 * h) for M, h, *_ in ROWS))
nodes = lambda w: 0 if w == 1 else 2 * (w // 2) - 1 + nodes((w + 1) // 2)
run = 5766 + 5632 + 129 + 6 * nodes(9) + 4 * nodes(49) + 17 * (14 * 6 + 1 + 2 * 25)      # the count of frazil_as_specified.py
check("strings with spares under one seed: %d in key generation, 4 more for the lock keys, and %d in the pieces of a kit" % (run, 6 + 8 * 9), run + 4 < 2 ** 14 and 6 + 8 * 9 < 100)

print("2. Terms at 2^128 calls, 2^70 items, 2^80 tests and 2^30 key generations, as base-2 logarithms")
lg = lambda x: log2(x.numerator) - log2(x.denominator)
Qh, Qs, Qm, nk, two = 2 ** 128, 2 ** 70, 2 ** 80, 2 ** 30, lambda e: Fr(1, 2 ** e)


def loss(k, sets, T2):
    """Bits lost on key-only forgery at the advantage 2^-k: row 3, order 256, 2^65 attempts."""
    p0, a, lack = exp(-9.13 * 3140 / (sqrt(8 / 3) * 12 * 43 * q / 2 ** 17)), 256, 2 ** -68.1
    eps = 2 ** -42.4 + 2.0 ** -52 + 2 * lack + 2.0 ** -100
    big = 1.01 * p0 * (2 * 2 ** -61.4 / a + lack + a * eps ** 2 * (1 + p0 / 2 / (1 - p0)))
    return 2.0 ** 65 * (big + T2 * 2 ** -88.4 + 6 * 2.0 ** -110) / log(2) + (k + log2(sets)) / a + log2(1.0018)


up = lambda x: "%.2f" % (ceil(100 * x) / 100)
check("control: 13 helpers with 4 corrupt lose %s and %s, as printed for the text of the proof" % (up(loss(128, 715, 9)), up(loss(192, 715, 9))),
      (up(loss(128, 715, 9)), up(loss(192, 715, 9))) == ("0.73", "0.98"))
print("   helpers; corrupt | n_0 | loss at 2^-128, 2^-192 | added term | all terms outside the bracket but ML-KEM | ciphertexts of a set-up, of a run among 25 and 64 holders")
worst = [Fr(0), Fr(0)]
for M, h, T1, T2 in ROWS:
    n0, nct = comb(M, h), 2 ** 20 * (M * (M - 1) + (M + 64) * (M + 63))
    spec = 3 * Qh ** 2 * two(512) + n0 * (2 ** 12 * Qs + 2 ** 14 * nk) * two(265) + Qh * two(420)
    eng = 3 * Qh ** 2 * two(512) + Qm * (two(256) + Fr(1, q ** 11)) + Qh * two(249)
    keys = (4 * Qh + nct) * two(256) + T2 * Qs * Qh * two(384) + 6 * Qh ** 2 * two(512)
    layer = Qm * two(256) + Qh * (2 * Qh + h * Qs) * two(512) + Qh * two(254) + Fr(Qs, P ** 4 - Qs) + Fr(2 * Qs, 2 ** 256 - Qs)
    rest = eng + keys + layer + spec + h * Qh * two(256) + Qh ** 2 * two(510) + Qh * two(319)
    worst = [max(worst[0], spec), max(worst[1], rest)]
    print("   %d; %d | %.1f | %s, %s | %.1f | %.2f | %d, %d, %d" % (M, h, log2(n0), up(loss(128, n0, T2)), up(loss(192, n0, T2)), lg(spec), lg(rest),
                                                                 M * (M - 1), (M + 25) * (M + 24), (M + 64) * (M + 63)))
check("the added term is under 2^-162, and the sum under 2^-120, also at 2^20 set-ups and runs among 64 holders", worst[0] < two(162) and worst[1] < two(120))
print("   the set-up adds %.2f bit to the ciphertexts among 13 helpers and 25 holders, and %.2f among 25 and 25" % (log2(1562 / 1406), log2(3050 / 2450)))

print("3. The hand-off on streams with refused strings: values modulo 3 from strings of two bits, where 3 is refused")


def streams(count):
    """All streams of count + 1 strings that hold count good ones."""
    return [s for s in product(range(4), repeat=count + 1) if sum(x < 3 for x in s) >= count]


def cut(s, count):
    """The places that the reader takes, and their values."""
    at = tuple([i for i, x in enumerate(s) if x < 3][:count])
    return at, tuple(s[i] for i in at)


weigh = lambda f, x: sum(a * b for a, b in zip(f, x))


def acts(order):
    """Drops the rows of corrupt givers, and marks a request that comes before the row of an honest giver.
    A request names the givers and a list of forms, each with one weight for each position of a stream."""
    out, gone, shown = [], set(), set()
    for kind, who in order:
        if kind == "row" and who in gone:
            continue
        late = kind == "ask" and any(a not in gone | shown for a in who[0])
        (gone if kind == "corrupt" else shown if kind == "row" else set()).add(who)
        out.append(("early" if late else kind, who))
    return tuple(out)


def real(order, givers, count, v):
    pairs, law = [(a, j) for a in givers for j in "jp"], Counter()
    for world in product(streams(count), repeat=len(pairs)):
        s, gone, view = dict(zip(pairs, world)), set(), []
        r = {e: cut(x, count) for e, x in s.items()}
        for kind, who in order:
            if kind == "row":
                view.append((tuple(r[who, j][0] for j in "jp"), tuple((v[who][i] - r[who, "j"][1][i] - r[who, "p"][1][i]) % 3 for i in range(count))))
            elif kind == "corrupt":
                gone.add(who)
                view.append(tuple(s[e] for e in pairs if who in e))
            else:
                read = [e for e in pairs if e[1] not in gone]
                view.append((tuple(r[e][0] for e in read), tuple(sum((e[0] + 1) * weigh(f, r[e][1]) for e in read) % 3 for f in who[1])))
        law[tuple(view)] += 1
    total = sum(law.values())
    return {x: Fr(c, total) for x, c in law.items()}


def simulated(order, givers, count, v, keeps=True):
    """It reads v[a] at the corruption of a only, and at a request one sum over honest givers for each form."""
    pairs, all_, every = [(a, j) for a in givers for j in "jp"], streams(count), list(product(range(3), repeat=count))
    lists = Counter(cut(s, count)[0] for s in all_)
    states, gone = [((), {}, {}, {}, Fr(1))], set()      # view, lists, exposed streams, rows, weight

    def listed(state, edges):
        out = [state]
        for e in edges:
            out = [(w, l if e in l else {**l, e: at}, s, rows, p if e in l else p * Fr(c, len(all_)))
                   for w, l, s, rows, p in out for at, c in ([(None, 1)] if e in l else lists.items())]
        return out

    def exposed(state, e, value):
        w, l, s, rows, p = state
        fit = [x for x in all_ if (not keeps or cut(x, count)[0] == l[e]) and value in (None, cut(x, count)[1])]
        return [(w, l, {**s, e: x}, rows, p / len(fit)) for x in fit]

    for kind, who in order:
        new = []
        for state in states:
            if kind == "row":
                new += [(w + ((tuple(l[who, j] for j in "jp"), row),), l, s, {**rows, who: row}, p / len(every))
                        for w, l, s, rows, p in listed(state, [(who, j) for j in "jp"]) for row in every]
            elif kind == "corrupt":
                mine = [e for e in pairs if who in e]
                for one in listed(state, mine):
                    part = [one]
                    for e in mine:
                        if e not in one[2]:
                            last = e == (who, "p") and who in one[3]
                            rest = lambda st: tuple((v[who][i] - st[3][who][i] - cut(st[2][who, "j"], count)[1][i]) % 3 for i in range(count))
                            part = [y for st in part for y in exposed(st, e, rest(st) if last else None)]
                    new += [(w + (tuple(s[e] for e in mine),), l, s, rows, p) for w, l, s, rows, p in part]
            else:
                read = [e for e in pairs if e[1] not in gone]
                honest = [a for a in givers if a not in gone]
                told = [sum((a + 1) * weigh(f, v[a]) for a in honest) % 3 for f in who[1]]
                for w, l, s, rows, p in listed(state, read):
                    for guess in product(range(3), repeat=len(told)) if kind == "early" else [None]:
                        x = guess or tuple((t - sum((a + 1) * weigh(f, rows[a]) for a in honest)
                                            + sum((e[0] + 1) * weigh(f, cut(s[e], count)[1]) * (1 if e in read else -1) for e in s if (e in read) != (e[0] in honest))) % 3
                                           for t, f in zip(told, who[1]))
                        new.append((w + ((tuple(l[e] for e in read), x),), l, s, rows, p / (3 ** len(told) if guess else 1)))
        states = new
        gone |= {who} if kind == "corrupt" else set()
    law = Counter()
    for w, _, _, _, p in states:
        law[w] += p
    return dict(law)


APART = ((1, 0), (0, 1))
for name, givers, count, values, asks in (("two givers, one value in a stream", (0, 1), 1, {0: (1,), 1: (2,)}, [((1,),)]),
                                          ("one giver, two values in a stream", (0,), 2, {0: (1, 2)}, [APART]),
                                          ("one giver, two requests that join two positions", (0,), 2, {0: (1, 2)}, [((1, 1),), ((1, 2),)])):
    steps = [("row", a) for a in givers] + [("corrupt", 0), ("corrupt", "j")] + [("ask", (givers, f)) for f in asks]
    orders = sorted({acts(o) for o in permutations(steps)}, key=str)
    good, early = [o for o in orders if all(k != "early" for k, _ in o)], [o for o in orders if o[0][0] == "early"]
    check("%s: real and simulated views agree on all %d orders in which rows come before requests" % (name, len(good)),
          all(real(o, givers, count, values) == simulated(o, givers, count, values) for o in good))
    check("control, %s: they differ if the bytes ignore the skips that time has shown" % name,
          real(good[-1], givers, count, values) != simulated(good[-1], givers, count, values, keeps=False))
    first = next(o for o in early if sum(k == "row" for k, _ in o) == len(givers))
    check("control, %s: they differ if the request comes before the rows" % name, real(first, givers, count, values) != simulated(first, givers, count, values))
joined = lambda forms, v: [real(o, (0,), 2, {0: v}) for o in sorted({acts(x) for x in permutations([("row", 0), ("corrupt", "j")] + [("ask", ((0,), f)) for f in forms]) if x[0][0] == "row"}, key=str)]
twice = [((1, 1),), ((2, 2),)]
check("an honest giver: requests that join two positions show the same views for values with one total", joined(twice, (1, 2)) == joined(twice, (0, 0)))
check("control: they differ for another total, and for requests on each position apart",
      all(x != y for a, b in ((joined(twice, (1, 2)), joined(twice, (1, 0))), (joined([APART], (1, 2)), joined([APART], (0, 0)))) for x, y in zip(a, b)))
sys.exit(1 if bad else 0)
