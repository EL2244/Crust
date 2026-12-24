#!/usr/bin/env python3
"""Counts behind the lemmas on ready pools (proofs/glaze-menu-rounds.md), and the folded check on programs in stacks, in the clear.
Run: python3 menu_rounds_ready_counts.py   (from code/calc/variants; needs numpy, scipy and mpmath; about five minutes)

Controls: the counts return those of the files on checked coins and eager proofs, a width under the largest unit has no layout, and a fold that leaves one weight out passes a false value.
"""
import random
import sys
from math import log2, sqrt

import lasting_samples_relation as rel
from _menu_rounds_stacks import *

COLS = 8


def cleared(c, width, rng, lie=None, blind=None, coins=2):
    """A pool in the clear: whether all coins are true, whether all claims hold, and the opened labels of coin 1."""
    place, n, prods, _, read = layout(c, coins, 1, 2, width, COLS)
    a = obj(rng.randrange(1, P) for _ in range(n))
    at = lambda f: sum(y * (1 if v is None else a[place[v[1]]] * a[place[v[2]]] if v[0] == "x" else a[place[v]]) for v, y in f.items()) % P
    known, forms = {k: {} for k in range(coins)}, {}
    while "last" not in known[0]:
        for k in known:
            new = {x: named(k, f) for x, f in c.open(known[k]).items()}
            forms.update({(k, x): f for x, f in new.items()})
            known[k].update({x: at(f) * (4 if (k, x) == lie and x[0] == "sq" else 1) % P + ((k, x) == lie and x[0] != "sq") for x, f in new.items()})
    bits = lambda k: [int(a[place["s", k, i]] <= P // 2) for i in range(c.sources)]
    true = all((a[place["u", k]] + known[k]["last"] - c.value(bits(k))) % P == 0 for k in known)
    psi = fold.weights(rng.randbytes(32), len(forms))[0]
    psi[[e for e, x in enumerate(forms) if x == blind]] = 0
    x, listed, cut = Stacked(place, COLS, width, read, list(forms.values()), [known[k][y] for k, y in forms], psi), set(prods), lambda j: a[COLS * j:COLS * j + COLS]
    h = x.points(lambda s, t: cut(s) * cut(t) % P if (s, t) in listed else None, lambda v: a[place[v]])
    r = fold.point(rng.randbytes(32))
    total, point = x.claims(r, h, obj(at(f) for f in x.forms(r)))
    return true, all(at(f) == t % P for f, t in total + point), [y for k, y in forms if k == 1], len(set(place.values())) == len(place) and len(listed) == len(prods)


def most(width):
    """The most products in 256 samples, one of them plain."""
    sizes = lambda read: [width] * (read // width) + [read % width] * (read % width > 0)
    return max(sum(s * (s + 1) // 2 + 5 * s for s in sizes(r)) for r in range(1, 256) if r + 5 * len(sizes(r)) <= 255)


if __name__ == "__main__":
    ok, rng = [], random.Random(3)
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    seen = [0, 0]
    print("1. program, chain, comb | values; units; widths | true coins with all claims true; false openings that fail the claims")
    for c in (Plan(8, 60, "4h"), Plan(9, 60, "3d"), Plan(10, 128, "3d"), Plan(13, 60, "4g"), Plan(15, 60, "4b"), Plan(17, 60, "5b"), Plan(18, 60, "5c"), Plan(19, 64, "5d"), Levers(10, 128, False), Levers(18, 64, True), Levers(9, 60, False), Levers(17, 60, True), Wires(10, 128), Wires(9, 60), Wires(17, 60)):
        low = max(4, max(map(len, c.units)))
        widths = sorted({low, (low + 16) // 2, 16})
        runs = [cleared(c, w, rng) for w in widths for _ in range(2)]
        lies = [cleared(c, widths[e % len(widths)], rng, (1, x)) for e, x in enumerate(runs[0][2])]
        seen = [seen[0] + 2 * len(runs), seen[1] + len(lies)]
        check(all(x[0] and x[1] and x[3] for x in runs) and not any(x[1] for x in lies) and (low == 4 or stacks(c.units, low - 1) is None), "%s, %d, %d | %d; %s; %s | %d; %d" % (
            c.name, c.n, c.points, c.sources + c.masks, sorted(map(len, c.units), reverse=True), widths, 2 * len(runs), len(lies)))
    c = Plan(9, 60, "3d")
    blind = [[cleared(c, 16, rng, (1, x), (1, x))[:2] for _ in range(4)] for x in ((0, c.sources), (0, c.sources + 1), (1, 0))]
    check(all((False, True) in y for y in blind), "in all %d true coins and %d false openings; control: with no weight on iv, on the square of r or on t a false coin passes" % tuple(seen))
    tops = {w: most(w) for w in range(4, 17)}
    seeds = lambda prods, partners, verifiers, handed: 1 + 4 * (256 + 1 + 1 + prods) + 4 * (1 + handed + 20 * partners) + 4 * (1 + verifiers + 20 * verifiers) * (verifiers > 0)
    check(max(tops.values()) == 2592 and seeds(2592, 31, 0, 31) == 14009 and seeds(2592, 31, 16, 0) < 2 ** 14 and (16 + 1) / 2 + 5 / 256 <= 8.52,
          "2. products in a run, by width: %s; seeds %d (control, checked coins as printed: %d)" % (", ".join("%d: %d" % x for x in tops.items()), seeds(2592, 31, 16, 0), seeds(2592, 31, 0, 31)))
    plain, finer = rel.test(59, 32, 14, 2, 9, 1.1, 7651, 0.7 * sqrt(P), 391), rel.test(66, 32, 14, 2, 7, 1.1, 10436, 0.7 * sqrt(P), 391)
    trial = lambda t, each: 4 / t["kept"] * (2.0 ** t["clip"] / (2 - t["kept"]) + 2.0 ** each)
    draws, units = lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7, 9 * 2.0 ** 44
    one, host = draws(16, 279 + 73 + 94) + draws(1, 320), lambda b, k: draws(16, 140 + 269 * b + 320) / k
    rest = 2.0 ** 64 * (draws(31, 113 + 128) + draws(1, 31 * 5)) + 2 ** 10 * 32 * (2 ** -24.3 + draws(31, 8207))
    worst = max(one, host(18, 6), host(14, 9))
    check(units * trial(plain, -87.3) < 2.0 ** -37 and units * trial(finer, -87.1) < 2.0 ** -31.5 and units * one < 2.0 ** -35 and units * worst < 2.0 ** -33 and 2.0 ** 72 * worst + rest < 0.005 and "%.1f" % log2(units * trial(plain, -87.3)) == "-37.4",
          "3. log2 nats at 9 x 2^44 proofs: trials %.1f (control, eager proofs as printed: -37.4), finer %.1f; samples %.1f, with a host %.1f; at 2^72: trials %.1f and %.1f, iota %.4f" % (
              log2(units * trial(plain, -87.3)), log2(units * trial(finer, -87.1)), log2(units * one), log2(units * worst), log2(2.0 ** 72 * trial(plain, -87.3)), log2(2.0 ** 72 * trial(finer, -87.1)), 2.0 ** 72 * worst + rest))
    marks = -64.7 + log2(20 * 466 * 25 * 16), -64.7 + log2(20 * (113 * 25 * 24 + 133 * 25 * 16)), -64.7 + log2(20 * (140 + 269 * 18 + 20) * 16)
    check(max(marks) < -41 and 140 + 269 * 28 + 20 * 24 == 8152 < 2 ** 13 and 4 ** 8 - 1 + 3 * 2155 == 72000,
          "4. log2 of a false mark: a call %.1f, a session %.1f, the longest call of a listed host %.1f; places of a host at most 8,152; nine limbs reach 72,000; a refusal at iv or t in a full pool of honest parties 2^%.1f" % (*marks, log2(65536 / 24 * 84 / P)))
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
