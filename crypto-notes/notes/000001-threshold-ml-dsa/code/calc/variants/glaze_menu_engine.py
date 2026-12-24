#!/usr/bin/env python3
"""Section 6 of proofs/glaze-menu.md: free places, summed differences, the wired coin, the lane by forms, and their prices.
Run: python3 glaze_menu_engine.py   (from code/calc/variants; needs numpy, scipy and mpmath; about six minutes)

kB sent; received by one party (mean rounds). Controls: with no change the count returns six printed cells, and the solver of spans, the lane and the tape each have a case that must fail.
"""
import collections
import random

import _glaze_sized as sized
import _lasting_program as program
from _glaze_menu_engine import *
from _menu_engine_program import COMBS, PLANS, SUMS, coin, comb_plan, plan, safe_root, squares_of

by, P_ = {r.no: r for r in sized.ROWS}, wired.P
show = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (x["cost"][0] / 1e3, x["cost"][1] / 1e3, x["rounds"])


def masses(n):
    m = [1]
    for a in SUMS[n]["weights"]:
        m = [x + y for x, y in zip(m + [0] * a, [0] * a + m)]
    return [sum(x for x, k in zip(m, SUMS[n]["count"]) if k == c) for c in range(-1, n + 1)]


def played(n, name, points, rng, lie=None, seven=True):
    """One coin in the clear: whether u + the last opening is the value, masks, rounds, and the gap of one lane less the weighted errors."""
    bits = COMBS[points][0]
    table = program.COMB.get(points) or [rng.randrange(program.LN2) for _ in range(points)]
    chain = [c * program.LN2 for c in range(n)] + [program.FAR]
    size = n + bits + wired.shape(name, points)[0]
    a = {**{i: rng.randrange(1, P_) for i in range(size)}, "u": rng.randrange(P_)}
    at = lambda f: sum(c * math.prod(a[i] for i in k) for k, c in f.items()) % P_
    seen = itertools.count()
    log = coin(n, name, points, chain, table, lambda rd, f: (at(f) + 3 * at(f) * (next(seen) == lie)) % P_, sqrt=safe_root)
    b = [int(a[i] == safe_root(a[i] ** 2 % P_)) for i in range(n + bits)]
    value = chain[SUMS[n]["count"][sum(w * x for w, x in zip(SUMS[n]["weights"], b))]] + table[sum(x << i for i, x in enumerate(b[n:]))]
    psi = [rng.randrange(P_) for _ in log]
    whole = wired.add(*[(w, f) for w, (_, f, _) in zip(psi, log)])
    forms = squares_of({k: c for k, c in whole.items() if len(k) == 2}, size, sqrt=safe_root)
    left = sum(w * t for w, (_, _, t) in zip(psi, log)) - at({k: c for k, c in whole.items() if len(k) < 2})
    right = sum((7 if i == size and seven else 1) * sum(x * a[j] for j, x in enumerate(f)) ** 2 for i, f in enumerate(forms))
    known, todo = set(range(n + bits)), [f for _, f, _ in log[n + bits:]]
    while True:  # an order in which each opening has a slot of its own that it fixes, given the earlier slots
        new = [(f, x) for f in todo for x in [{i for k in f for i in k} - known] if len(x) == 1 and sum(x <= set(k) for k in f) == 1 and all(k.count(i) < 2 for k in f for i in x)]
        if not new:
            break
        known, todo = known | new[0][1], [f for f in todo if f is not new[0][0]]
    return (a["u"] + log[-1][2] - value) % P_ == 0, not todo, log[-1][0] - 1, (left - right) % P_, sum(w * (t - at(f)) for w, (_, f, t) in zip(psi, log)) % P_, len(log)


def free_place(p, rng, runs=20000):
    """A free place at the constants of SA, with one column: bits of the sample, keys that miss their tags, and the top bit of the values."""
    c, miss, top, ones = smp.C, 0, 0, 0
    mod = {"P": smp.P, "Q": smp.Q}[p]
    ce, cut_ = c["Q2"] // mod, c["cut"][p]
    for _ in range(runs):
        os_, lt, er, delta, dt = rng.randrange(c["Q2"]), rng.randrange(c["Q2"]), round(rng.gauss(0, 2 ** 19.9)), rng.randrange(-1024, 1024), round(rng.gauss(0, 2 ** 32.2))
        whole, x = divmod((os_ + er) % c["Q2"], ce)
        w, bar = -whole % mod, (x >> cut_ << cut_) + 2 ** (cut_ - 1)
        margin = c["W"] + 1024 * abs(x - bar)
        sh = next(s for s in (ce // 256 * (97 * i % 256) for i in range(256)) if margin <= (lt + dt + s) % c["Q2"] % ce < ce - margin)
        miss += ((delta * bar - (delta * os_ - lt) + sh) % c["Q2"] // ce - (lt + dt + sh) % c["Q2"] // ce - delta * w) % mod != 0
        top, ones = max(top, x >> cut_), ones + (2 * w >= mod)
    return top.bit_length(), miss, ones / runs


def tape(new, p=13):
    """One source, modulo 13, with a coordinator that returns the true square if iv is 0 and else four times the square. For each point (square, sign, entry for r, entry for r') it counts the runs."""
    root, runs = {x * x % p: x for x in range(1, p // 2 + 1)}, collections.Counter()
    for a, r, r2 in itertools.product(range(1, p), range(p), range(p)):
        iv, sq = r * r2 % p, a * a % p
        told = sq if iv == 0 else 4 * sq % p
        true, seen = int(a == root[sq]), (1 + a * pow(root[told], -1, p)) * pow(2, -1, p) % p
        runs[sq, true, ((true if new else seen) - r) % p, iv if r else r2] += 1
    whole = len(root) * 2 * p * p
    return whole, whole - len(runs), sum(v > 1 for v in runs.values())


if __name__ == "__main__":
    old = {n: firsts_e(by[n], True, NONE) for n in (44, 57, 68)}
    seen = [show(best(old[44], 22)), show(best(old[44], 26)), show(often_e(by[44], 7.5, NONE)), show(best(old[57], 22)), show(best(old[68], 16)), show(often_e(by[68], 7.5, NONE))]
    ok = [x.split(" (")[0] for x in seen] == ["485; 317", "452; 308", "449; 235", "229; 217", "75; 136", "60; 100"]
    print("controls: %s (printed 485; 317, 452; 308, 449; 235, 229; 217, 75; 136, 60; 100): %s" % (" | ".join(seen), "hold" if ok else "MISSED"))
    rng = random.Random(1)
    x = [free_place(p, rng) for p in "PQ"]
    ok = ok and [y[:2] for y in x] == [(15, 0), (16, 0)] and all(abs(y[2] - 0.5) < 0.015 for y in x)
    print("1. A free place at P and at Q: bits, false keys of 20,000, share of values over p / 2: %s" % x)
    good = all(masses(n) == [0] + [2 ** (n - 1 - c) for c in range(n)] + [1] for n in SUMS)
    ok = ok and good
    print("2. Sums: chain, values | %s | each count has its mass: %s" % ("; ".join("%d, %d" % (n, values(n)) for n in SUMS), good))
    spans = {k: all(b is not None for b in plan(k)["by"][:-1]) for k in PLANS}, {c: all(comb_plan(c)["solve"]([int(i == j) for i in range(c)]) is not None for j in range(c)) for c in COMBS}
    less = wired.solver([[int(i == j) for i in range(3)] for j in range(2)])([0, 0, 1])
    ok = ok and all(spans[0].values()) and all(spans[1].values()) and less is None and plan("4c")["by"][-1] is None
    print("   plans: name, values reached; masks, rounds, opened with the products, samples and crosses of a band, at the comb of 64 | %s" % "; ".join("%s, %d; %s" % (k, v[5], wired.shape(k, 64)) for k, v in PLANS.items()))
    print("   all powers lie in the span: %s; all tables of 16, 32, 64 and 128 points: %s; control, one power more on plan 4c: %s" % (all(spans[0].values()), all(spans[1].values()), plan("4c")["by"][-1]))
    print("   chain, comb | slots and rounds of a coin: tree; line; wired")
    for n, c in ((7, 16), (9, 64), (11, 64), (13, 64), (14, 64), (16, 64), (17, 64), (18, 64), (19, 64), (16, 32), (14, 16), (11, 128)):
        z = programs(n, c, ALL)
        runs = [played(n, y[0], c, rng) for y in z if y[0] in PLANS for _ in range(8)]
        lies = [played(n, y[0], c, rng, lie=i) for y in z if y[0] in PLANS for i in range(0, n + COMBS[c][0] + y[2] + 1, 3)]
        good = all(u[0] and u[1] and u[3] == 0 for u in runs) and all(u[3] == u[4] != 0 for u in lies)
        ok = ok and good
        print("   %d, %d | %s | %d coins are true, on masks that follow one by one from the openings, and leave no gap, and %d false openings leave the weighted error: %s" % (n, c, "; ".join("%s %d, %d" % (y[0], y[1] + y[2] + 1, y[4]) for y in z), len(runs), len(lies), good), flush=True)
    bad = sum(played(13, "3b", 64, rng, seven=False)[3] != 0 for _ in range(20))
    ok = ok and 4 <= bad <= 16
    print("   control, with no weight 7 on the last spare slot the lane fails on true coins in %d of 20" % bad)
    worst = max(2.0 ** float(y[1]) + 1.01 * 5 * c["slots"] * (46 * 2 ** -104.04 + 45 * 2 ** -104.62) for c in levers.CLASSES + [levers.WIDE, levers.engine.ROWS["late 256"]] for y in levers.fitter.rows.figures("", c) if "iota" in y[0])
    ok = ok and worst < 2.0 ** -78 and max(1 + s[4] / s[3] for s in (wired.shape(k, c) for k in PLANS for c in COMBS)) < 6
    print("3. Products for a sample, at most %.2f; log2 of iota with six: %.2f; a false carry in a session at this ratio, at most %.4f; a void coin 2^%.1f" % (
        max(1 + s[4] / s[3] for s in (wired.shape(k, c) for k in PLANS for c in COMBS)), log2(worst), max(6 * c["slots"] * max(levers.fitter.slip(c, s) for s in range(5, 33)) for c in levers.CLASSES), log2(83 / P_)))
    seeds, order = 4 * (256 + 6 * 256 + 65) + 1, (tape(True), tape(False))
    ok = ok and order[0][1:] == (0, 0) and min(order[1][1:]) > 0 and 62 + 31 <= 127
    print("   seeds of a session with six products: %d, and %d with noises and dithers, log2 of their term %.1f; tags before a failure, at most %d of 127" % (seeds, seeds + 2608, log2(seeds + 2608) - 332, 62 + 31))
    print("   the tape modulo 13: points, with no run, with two: %s on the true bits; control, %s on the formula of the view" % order)
    steps = [("Y", NONE), ("free places, sums", Eng(1, 0, 0, 0, 0, 0)), ("wires", Eng(1, 1, 0, 0, 0, 0)), ("key once, nodes, words", Eng(1, 1, 1, 1, 1, 0)), ("hashed projections", ALL)]
    print("4. change | first signature, pools repeat, within 16; 18; 22; 26; 40 rounds | a set that signs often, within 7.5; 10")
    for n in (44, 57, 68):
        for name, e in steps:
            z = firsts_e(by[n], True, e, aheads=(1,))
            print("%d, %s | %s | %s; %s" % (n, name, "; ".join(show(best(z, m)) for m in (16, 18, 22, 26, 40)), show(often_e(by[n], 7.5, e)), show(often_e(by[n], 10, e))), flush=True)
    print("5. row | within 16; 18; 22; 26 | chance 0.99 within 20 | often, 7.5; 10 | within 22: plan, stages x blocks, at once, groups, blocks under a node, key once, hashed; slots, pools, products for a sample")
    for n in (44, 49, 57, 58, 45, 54, 64, 68, 65):
        z, s = firsts_e(by[n], True, aheads=(1,)), firsts_e(by[n], False)
        x = best(z, 22)
        print("%d | %s | %s | %s; %s | %s, %d x %d, %d, %d, %d, %d, %d; %d, %.2f, %.2f" % (n, "; ".join(show(best(z, m)) for m in (16, 18, 22, 26)), show(best(s, 20)), show(often_e(by[n], 7.5)), show(often_e(by[n], 10)),
              x["program"], x["stages"], x["j"], min(x["at_once"], x["stages"]), x["groups"], 2 ** x["node"], x["key"], x["hashed"], x["slots"], x["pools"], x["ratio"]), flush=True)
        if n == 44:
            print("   by part, sessions, blocks, calls, key: %s; before: %s" % tuple(", ".join("%.0f; %.0f" % (u / 1e3, v / 1e3) for u, v in y["parts"]) for y in (x, best(old[44], 22))))
    print("   products for a sample within 22 rounds, with no hashed projections and in the program of Y: %s" % "; ".join("%d, %.2f and %.2f" % (
        n, best(firsts_e(by[n], True, steps[3][1], aheads=(1,)), 22)["ratio"], best(old[n] if n in old else firsts_e(by[n], True, NONE), 22)["ratio"]) for n in (44, 49, 57)), flush=True)
    print("6. Smaller blocks: row, block | within 22; 26 | often, 7.5 | ripple in nats")
    for n, k in ((44, 11), (44, 8), (57, 8)):
        z, r = firsts_e(by[n], True, k=k, aheads=(1,)), by[n]._replace(k=k)
        print("%d, %d | %s; %s | %s | %.4f" % (n, k, show(best(z, 22)), show(best(z, 26)), show(often_e(by[n], 7.5, k=k, js=range(1, 13))), sized.ripple_cost(r, sized.rippled(r))))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
