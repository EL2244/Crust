#!/usr/bin/env python3
"""The figures of proofs/glaze-menu-descriptions.md: attempts in a session, terms in runs under a count of starts, the pick loops under one budget, and key generation over many descriptions.
Run: python3 glaze_menu_counts.py   (from code/calc/variants; standard library only; a few seconds)
Rows, plans and sums are read from the tables of _glaze_menu.py, _glaze_menu_join.py, _menu_engine_program.py and _menu_engine_sums.json, and the steps of one run of the steering from glaze_menu_plateau.py. Layouts follow sections 5 and 6 of proofs/glaze-menu.md and section 3 of specs/glaze-lasting-levers.md.
Controls: two fixed layouts and the counts of queries under the caps of Theorem U return, twice the slots would pass 4,096 attempts, and the bound on the moment of a loop fails at too small a chance to stop.
"""
import ast
import json
import os
import re
from math import ceil, exp, log, log1p, log2

from glaze_menu_plateau import cost, run

HERE = os.path.dirname(os.path.abspath(__file__))
text = lambda name: open(os.path.join(HERE, name)).read()
up = lambda a, b: -(-a // b)
bad = []


def check(ok, line):
    print(("ok   " if ok else "FAIL ") + line)
    if not ok:
        bad.append(line)


def literal(name, key):
    for node in ast.parse(text(name)).body:
        if isinstance(node, ast.Assign) and getattr(node.targets[0], "id", None) == key:
            return ast.literal_eval(node.value)


PLANS, COMBS = literal("_menu_engine_program.py", "PLANS"), literal("_menu_engine_program.py", "COMBS")
VALUES = {int(n): sum(k >= 0 for k in v["count"]) for n, v in json.loads(text("_menu_engine_sums.json")).items()}
# row: signers, comb (60 names the new table of 64 points), chain, block
ROWS = {int(x[0]): (int(x[1]), int(x[2]), int(x[3]), int(x[4])) for x in re.findall(r"Menu\((4[0-4]\d), F\d\d, 17, 25, (\d+), \d+, \d+, \d+, \d+, \d+, \d+, (\d+), \d+, \d+, (\d+), (\d+),", text("_glaze_menu.py"))}
ROWS.update({no: (size, c[6], c[9], c[10]) for no, _, size, _, c, _ in literal("_glaze_menu_join.py", "LISTED")})
MENUS = {k: list(range(a, a + 9)) for k, a in zip("ABCDE", (401, 411, 421, 431, 441))}
MENUS.update(F=[451, 452, 453, 454, 455, 456, 457], G=[461, 462, 453, 454, 455, 456, 457], H=list(range(471, 478)), K=list(range(481, 488)), L=[463, 462, 453, 454, 455, 456, 457])
HOSTS = {461: (18, 3.45), 462: (14, 2.35), 463: (18, 3.36), 471: (18, 3.52), 472: (14, 2.29)}  # leaves and M, Table U2 of proofs/glaze-menu.md
steering = lambda no: (14, 10) if no < 450 else (24, 16) if no == 463 else (20, 12) if no > 480 else (22, 14)  # log2 of offsets, moves
SHAPES = {14: (32, 0), 20: (32, 64), 22: (64, 128), 24: (128, 256)}  # centrings and vectors, by the offsets
rule = lambda no, share, price: 2 ** cost(run(*((8, 60) if 441 <= no <= 449 or no > 480 else (6, 49)), *SHAPES[steering(no)[0]], steering(no)[1], share), price)  # steps or gates of one run
T, N, M, CAP = 17, 25, 9, 65536


def crossed(n, comb, tree):
    """Masks and pairs of a coin on the line or the tree, with crosses, and the bits of the index."""
    bits, low, half = 7 if comb == 128 else 6, 2 if comb == 60 else 3, up(n, 2)
    join = (half - 1).bit_length() + 1 if tree else half
    chain = sum((i >> (r - 1) & 1) if tree else i == r for r in range(2, max(join, 3) + 1) for size in (half, n - half) for i in range(1, size)) + 1
    masks = chain + (low == 3) + 1 + 4 * (bits - low - 3) + 2 ** low - 1
    return masks, (half // 2 + (n - half) // 2 if tree else 2) + (comb == 60), bits


def samples(no, program, blocks, groups):
    """Samples of a session, and the slots of one coin."""
    _, comb, n, k = ROWS[no]
    c = blocks * k
    if program in ("line", "tree"):
        masks, pairs, bits = crossed(n, comb, program == "tree")
        each, places = n + bits + masks + 1, (1 if comb == 60 else 2) * c + up(pairs * c, 2)
        return max(4 * up(places, 256), up((c + 5 * groups) * each + 4 * blocks, 256)), each
    inverse, wires, factors, _, _, _ = PLANS[program]
    bits, first, second, more = COMBS[128 if comb == 128 else 64]
    a, b = 1 + inverse + len(wires) + len(factors), bits + first + second + len(more)
    each = n + a + b + 1
    return max(max(a, b) * up(2 * c, 256), up(c * each + 4 * blocks + 5 * groups * (each + 1), 256)), each


programs = lambda no: ["line", "tree"] + [x for x, v in PLANS.items() if VALUES[ROWS[no][2]] <= v[5]]


def most(no, program, cap=CAP):
    blocks = 0
    while 256 * samples(no, program, blocks + 1, 1)[0] <= cap:
        blocks += 1
    return blocks * ROWS[no][3]


print("1. menu | rows, programs | fewest slots of a coin | most attempts in a session of 65,536 slots, row, program")
check(len(ROWS) == 69 and crossed(13, 128, True)[0] == 24 and samples(451, "4c", 10, 2)[0] == 20, "controls: 69 rows; 24 masks at a chain of 13 with the tree and 128 points; 20 samples for ten blocks and two groups on row 451 and plan 4c")
top = 0
for name, rows in MENUS.items():
    pairs = [(no, p) for no in rows for p in programs(no)]
    c, no, p = max((most(no, p), no, p) for no, p in pairs)
    least, top = min(samples(no, p, 1, 1)[1] for no, p in pairs), max(top, c)
    check(c < 4096 and least >= 17, "%s | %d, %d | %d | %d, %d, %s" % (name, len(rows), len(pairs), least, c, no, p))
check(max(most(no, p, 2 * CAP) for no in ROWS for p in programs(no)) >= 4096, "control: 131,072 slots would hold 4,096 attempts or more")
check(top * 2 ** 32 < 2 ** 44, "2^32 starts hold at most 2^%.2f attempts of a party" % (32 + log2(top)))

print("2. terms that name no problem and no hash call, at 2^32 starts of each party | log2: runs under one key; sessions; digits; long tags; ties; attempts; key generation; all")
P, QQ = 16476570255361, 2 ** 132 - 10239
tie = 4 / QQ + 2 / P ** 3 + 2 ** -132.2 + 24 * exp(-98)
for fmt, r in (("one name", 1), ("2^16 names", 2 ** 16)):
    for ups in (1, 2 ** 10):
        runs = M * (2 ** 32 + 2 ** 10)
        eta = exp(runs * 2 ** -75.78 + ups * 2 ** -12.9 + ups * 2 ** -82 + runs * 2 ** -78 + 0.005)
        parts = [eta * runs * (2 ** -128.4 + 2 ** -199 + 2 ** -249), 1.007 * ups * M * (T - 1) * 2 ** -100, ups * M * 2 ** -104, ups * M * 2 ** -130.7 + 1.007 * ups * (M * tie + 3 * exp(-98) + M * N * 2 ** -158), eta * 2 ** -90.0]
        starts = 2 ** 20
        once = N * (N - 1) * starts * 2 ** -174 + N ** 3 * starts ** 2 * 2 ** -256 + N * 2 ** -250 + (r * runs) ** 2 * 2 ** -256 + r * 2 ** -160
        total = r * sum(parts) + once
        check(r * runs < 2 ** 64 and total < r * 2 ** (-89 if ups == 1 else -82) and parts[0] < 2 ** -92.9 and parts[3] < ups * 2 ** -125, "%s, %d set-ups | %.1f; %s; %.1f; %.1f" % (fmt, ups, log2(runs), "; ".join("%.1f" % log2(r * x) for x in parts), log2(once), log2(total)))

print("3. pick loops at 2^44 attempts of each party | leaves, moves | log2: least chance of a round; mean rounds of an attempt; budget; calls; steps at a share of 0.208; steps if all points are admissible | plateau at 2^18 gates a call; with the steps at that share, at 2^12 gates a product and 72 another step | the same under the caps of Theorem U")
RHO, S0, Y = 0.9997, 2.0 ** -37, 154
u = S0 / 5
g = lambda s, u: s * (1 + u) / (1 - (1 - s) * (1 + u))
check((1 - 1 / 8380417) ** 2048 * (1 - 2 ** -108) > RHO and 1.25 / RHO / (log1p(u) / u) < 1.26 and Y / log1p(u) < 2 ** 47 and Y / log(2) > 222, "constants: 0.9997, 1.26, 2^47 and 2^-222")
check(all(g(s, v) - 1 <= 1.25 * v / s * (1 + 1e-9) for v in (1e-3, 1e-5) for s in (5 * v, 7 * v, 50 * v, 0.5, 1.0)) and g(2e-3, 1e-3) - 1 > 1.25e-3 / 2e-3, "the moment of a loop lies under 1 + 1.25 u / s from s = 5 u on; control: not at s = 2 u")
worst, before = [0, 0], {}
for name, rows in MENUS.items():
    each = lambda no: HOSTS.get(no, (1, 1))[0] * 2 ** steering(no)[1]
    weigh = lambda x: M * 2 ** 44 * max(x(no) / (ROWS[no][0] - T + 1) for no in rows)
    floor = min(RHO * 2.0 ** -(steering(no)[1] + (19 if no in HOSTS else 8)) / (HOSTS.get(no, (1, 1))[1] * (1 + 2 ** -40)) for no in rows)
    budget = 1.26 * weigh(each) + 2 ** 47
    rounds, wide = budget + weigh(lambda no: 1), max(map(each, rows))
    work, most, gates = (max(HOSTS.get(no, (1, 1))[0] * rule(no, *x) for no in rows) for x in ((0.208, (1, 1)), (1, (1, 1)), (0.208, (4096, 72))))
    old = weigh(lambda no: 2 ** ((26 if no in HOSTS else 13) + steering(no)[1]))
    calls, steps = log2(2 * rounds * wide), log2(rounds * work)
    worst, before[name] = [max(worst[0], calls), max(worst[1], log2(rounds * most))], log2(2 * old * wide)
    check(floor >= S0, "%s | %d, %d | %.2f; %.2f; %.2f; %.2f; %.2f; %.2f | %.1f; %.1f | %.1f; %.1f" % (name, HOSTS.get(rows[0], (1, 1))[0], steering(rows[0])[1], log2(floor), log2(wide / RHO), log2(budget), calls, steps, log2(rounds * most),
          *(log2(n * (2 * wide * 2 ** 18 + x)) - 203.8 for n in (rounds, old) for x in (0, gates))))
check(worst[0] < 89 and worst[1] < 104 and exp(1.36) < 3.9 and RHO * 2.0 ** -35 / 3.9 / (1 + 2 ** -13) >= S0, "at most 2^%.2f calls and, at any share, 2^%.2f steps; the least chance holds at 16 moves up to ln M = 1.36" % tuple(worst))
check(all(0 <= y - before[x] < 0.1 for x, y in (("F", 89.2), ("G", 106.4), ("K", 85.2), ("L", 110.4))), "control: the caps of Theorem U give the queries that glaze_menu_join.py prints on rows 451, 461, 481 and 463")
big = 1.26 * 28 * 2 ** 16 * 2 ** 72 + 2 ** 47
check(2 ** -222 + big * 2 ** -499 < 2 ** -221, "with the tries on a grid the budget costs under 2^-221, up to 2^72 attempts, 28 leaves and 16 moves")
for label, runs in (("2^64 runs", 2.0 ** 64), ("2^32 starts of each party", M * (2 ** 32 + 2 ** 10))):
    print("     the test on digits at 2^49 gates for each run and corrupt prover, %s: plateau %.1f with no host, %.1f with one" % (label, log2(runs * 16) + 49 - 203.8, log2(runs * 30) + 49 - 203.8))

print("4. key generation | descriptions, starts of a place | log2: slots of ML-KEM-1024, room left of 58.6 bits; failed decapsulations; equal ciphertexts")
for lists, starts in ((1, 1), (2, 1), (32, 2 ** 10), (32, 2 ** 20)):
    ids, r1 = N * lists, lists * starts
    slots = ids * (N - 1) * r1
    check(log2(slots) < 58.6, "%d, %d | %.1f, %.1f; %.1f; %.1f" % (lists, starts, log2(slots), 58.6 - log2(slots), log2(slots) - 174, log2(ids * N * N * r1 * r1) - 256))
raise SystemExit(1 if bad else 0)
