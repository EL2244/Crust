"""Rows and costs of proofs/packed-responses.md.

Run: python3 packed_responses_costs.py              (about ten minutes)
     python3 packed_responses_costs.py --controls   lengthens every shift by a tenth; each check of section 1 must then fail
kB sent by the busiest party per signature, in the mean over turns. Setting A: only the T signers take part. Setting B: all N take part and any T approve.
Rounds count from the message on, and take it that spare commitments wait for the repeats of failed sessions, blocks and lists.
Levers: p packed response, g grid, j relisted, c centred row. With no p a response takes 20 bits.
It reads the certified tables of the ramp from rime_wider_tables_certify.out, and takes the caps K = 17 and 27 on sessions in two rounds from the corollary in section 2.
The hint rates of Moulin's Pick, from moulin_tables_constants.out, stand in for a first fit challenge.
"""
import json
import re
from math import lcm

import _packed
from _packed import *
from _ramp_rows import few_rounds
from _shared_lack import DITHER, add, cheater as extreme, honest as fair

STRETCH, TWO, MORE, failed = (1.1 if "--controls" in sys.argv else 1.0), (2.15, 2.25), (3.1, 3.2, 3.5, 4, 5), []
num = lambda x: "-" if x is None else f"{x:.0f}" if x >= 99.5 else f"{x:.1f}"
show = lambda pts, at: "; ".join(num(at_rounds(pts, r)) for r in at)
note = lambda pts, r: min((x for x in pts if x[0] <= r), key=lambda x: x[1], default=(0, 0, "none"))[2]
rr = lambda t, n, f: rest(t, t, n, f, [s for s in (2, 3) if s < n - t + 1])
ramp = lambda a, n, f: 1.01 * rest(a, a, n, f, range(1, n - f) if a == f + 1 else [s for s in (2, 3) if s < n - a + 1])
ROWS = json.loads((Path(__file__).absolute().parent / "_pingo_rows.json").read_text())
four_of_five = rime("_keycheck").energy(4, 5) / rime("_keycheck").denominator(4, 5)**2


TURNS, TABLE = rime("_rime_turns"), rime("_table")


def scale(x, name):
    """Rows with Rime's own test follow a printed row: a cover of rime-in-turns.md, or (suite, T, N) of Rime."""
    if name is None:
        return 1.0
    if isinstance(name, str):
        r, d = (TURNS.ROWS if x[5] == STOCK else TURNS.GAUSS_ROWS)[name], TURNS.shares(TURNS.FAMILIES[name])[1]
        return fitted(x[2], *x[4:7], r[2] / (64 * d * d * r[1]), r[1])
    r = TABLE.row(*name)
    return fitted(x[2], *x[4:7], log(r.M), r.V)


def check(name, found, printed, within):
    ok = all(abs(a / b - 1) <= within for a, b in zip(found, printed))
    print("ok  " if ok else "FAIL", name, [round(float(x), 2) for x in found], "printed", printed)
    failed.extend([] if ok else [name])


def printed_row(name, levers, **k):
    kind, t, N, a = name.split()[0], *map(int, name.split()[1:])
    b, _, _, first, second = ROWS[name]
    key, m = (GAUSS, ramp(a, N, t // 2)) if kind == "ramp" else (STOCK, {"planes": {5: 1.25, 7: 29 / 18}, "cover": {10: 0.570, 13: 0.665}}[kind][N])
    model, c = pad(a, N, m, key, first, second)
    rests, load = N * comb(N - 1, a - 1), {5: 2 / 3, 7: 3 / 5}[N] if kind == "planes" else a / t
    chosen = None if "c" in levers else (b, c, first, second, CELLS, ROUNDING)
    return pingo(t, t // 2, a, load, m, key, rests, levers, 210, 6 if kind == "planes" else None, min(1, b / model), chosen=chosen, most={5: 8, 7: 16, 9: 16}[t] if kind == "ramp" else {5: 16, 7: 16, 10: 32, 13: 64}[N], **k)


print("1. The model beside printed figures")
for name, x, two, at, three in (("ramp, 7 of 10", (7, 3, 7, 1, rr(7, 10, 3), HARD, 6.0, 840), few_rounds(7)[2], 3.2, few_rounds(7)[0]),
                                ("ramp, 9 of 13", (9, 4, 9, 1, rr(9, 13, 4), HARD, 5.625, 6435), few_rounds(9)[2], 3.2, few_rounds(9)[0]),
                                ("turns, Fano plane, stock", (5, 2, 3, .6, 29 / 18, STOCK, "stock", 84), 57, 3.3, 31.4), ("turns, Fano plane, Gaussian", (5, 2, 3, .6, 29 / 18, G5, "gauss", 84), 33, 3.3, 18.3)):
    s = STRETCH * scale(x, "Fano plane" if "Fano" in name else None)
    check(f"{name}: 2.15 rounds at 20 or 21 bits, {at} rounds at 23",
          (at_rounds(local(*x, "", stretch=s, response=3.2 if "ramp" in name else 3.36)[0], 2.15), at_rounds(local(*x, "", stretch=s, response=3.68)[1], at)), (two, three), 0.05)
check("turns, 4 of 5 on teams of two, stock: attempts", [min(exp(4 * x[0] * STRETCH) / x[1] for x in widths(4, four_of_five, STOCK, "stock", 20, False, ROUNDING))], [38.8], 0.04)
for name, five, three in (("ramp 5 7 3", 10.0, 23.8), ("ramp 7 10 4", 13.7, 38.6), ("ramp 9 13 7", 17.7, 49.6), ("planes 5 7 3", 13.7, 38.4), ("cover 7 10 7", 39.5, 132)):
    r = printed_row(name, "", stretch=STRETCH, response=3.68, calls=(1,))
    check(f"Pingo, {name}: five rounds, and 3.2", (at_rounds(r["lazy"], 5), at_rounds(r["all"], 3.2)), (five, three), 0.04)
rng, (p, c, K) = np.random.default_rng(1), (0.17, 0.93, 9)
total = 0
for _ in range(100000):   # relisting: one round for the list, one for each stage of bits, one for each call
    total += 1
    while True:
        good = rng.random(rng.binomial(K, p)) < c
        total += 1 + (good.argmax() + 1 if good.any() else len(good))
        if good.any():
            break
win, rounds, _ = calls_of(p / STRETCH, c, K, 1)
assert np.allclose(calls_of(p, c, K, 2), block(p, c, K, 0, 2)[:3])
check("a simulation of staged bits: rounds", [1 + (1 + rounds) / win], [round(int(total) / 1e5, 3)], 0.005)
if STRETCH > 1:
    print(len(failed), "of 11 checks fail")
    sys.exit(len(failed) != 11)

print("\n2. Constants")
eta, var = (1 + 2 * sum(exp(-2 * pi**2 * SMOOTH**2 * k * k) for k in (1, 2)))**1280 - 1, 2560 * exp(-4 * pi**2 * SMOOTH**2) * (1 + 1e-6)
eta = 2560 * exp(-2 * pi**2 * SMOOTH**2) * (1 + 1e-6)
print(f"the class at sigma/p1 = {SMOOTH}: ratio within 2^{log2(eta):.2f}, mean square 2^{log2(var):.2f}, cost at the order 2^14 2^{log2(0.51 * 2**28 / (2**14 - 1) * var):.2f} a nonce, or 2^{log2(0.51 * 2**28 / (2**14 - 1) * var / 0.06):.2f} on a grid that keeps 0.06; "
      f"at 1.2 it is 2^{log2(0.51 * 2**14 * 2560 * exp(-4 * pi**2 * 1.44)):.1f}")
print(f"under local tests, on one class the first part keeps {1280 * log2(SMOOTH * sqrt(2 * pi * exp(1))):.0f} bits")
print("at omega^2 = 0.01 the third bound on kappa raises B^2 by", ", ".join(f"{100 * (third_bound(l, r, .01) - 1):.2f}% at load {l}, rho {r}" for l, r in ((.06, .25), (.35, .7), (.42, .7), (.42, .6))))
print("   beside a centred row of weight 0.25 by", ", ".join(f"{100 * (third_bound(l, .7, .01, .25) - 1):.2f}% at load {l}" for l in (.44, .46, .49)),
      "; over the largest 2%, 0.2% and 0.05% of the values at load 0.46:", ", ".join(f"{100 * (third_bound(.46, .7, .01, .25, x) - 1):.2f}%" for x in (.02, .002, .0005)))
bare = lambda l, r: (lambda one, two: (one / r > (one + two) / 0.97).any(1).mean())(l * rng.gamma(5, 1 / 5, (20000, 128)), (1 - l) * rng.gamma(6, 1 / 6, (20000, 128)))
print("as a bare test beside the other two bounds, at omega^2 = 0.03, it fails", ", ".join(f"{100 * bare(l, r):.0f}% of the rests at load {l}, rho {r}" for l, r in ((.06, .25), (.35, .7), (.42, .7))))
stored = lambda name: (Path(__file__).absolute().parent / name).read_text()
for t, f, K in ((7, 3, 17), (9, 4, 27)):   # the pass rate and Xi* at the orders 181 and 256 are the certified ones
    rate, *xi = map(float, re.search(rf"^{t} of \d+, f = {f},.*? p ([\d.]+),.*?log2 Xi\* (-[\d.]+)/(-[\d.]+);", stored("rime_wider_tables_certify.out"), re.M | re.S).groups())
    four, two = ([2.0**(64 + x) * m / a for x, a in zip(xi, (181, 256))] for m in (4, 1.01 * K * rate**(t - f)))
    # the loss at an advantage of 2^-x is x / alpha + Lambda / (alpha ln 2), with alpha (1 - 1/256) in the first term in two rounds
    even = [int((y[1] - y[0]) / log(2) / (1 / 181 - 1 / 256) * cut) for y, cut in ((four, 1), (two, 255 / 256))]
    print(f"ramp in two rounds, {t} signers: {K * rate**(t - f):.1f} releases in a session of {K}; Lambda/alpha with four releases and in two rounds, and the rise in bits: "
          + "; ".join(f"{a:.3f}, {b:.3f}, {(b - a) / log(2):.2f} at the order {x}" for a, b, x in zip(four[::-1], two[::-1], (256, 181)))
          + f"; the order 181 loses less at each advantage above 2^-{even[0]} with four releases and 2^-{even[1]} in two rounds; "
          f"two listings: 2 p^h = {2 * rate**(t - f):.3f}, the flip {max(rate / (1 - rate), rate**(t - f) / (1 - 2 * rate**(t - f))):.2f}; three: {3 * rate**(t - f):.3f}")
print(f"the numbers of draws in Pingo: nine workers add {9 * 2.0**72 * (2**-82.5 + 2**-83):.4f} at 2^72 attempts; 2^13 draws at 0.06 all fail with 2^{2**13 * log2(0.94):.0f}; "
      f"2^19 trials at 2^-11 all fail with 2^{2**19 * log2(1 - 2**-11):.0f}; a centred row on a grid of 352 points: 2^{82 + 1280 * log2(24 / 352):.0f}")
C = rime("constants")
for name, t, N, x in [(k, 3, 3 + {2: 1, 6: 2}[TURNS.shares(TURNS.FAMILIES[k])[1]], TURNS.ROWS[k]) for k in ("four blocks", "Fano plane")] + [
        (f"{y[0]} teams", y[0], y[1], (y[4], y[5], y[7], y[8], y[9], abs(y[10]), y[11])) for y in TABLE.lines("STOCK_65") if y[0] == y[1] > 3 and y[4]]:
    one, two, late, tenth = (C.row(t, N, *x, C.mpf(s)) for s in ("1", "1.009", str(LATE), "1.1"))
    print(f"two listings on the printed stock row, {name}: M {float(one['M']):.3f}, Lambda {float(one['Lam']):.0f}, loss {float(one['Lam']) / 4096 / log(2):.2f} bit, or {2 * float(one['Lam']) / 4096 / log(2):.2f} when doubled; "
          f"twice Lambda with ln M raised by 0.9% {2 * float(two['Lam']):.0f}, by 1% {2 * float(late['Lam']):.0f}")
    need = log(2) / log(one["M"]) - 1   # the cap with one honest worker: 2 / M at most 1
    print(f"   the cap: 2 / M is {2 / float(one['M']):.3f}, or {2 / float(late['M']):.3f} with ln M raised by 1%"
          + f"; M = 2 takes {100 * need:.1f}%, and {100 * ((2 / float(one['M']))**t - 1):.0f}% more attempts; raised by a tenth 2 / M is {2 / float(tenth['M']):.3f} and twice Lambda {2 * float(tenth['Lam']):.0f}" * (need > 0))
    assert (need > 0) == (name in ("four blocks", "4 teams")) and (need <= 0 or (late["M"] < 2 <= tenth["M"] and tenth["ok"] and 2 * tenth["Lam"] / 4096 < 0.39))
# (table, row, workers, K, V, M) of all printed rows that turns takes, with f at most 4, and of the ramp, with the caps of two rounds
printed = [(kind, k, TURNS.FAMILIES[k][1] + 1, x[0], x[1], exp(x[2] / (64 * TURNS.shares(TURNS.FAMILIES[k])[1]**2 * x[1])))
           for kind, rows in (("covers, stock", TURNS.ROWS), ("covers, Gaussian", TURNS.GAUSS_ROWS)) for k, x in rows.items() if k in TURNS.FAMILIES]
for kind in ("STOCK_65", "MASKED_65", "ESTIMATES_65"):
    printed += [(kind, f"{x[0]} of {x[1]}", x[0], x[4] or x[12], x[5], exp(x[7] / (64 * lcm(*range(1, min(x[0], x[1] - x[0] + 1) + 1))**2 * x[5]))) for x in TABLE.lines(kind) if x[0] <= 5]
for kind in dict.fromkeys(x[0] for x in printed):
    print(f"printed rows in turns, {kind}: M is 2 or more at", ", ".join(x[1] for x in printed if x[0] == kind and x[5] >= 2) or "none",
          "| under 2 at", ", ".join(f"{x[1]} ({x[5]:.3f})" for x in printed if x[0] == kind and x[5] < 2))
printed += [("ramp", f"{t} signers", t, K, V, None) for t, K, V in ((7, 17, 66.5e6), (9, 27, 55.5e6), (13, 20, 41.6e6), (17, 50, 33.2e6), (17, 103, 34.5e6))]
ripple = lambda V, L: 2 * sum(exp(-2 * pi**2 * V * (16 * L / (Q - 1))**2 * j * j) for j in range(1, 6))
rate = lambda V, L: ((Q - 1) / Q / (1 + ripple(V, L)))**1536   # gamma_0 at the bound (1 + ripple) / d on the normaliser
costs = sorted((n * K * 2**(64 - 82.5) / rate(V, L), f"{kind} {k}", n * K, 16 * L, rate(V, L)) for kind, k, n, K, V, _ in printed for L in [next(x for x in GRIDS if rate(V, x) >= 0.06)])
print(f"classes on these rows and the ramp's at 2^64 sessions: n K reaches {max(x[2] for x in costs)}, and passes 432 on {sum(x[2] > 432 for x in costs)} rows; with no grid they add at most {max(x[2] for x in costs) * 2**(64 - 82.5):.4f}; "
      "on the coarsest grid that keeps 0.06, the largest:", "; ".join(f"{x[0]:.4f} at {x[1]}, n K {x[2]}, {x[3]} points, kept {x[4]:.3f}" for x in costs[:-4:-1]))
assert costs[-1][0] < 0.022
best = {}


def note_best(cell, rung, centred, name, two, more, proved):
    """The least kB over all forms, and over those that a theorem covers at this number of rounds."""
    for r, pts in [(r, two) for r in TWO] + [(r, more) for r in MORE]:
        for kind in (0, 1)[:1 + proved(r)]:
            mix = pts + two if two and r in MORE and (not kind or proved(TWO[0])) else pts   # schedules in two rounds may be mixed in
            v = at_rounds(mix, r) if mix else None
            if v and v < best.get((cell, rung, centred, kind, r), (1e9,))[0]:
                best[cell, rung, centred, kind, r] = v, name


print("\n3. Local tests: levers | kB at", TWO, "|", MORE, "with accept bits first | mixed with schedules in two rounds | the row at 3.2 rounds")
RAMP10, RAMP13 = (rr(7, 10, 3), HARD, 6.0, 840), (rr(9, 13, 4), HARD, 5.625, 6435)
# cell, rung, name, row, denominators, options, universe of the set seeds, and whether a theorem covers key and test (None: the row asks that all N approve)
LOCAL = (("B 3 of 5", 3, "turns, estimates", (5, 2, 3, .6, rest(3, 3, 5, 2, (1, 2)), KEPT, "gauss", 30), 30, {}, 5, True), ("B 3 of 5", 2, "turns, four blocks", (5, 2, 3, 2 / 3, 1.25, STOCK, "stock", 18), 2, {}, 5, True),
         ("B 3 of 5", 3, "five pieces, matched", (5, 2, 5, 1, 1 / 3, HARD, 6.625, 5), 2, {}, 5, False),
         ("A 5 of 7", 3, "turns, Fano plane", (5, 2, 3, .6, 29 / 18, G5, "gauss", 84), 6, {}, 7, True), ("A 5 of 7", 2, "turns, Fano plane", (5, 2, 3, .6, 29 / 18, STOCK, "stock", 84), 6, {}, 7, True),
         ("A 5 of 7", 3, "ramp, matched", (5, 2, 5, 1, rr(5, 7, 2), HARD, 6.625, 105), 6, {}, 5, False),
         ("A 7 of 10", 3, "ramp, certified table", (7, 3, 7, 1, *RAMP10), 6, dict(table=0.0414), 7, True), ("A 7 of 10", 3, "ramp, new table", (7, 3, 7, 1, *RAMP10), 6, {}, 7, False),
         ("A 7 of 10", 2, "turns, teams of two", (7, 3, 4, 1, four_of_five, STOCK, "stock", 20), 2, {}, 10, True), ("A 7 of 10", 2, "covering, matched", (7, 3, 7, 1, 0.570, STOCK, 6.0, 840), 6, {}, 7, False),
         ("A 9 of 13", 3, "ramp, certified table", (9, 4, 9, 1, *RAMP13), 30, dict(table=0.0415), 9, True), ("A 9 of 13", 3, "ramp, new table", (9, 4, 9, 1, *RAMP13), 30, {}, 9, False),
         ("A 9 of 13", 2, "covering, matched", (9, 4, 9, 1, 0.665, STOCK, 5.625, 6435), 30, {}, 9, False),
         ("B 5 of 7", 3, "three teams", (7, 2, 3, .5, 1, G5, "gauss", 3), 1, dict(teams=(2, 1)), 7, True), ("B 5 of 7", 2, "three teams", (7, 2, 3, .5, 1, STOCK, "stock", 3), 1, dict(teams=(2, 1)), 7, True),
         ("B 5 of 7", 3, "Fano plane", (7, 2, 3, 3 / 7, 29 / 18, G5, "gauss", 84), 6, {}, 7, True),
         ("B 7 of 10", 3, "four teams", (10, 3, 4, .5, 1, G5, "gauss", 4), 1, dict(teams=(2, 2)), 10, True), ("B 7 of 10", 2, "four teams", (10, 3, 4, .5, 1, STOCK, "stock", 4), 1, dict(teams=(2, 2)), 10, True),
         ("B 7 of 10", 3, "five pairs", (10, 3, 5, .5, .5, HARD, "own", 5), 2, {}, 10, False), ("B 7 of 10", 3, "ramp in turns, certified table", (10, 3, 7, .7, *RAMP10), 6, dict(table=0.0414, approve=0), 10, None),
         ("B 9 of 13", 3, "five teams", (13, 4, 5, .5, 1, G5, "gauss", 5), 1, dict(teams=(2, 3)), 13, True), ("B 9 of 13", 2, "five teams", (13, 4, 5, .5, 1, STOCK, "stock", 5), 1, dict(teams=(2, 3)), 13, True),
         ("B 9 of 13", 3, "six teams", (13, 4, 6, .5, .5, HARD, "own", 6), 2, dict(teams=(5, 1)), 13, False),
         ("B 9 of 13", 3, "ramp in turns, certified table", (13, 4, 9, 9 / 13, *RAMP13), 30, dict(table=0.0415, approve=0), 13, None))
suite = lambda x: "STOCK_65" if x[5] == STOCK else "MASKED_65"
PRINTED = {"turns, estimates": lambda x: ("ESTIMATES_65", 3, 5), "turns, four blocks": lambda x: "four blocks", "turns, Fano plane": lambda x: "Fano plane", "Fano plane": lambda x: "Fano plane",
           "turns, teams of two": lambda x: (suite(x), 4, 5), "three teams": lambda x: (suite(x), 3, 3), "four teams": lambda x: (suite(x), 4, 4), "five teams": lambda x: (suite(x), 5, 5)}
kept, worst, stream = {}, 0, 1280 * 2.7e-6   # MB for a vector modulo p1
hidden, grids, longest = {}, [], 0


def count_bits(kind, n, first, second, rounding, wide, p1):
    """Bits of a nonce given its image, and bits of its class. wide: the largest deviation that the search tries for a centred row."""
    spread = lambda total, less: log2(sqrt((total**2 / n - less) * 2 * pi * exp(1)))
    left = 1280 * spread(first, 0) + 1280 * spread(second, rounding) + 256 * spread(wide or second, rounding) - 1536 * log2(Q)
    hidden.setdefault(kind, []).append((left, 1280 * log2(p1)))


for cell, rung, name, x, d, options, M, proved in LOCAL:
    s, (f, n) = scale(x, PRINTED.get(name, lambda x: None)(x)), x[1:3]
    print(f"{cell}, rung {rung}, {name}; ln M times {s:.3f}")
    for levers in ("", "p", "pg", "pgj", "c", "cpgj"):
        two, more = kept[cell, rung, name, levers] = local(*x, levers, d, stretch=s, **options)
        print(f"   {levers or 'none'} | {show(two, TWO)} | {show(more, MORE)}" + f" | with two rounds mixed in, at 3.2: {num(at_rounds(two + more, 3.2))}, received {received(two + more, 3.2):.1f}" + f" | {note(more, 3.2)}" * (levers in ("pgj", "cpgj")), flush=True)
        for y in [y for pts, r in ((two, 2.15), (more, 3.2), (more, 5)) for y in mixed(pts, r)[:2]] * ("p" in levers):
            first, second, p1 = map(int, re.search(r"widths (\d+); (\d+),.* p1 (\d+)", y[2]).groups())
            count_bits("local tests" + ", centred" * ("c" in levers), n, first, second, ROUNDING * ("g" not in levers), 50000 * ("c" in levers), p1)
            if "g" in levers:
                L = int(re.search(r"on (\d+) points", y[2])[1]) // 16
                finer = next(x for x in GRIDS if x >= L and keep(second / sqrt(n), x) >= 0.5)
                grids.append((1 / y[4]["kept"], 1 / keep(second / sqrt(n), finer), log2(16 * finer) / log2(16 * L) - 1))
        if "g" in levers:
            used = [y[4] for pts, r in ((two, 2.15), (more, 3.2), (more, 5)) for y in mixed(pts, r)[:2]]
            if proved and "c" not in levers:   # the schedules behind each printed number of rounds
                every = [y[4] for pts, at in ((two, TWO), (more, MORE), (two + more, MORE)) for r in at if any(z[0] <= r for z in pts) for y in mixed(pts, r)[:2]]
                worst = max(worst, *(n * y["K"] * 2**(64 - 82.5) / y["kept"] for y in every))
                longest = max(longest, *(n * y["K"] for y in every))
            if proved is not None:
                note_best(cell, rung, "c" in levers, name, two, more, lambda r: proved and "c" not in levers and not (name == "turns, estimates" and r in TWO))
        if levers in ("pgj", "cpgj"):
            y, a = mixed(two, 2.15)[0], (comb(M - 1, f), (n - 1) * comb(M - 2, f) + comb(M - 1, f))
            print(f"      received {received(two, 2.15):.1f}; {received(more, 3.2):.1f}; {received(more, 5):.1f} | senders of points {'; '.join(str(z['senders']) for z in used[::2])} | K {'; '.join(str(z['K']) for z in used[::2])} | "
                  f"MB of streams: a draw {a[0] * stream:.2f}, draws {1 / y[4]['kept']:.1f}, points {a[1] * stream:.2f}, a worker's signature in two rounds {y[0] / 2 * y[4]['K'] * (a[0] / y[4]['kept'] + y[4]['own'] * a[1]) * stream:.0f}")
print(f"the classes on grids add at most {worst:.3f} to Lambda_s on the covered rows, at the K that they use, where n K reaches {longest}")
print("on the schedules at 2.15, 3.2 and 5 rounds a nonce on a grid takes %.1f to %.1f draws; on the coarsest grid that keeps half of them it takes %.1f to %.1f, at up to %.1f%% more bytes for a commitment"
      % (min(x[0] for x in grids), max(x[0] for x in grids), min(x[1] for x in grids), max(x[1] for x in grids), 100 * max(x[2] for x in grids)))
b_of = lambda p, slope: -slope + sqrt(slope * slope - 2 * log(p))
for cell, slope in (("A 7 of 10", 6.0), ("A 9 of 13", 5.625)):
    print(f"{cell}, ramp, new table: B at 2.15; 3.2; 5 rounds", " | ".join(lv + " " + "; ".join(f"{b_of(mixed(pts, r)[0][4]['own'], slope):.4f}" for pts, r in zip(kept[cell, 3, "ramp, new table", lv][:2] + kept[cell, 3, "ramp, new table", lv][1:], (2.15, 3.2, 5))) for lv in ("pgj", "cpgj")))
for k, load in ((("A 7 of 10", 3, "ramp, certified table"), 1), (("A 5 of 7", 2, "turns, Fano plane"), .6)):
    a, b, share = mixed(kept[(*k, "pgj")][1], 3.2)
    spare, gain = (a[4]["K"] + share * (b[4]["K"] - a[4]["K"])) * a[4]["cells"], (at_rounds(kept[(*k, "pg")][1], 3.2) - at_rounds(kept[(*k, "pgj")][1], 3.2)) / load
    print(f"the spare block of second listings, {k[0]}, {k[2]}: {spare:.0f} kB once for a worker, against {gain:.1f} kB saved per signature at 3.2 rounds")
print("the toy's row at 3.5 rounds: accept bits first", num(at_rounds(kept["A 5 of 7", 2, "turns, Fano plane", "pg"][1], 3.5)), "second listings", num(at_rounds(kept["A 5 of 7", 2, "turns, Fano plane", "pgj"][1], 3.5)))

print("\n4. Pingo: levers | widths, cells, B, level, chain, 2^72 (Z - 1), format, attempts, kB of a response | kB at", MORE, "| lazy blocks at 4.5; 5; 6; 8")


lifts = {"p": [], "cp": []}


def row(cell, rung, name, active, make):
    print(f"{cell}, rung {rung}, {name}")
    for levers in ("", "p", "c", "cp"):
        r = make(levers)
        assert r["z"] + 13 * 2.0**72 * CUT <= 0.28
        print(f"   {levers or 'none'} | {r['first']:.0f}; {r['second']:.0f}, {r['cells']:.2f}, {r['b']:.4f}, {r['top']:.2f}, {r['n']}, {r['z']:.3f}, {r['c']:.3f}, {exp(r['top']) / -expm1(-WINDOW) / r['c']:.2f}, "
              f"{r['response']:.2f} | {show(r['all'], MORE)} | {show(r['lazy'], (4.5, 5, 6, 8))}", flush=True)
        if "p" in levers:
            p1, p2 = r["moduli"]
            lifts[levers].append(r["lift"])
            count_bits("Pingo" + ", centred" * ("c" in levers), active, r["first"], r["second"], ROUNDING * (1 if r["cells"] > 1.8 else 4), 60000 * ("c" in levers), p1)
            print(f"      received {received(r['all'], 3.2):.1f}; {received(r['all'], 5):.1f} | p1 {p1}, p2 {p2}, high {0.16 * log2(p2) * PACK:.2f}, points {0.16 * log2(p1) * PACK:.2f} over k, class {1280 * log2(p1):.0f} bits")
            note_best(cell, rung, "c" in levers, "Pingo, " + name, None, r["all"], lambda r: cell[0] == "A" or r >= 5)   # helpers in three rounds are a sketch


for name in ("ramp 5 5 3", "planes 5 5 3", "ramp 5 7 3", "planes 5 7 3", "ramp 7 10 4", "ramp 7 10 7", "cover 7 10 7", "ramp 9 13 7", "ramp 9 13 9", "cover 9 13 9"):
    t, N, a = map(int, name.split()[1:])
    row("B 3 of 5" if N == 5 else f"A {t} of {N}", 3 if "ramp" in name else 2, name, a, lambda lv: printed_row(name, lv))
for N, f, n, key in ((7, 2, 3, GAUSS), (7, 2, 3, STOCK), (10, 3, 5, GAUSS), (10, 3, 4, STOCK), (13, 4, 6, GAUSS), (13, 4, 5, STOCK)):
    m = 1.01 / (n - f) if key == GAUSS else 1
    row(f"B {2 * f + 1} of {N}", 3 if key == GAUSS else 2, f"{n} teams, all check", n, lambda lv: pingo(N, f, n, .5, m, key, n, lv, 2, 2, most=16 if key == GAUSS or f == 2 else 32))
    r = pingo(2 * f + 1, f, n, .5, m, key, n, "p", 2, 2, checks=(2 * f + 1) / N, most=16 if key == GAUSS or f == 2 else 32)
    print(f"   2f + 1 check in turns, p | {show(r['all'], MORE)}")
print("over these rows the third bound raises B^2 by at most %.2f%%, and by %.2f%% beside a centred row" % tuple(100 * (max(lifts[x]) - 1) for x in ("p", "cp")))
print("bits of a nonce given its image (an upper bound on centred rows, and in Pingo, where the latent takes some); bits of its class:",
      "; ".join(f"{k} {min(x[0] for x in v):,.0f} to {max(x[0] for x in v):,.0f}; {min(x[1] for x in v):,.0f} to {max(x[1] for x in v):,.0f}" for k, v in hidden.items()))
assert all(x[0] < x[1] for v in hidden.values() for x in v)

print("\n   set-up: N, f | seeds that a party holds, for all sets of f among N; among 2f + 1 | kB that a party sends in the engine's set-up, beside pair keys")
for N, f in ((5, 2), (7, 2), (10, 3), (13, 4)):
    print(f"   {N}, {f} | {comb(N - 1, f)}; {comb(2 * f, f)} | {(comb(N, f) * (N - f - 2) * 32 / N + 64 + 32 * (N - 1)) / 1e3:.1f}")
print("\n5. The least kB of these forms: cell, rung | plain | centred, at", TWO + MORE)
for cell in ("B 3 of 5", "A 5 of 7", "A 7 of 10", "A 9 of 13", "B 5 of 7", "B 7 of 10", "B 9 of 13"):
    for rung in (2, 3):
        for kind in (1, 0):
            print(f"{cell}, {rung}, {('all forms', 'covered')[kind]} | " + " | ".join("; ".join(num(best.get((cell, rung, c, kind, r), (None,))[0]) for r in TWO + MORE) for c in (False, True)))
            print("      " + " | ".join("; ".join(best.get((cell, rung, c, kind, r), (0, "-"))[1] for r in (2.15, 3.2, 5)) for c in (False, True)))

print("\n6. Levers that give little")
x = (5, 2, 3, .6, 29 / 18, STOCK, "stock", 84)
s = scale(x, "Fano plane")
base = local(*x, "pg", 6, stretch=s)[1]
short = local(*x, "pg", 6, stretch=s * sqrt(48 / 49))[1]
print(f"a fixed coefficient, Fano plane on stock pieces, if the pick by hints stayed: {show(short, (3.2, 5))} against {show(base, (3.2, 5))}, or {100 * (1 - at_rounds(short, 3.2) / at_rounds(base, 3.2)):.1f}% less at 3.2 rounds")
fit = {int(a.replace(",", "")): float(b) for a, b in re.findall(r"([\d,]+): (0\.\d+)", stored("moulin_tables_constants.out").split("\n8. ")[1].split("\n")[1])}   # Moulin's Pick stands for the first fit challenge
hints, _packed.HINTS = _packed.HINTS, lambda s: float(np.interp(s, list(fit), list(fit.values()), right=0)) + _packed._fit.MARGIN
widths.cache_clear()
print(f"   with the first fit challenge in place of that pick: {show(local(*x, 'pg', 6, stretch=s * sqrt(48 / 49))[1], (3.2, 5))}")
_packed.HINTS = hints
widths.cache_clear()
print(f"cells of nine bits in place of a grid, the same row: {show(local(*x, 'p9', 6, stretch=s)[1], (3.2, 5))}")
span, _packed.SPAN, wrapped = _packed.SPAN, 830000, []
for cell, rung, name, y, d, options, _, _ in LOCAL:
    if name in ("ramp, certified table", "turns, Fano plane", "four teams"):
        two, more = local(*y, "pgj", d, stretch=scale(y, PRINTED.get(name, lambda x: None)(y)), **options)
        wrapped += [int(re.search(r"widths (\d+);", z[2])[1]) for z in mixed(two, 2.15)[:2]]
        print(f"p1 p2 from 830,000, {cell}, rung {rung}, {name}: {show(two, (2.15,))}; {show(more, (3.2, 5))}; saved in two rounds {100 * (1 - at_rounds(two, 2.15) / at_rounds(kept[cell, rung, name, 'pgj'][0], 2.15)):.1f}%")
_packed.SPAN = span
print("   places that may have wrapped, in the mean, at the least and the largest width of these rows in two rounds:", "; ".join(f"{2560 * ndtr((524092 - 830000) / w):.0f} at the width {w}" for w in (min(wrapped), max(wrapped))))
print("Pingo with two listings, over 2^72 attempts at the level of the row, beside f cheaters: the mass by which two chances pass 1 if the cheaters' totals are equal"
      " | the lack at large totals on one listing, and on the better of two independent totals, where the theorem allows 0.28")
for name in ("ramp 7 10 7", "ramp 9 13 9", "cover 7 10 7", "cover 9 13 9"):
    r, f = printed_row(name, "p"), int(name.split()[1]) // 2
    total = others = (0, np.ones(1))
    for _ in range(f):
        total = add(total, extreme(r["b"], margin(r["b"]), 1))
    for _ in range(f + 1):
        others = add(others, fair(r["b"], DITHER))
    above = np.cumsum(total[1][::-1])[::-1]
    better = total[0], -np.diff(2 * above - above**2, append=0)
    one, two = (2.0**72 * high(add(y, others), r["top"]) for y in (total, better))
    print(f"   {name}: 2^{72 + log2(high(total, r['top'] - log(2))):.1f} | {one:.3f}, {two:.3f}")
    assert one <= r["z"] and one < two <= 2 * one * (1 + 1e-9)
sys.exit(bool(failed))
