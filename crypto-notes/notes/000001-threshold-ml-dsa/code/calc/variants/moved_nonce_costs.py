"""Prices of a refused nonce that moves, on the models of Frazil and of its rivals.

Run:  python3 moved_nonce_costs.py              (about three minutes)
      python3 moved_nonce_costs.py --controls   lets a moved nonce cost nothing; the check on the pool must then fail

An entry gives kB sent by the busiest party / kB received, for a later signature, at a mean number of rounds after the message.
A double kit has two half kits, two numbers, two blinds and three seeds, and, except in two rounds, a body has 8 bytes and one element more (40 to 41 bytes). A cap of 0 is the parent.
The design admits K <= 3 and kinds of kit by stage. Other lines are for comparison.
"""
import contextlib
import io
import sys
from functools import lru_cache
from math import comb, exp, floor, sqrt
from pathlib import Path

import numpy as np

HERE, WRONG, bad = Path(__file__).resolve().parent, "--controls" in sys.argv, []
sys.argv = sys.argv[:1]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark, change=lambda s: s):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(change((HERE / name).read_text().split(mark)[0]), space)
    return space


LV = part("frazil_levers_costs.py", "\nCELLS = (")
B0, CO = LV["B0"], LV["B0"]["CO"]
KIT, EP, PARTS, primes, pick = (B0[x] for x in ("KIT", "EP", "PARTS", "primes", "pick"))
checked = lru_cache(None)(B0["ring_check"])
ring = lambda M, f, slots, rows, n, products: checked(M, f, slots, float("%.2g" % rows), n, float("%.2g" % products))


def pairs(row):
    """Admitted pairs (rho_R, rho_M, mix) on this row: mix says that plain and double kits may meet one stage."""
    step = row["k"] * CO.Q / 2 ** (row["n"] - 1)
    B, L = 3140 / (sqrt(12 * row["v"]) * step), 2 ** row["n"] / (2 * row["v"] * step)
    top, lam = row["level"] * B, L / row["G"]
    y = exp(-(floor((2 * top - 2.0 ** -14) / lam) - 1) * lam)
    out = [(r, min((1 - r) / y, 1 - r * y), 0) for r in (1 / (1 + y), 0.8, 0.86, 0.92) if r >= 1 / (1 + y)]
    m = min(exp(top) - 1, 1 / (1 + y))
    return out + [(1 - m * y, m, 1)] + [(r, (1 - r) / y, 1) for r in (0.8, 0.86, 0.92) if r > 1 - m * y], y


def step(W, s, p, a):
    """A step of W positions whose last s (a real number) take plain kits: tested double and plain positions, the chance that none passes, double positions."""
    plain = [min(1, max(0, s - (W - 1 - i))) for i in range(W)]
    tD = tP = 0
    alive = 1
    for x in plain:
        tD, tP, alive = tD + alive * (1 - x), tP + alive * x, alive * (1 - x * p - (1 - x) * a)
    return tD, tP, alive, W - sum(plain)


@lru_cache(None)
def plans(p, rR, rM, mix, cap):
    """For each width and share of plain kits that the pool can feed: steps, fresh nonces, tests, double and plain positions of a step, the mean stage."""
    a, b, out = rR * p, rM * p, []
    for W in range(1, 8):
        def at(s):
            tD, tP, fail, dbl = step(W, s, p, a)
            n = 1 / (1 - fail)
            fresh = n * (tD * (1 - b) + tP)
            return n, fresh, n * (tD + tP), dbl, W - dbl, n * tD - fresh * sum(b ** k for k in range(cap))
        if cap == 0:
            out.append((W, W) + at(W)[:5])
            continue
        lo, hi = 0, W
        for _ in range(40):      # the least share of plain kits at which the stages under the cap feed all double kits
            lo, hi = (lo, (lo + hi) / 2) if at((lo + hi) / 2)[5] <= 0 else ((lo + hi) / 2, hi)
        for s in [hi] + ([x for x in range(1, W) if x > hi] if mix else []):
            out.append((W, s) + at(s)[:5])
    return out


def rows(M, f, T, slots, two, on="", caps=(0,), hope=0, only=None, size=36):
    show, keys, out, lanes, wide8 = 1 / slots if slots > 1 else (2 * f + 1) / M, comb(M - 1, f), [], T - f, M + slots > 32
    size, E, PR = slots * round(size / slots), 32 if wide8 else 33, primes(comb(M, f))
    t16, t32, tk = (0.73e-9, 1.75e-9, 7e-9) if wide8 else (0.38e-9, 1.04e-9, 7e-9)
    t16 = t16 if M > 3 * f else t32
    for row in B0["TWO"] if two else B0["THREE"]:
        if row["row"] == "2s" and comb(M, f) >= 2 ** 15:
            continue
        n, G = row["n"], row["G"]
        bits, (kg, kl, kp), wires = sum(LV["nonce"](row, on, M, f, M * show)), KIT[G], LV["squares"](row, on, M, f, M * show) + 2816
        kit, products = kg + kl + 22, 1280 * 65 + 1536 * 84
        big = sum(c * sum(n - a - i > 16 for i in list(range(m)) + [0]) for a, (c, m) in enumerate(PARTS))
        work = (bits + 1280 * 74 + 1536 * 63 + 256 * n) * keys / CO.AES + keys * (big * t32 + (1280 * 5 + 1536 * 6 - big) * t16 + 3072e-9) + 2816 * 16e-6
        for T1 in range(f + 1, min(M, f + 6) + 1):
            for T2 in sorted({f + 1, f + 2, (3 * f + 3) // 2, 2 * f + 1, (M + 2 * f + 1) // 2, M}):
                for r in (11, 12, 13):
                    base_profile = (row["row"], row.get("p"), T1, T2, r)
                    if T2 > M or (only and base_profile not in only):
                        continue
                    _, p, fit = LV["chances"](row, M, f, T1, T2, r, two, on)[:3]
                    if fit < 0.8:
                        continue
                    ybytes, point, lists = 1280 if "Y" in on else 3680, 3680 / lanes, 1 / fit
                    for cap in caps:
                        for rR, rM, mix in pairs(row)[0] if cap else ((1, 0, 0),):
                            for W, s, steps, a, tests, dbl, pl in plans(round(p, 5), rR, rM, mix, cap):
                                steps, a, tests = steps / fit, a / fit, tests / fit
                                moves, share = tests - a, dbl / W
                                a = a * (not (WRONG and cap))
                                for ahead in (0, 1) if not two else (1,):
                                    for index in (0, 1) if "I" in on and not two else (0,):
                                        bodies = W * steps
                                        if two:      # hope 0: tables, labels and rows twice; 1: one number, rows twice; 2: a double kit costs no more than a plain one
                                            dt = (moves / (rM * round(p, 5)) if cap else 0) * (hope < 2)      # tests on double kits: plain kits sit last and are tested less often
                                            halves, rounds = tests + dt, lists + steps
                                            online = lists * (64 + T * E) + bodies * ((1 + share * (hope == 0)) * len(PR) * (33 * (f + 1) + 1) + point)
                                            first, last, bundle = sum(x - 1 for x in PR) * 33, (row["p"] - G) * 33, (M - 1) * 32
                                            more = (f + 1) * (tests * (first + last + 2 * bundle + 784) + dt * ((hope == 0) * first + last + bundle)) + halves * (2 * f + 1) * G * (f + 1) * E
                                            early = halves * keys * (385 * 10e-9 + 235 * (f + 1) * 1e-9 + 2 * (f + 1) * tk + 128 * 98 / CO.AES) + lists * keys * 3 * T * tk
                                        else:
                                            kits, rounds = bodies + ahead * W * lists, (1 + ahead + index) * lists + (2 - ahead) * steps
                                            halves = kits * (1 + share)
                                            online = lists * (64 + T * E) + 7 * halves + steps * (f + 1) * EP + bodies * (T * E + 8 * index + (8 + E) * share) + (lists if index else bodies) * point
                                            more, early = 0, keys * tk * (bodies * ((2 + share) * T + (1 + share) * (f + 1)) + lists * 3 * T + steps * (f + 1))
                                        per = halves / max(a, 1e-9) if a else halves
                                        one = ring(M, f, slots, size * (products + per * kp), 22, size * (wires + per * 40))
                                        cn, ck = ring(M, f, slots, size * products, n + ("H" in on), size * wires), ring(M, f, slots, 256 * kp, 22, 256 * 40)
                                        apart = {x: cn[x] + ck[x] * per * size / 256 for x in cn}
                                        fx = one if two or one["sent"] < apart["sent"] else apart
                                        base = a * bits * show * (1.01 if slots > 1 else 1) / 8 + halves * kit * show / 8 + a / size * (fx["sent"] + two * EP * (M - 1))
                                        move = a * (ybytes * T1 + 192 * r * T2) + more
                                        told = moves * E + 9 * lists * moves / tests * 2 * 52 * (1 - T / M)      # move keys, and entries that an absent party takes at each listing
                                        secs = a * work + halves * keys * ((kit + 700) / CO.AES + 40 * t32) + a / size * (fx["stream"] / CO.AES + fx["secs"]) + early
                                        out.append(dict(any=(base + move / M + online) / 1e3, rounds=rounds, after=online / 1e3, secs=secs, nonces=a, tests=tests, bodies=bodies, halves=halves, base=base_profile,
                                                        down=(a * (bits / 8 + 2688 + fx["down"] / size) + halves * kit / 8 + two * 784 * tests + 100 * bodies + 200 * lists + 7 * bodies * share + told) / 1e3,
                                                        profile=base_profile + (cap, round(rR, 3), round(rM, 3), mix),
                                                        at=f"row {row['row']}, panels {T1}, {T2}, {r} digits, cap {cap}, rho {rR:.3f}, {rM:.3f}{', mixed' * mix}; {W} a step, {s:.2f} plain{', masks ahead' * (ahead and not two)}{', index first' * index}"))
    return out


def both(cell, two, on, at, caps=(1, 2, 3, 4), hope=0):
    plain = rows(*cell, two, on)
    best = {}
    for x in plain:
        best[x["base"]] = min(best.get(x["base"], 1e9), x["any"] + 9 * max(0, x["rounds"] - at[1]))
    near = set(sorted(best, key=best.get)[:3]) | {min((x for x in plain), key=lambda x: x["rounds"])["base"]}
    moved = rows(*cell, two, on, caps, hope, near)
    front = lambda res: [x for x in res if not any(y["profile"] == x["profile"] and y["rounds"] <= x["rounds"] and y["any"] < x["any"] for y in group[x["profile"]])]
    group = {}
    for x in moved:
        group.setdefault(x["profile"], []).append(x)
    moved = front(moved)
    return [pick(plain, r, "any") for r in at], [pick(moved, r, "any") for r in at], moved


show = lambda xs: ", ".join("-" if x is None else "%.1f/%.0f" % (x["any"], x["down"]) for x in xs)
CELLS = (("3 of 4, 1", 4, 1, 3, 2), ("5 of 7, 2", 7, 2, 5, 3), ("7 of 10, 3", 10, 3, 7, 4), ("9 of 13, 4", 13, 4, 9, 5), ("13 of 19, 6", 19, 6, 13, 7), ("17 of 25, 8", 25, 8, 17, 9),
         ("3 of 3, 1", 3, 1, 3, 1), ("5 of 5, 2", 5, 2, 5, 1), ("9 of 9, 4", 9, 4, 9, 1), ("13 of 13, 6", 13, 6, 13, 1), ("17 of 17, 8", 17, 8, 17, 1), ("25 of 25, 12", 25, 12, 25, 1))
PRINT3 = (59, 42, 34, 29, 24, 22, 110, 109, 110, 110, 111, 113)
LEVER3 = {0: 39, 1: 33, 2: 26, 3: 23, 4: 19, 5: 17, 6: 62, 7: 84, 8: 84}
AT3, AT2 = (3.1, 3.2, 3.5, 5), (2.1, 2.15, 2.5)

print("1. The test on row 3, and the pool")
ps, y = pairs(B0["THREE"][0])
print("   e^-(S - 1) lambda = %.4f; pairs:" % y, ", ".join("%.3f, %.3f%s" % (a, b, " mixed" * m) for a, b, m in ps))
p, (rR, rM, _) = 0.582, ps[0]
for cap in (1, 2, 3, 4, 40):
    x = plans(p, rR, rM, 0, cap)[0]
    print(f"   cap {cap}, even pair, one position a step: {x[3]:.3f} nonces and {x[4]:.3f} tests, for {1 / p:.3f}")
rng, fresh, tests, runs = np.random.default_rng(3), 0, 0, 200000
stage = 0
done = 0
fresh = 1
while done < runs:
    u = rng.random()
    tests += 1
    if u < (p if stage == 3 else rR * p):
        done, stage, fresh = done + 1, 0, fresh + 1
    elif stage < 3 and u >= 1 - rM * p:
        stage += 1
    else:
        stage, fresh = 0, fresh + 1
x = plans(p, rR, rM, 0, 3)[0]
check("at cap 3 a run takes %.3f nonces and %.3f tests, the formula %.3f and %.3f" % (fresh / runs, tests / runs, x[3], x[4]), abs(fresh / runs - x[3]) < 0.01 and abs(tests / runs - x[4]) < 0.015)
x = both(CELLS[5][1:], 0, "", AT3, (3,))[1][1]
check("a moved signature among 25 still takes %.2f nonces, over 1.3" % x["nonces"], x["nonces"] > 1.3)
if WRONG:
    sys.exit(len(bad) != 1)

print("\n2. Three rounds, at", AT3, ": plain | moved; then with the five levers")
for i, (name, *cell) in enumerate(CELLS):
    for on in ("", "DHAYI"):
        a, b, res = both(cell, 0, on, AT3)
        want = PRINT3[i] if not on else LEVER3.get(i)
        line = f"{name}{', levers' * bool(on)} | {show(a)} | {show(b)} | saves " + ", ".join("-" if None in (u, v) else "%.0f%%" % (100 - 100 * v["any"] / u["any"]) for u, v in zip(a, b))
        check(line + f" (plain printed {want})", abs(a[1]["any"] - want) <= 0.6) if want else print("     " + line)
        for j in (1, 3):
            u, v = a[j], b[j]
            print(f"        at {AT3[j]}: {v['at']}; nonces {v['nonces']:.2f} ({u['nonces']:.2f}), tests {v['tests']:.2f}, bodies {v['bodies']:.2f} ({u['bodies']:.2f}), half kits {v['halves']:.1f} ({u['halves']:.1f}), after {v['after']:.1f} ({u['after']:.1f}) kB"
                  + (f", core-seconds {v['secs']:.3g} ({u['secs']:.3g})" if not on else ""), flush=True)
        print("        by cap 1 to 4, kinds by stage alone, even pair, at 3.2 and 5:", "; ".join(show([pick([x for x in res if x["profile"][5:] == (c, round(ps[0][0], 3), round(ps[0][1], 3), 0)], r, "any") for r in (3.2, 5)]) for c in (1, 2, 3, 4)))

print("\n3. Two rounds, at", AT2, ": plain | moved, all doubled | one number (its rate reads the key) | a double kit at the price of a plain one")
for i, want in ((0, 78), (2, 52), (5, 47), (6, 137), (10, 152)):
    name, *cell = CELLS[i]
    got = [both(cell, 1, "", AT2, (1, 3), h) for h in (0, 1, 2)]
    check(f"{name} | {show(got[0][0])} | " + " | ".join(show(g[1]) for g in got) + f" (plain printed {want})", abs(got[0][0][1]["any"] - want) <= 0.6)


def mv(row, test, cap=3):
    """Mean pass of a test, nonces and half kits for a test, with one position a step, on the even pair."""
    if not cap:
        return test, 1 / test, 1
    rR, rM, _ = pairs(row)[0][0]
    x = plans(round(test, 5), rR, rM, 0, cap)[0]
    return 1 / x[4], x[3], 1 + x[5]


print("\n4. Few sign alone, on deposits, cap 3 (rough; deposits for a kit doubled): at 3.2, 4.2, 4.5 and 6 rounds, plain | moved")
def alone(cap):
    edit = lambda s: (s.replace("in plans(test, four):", "in plans(MV(row, test)[0], four):").replace("lists, a = 1 / fit, 1 / (test * fit)", "lists, a = 1 / fit, MV(row, test)[1] / fit")
                      .replace("rounds + 1 + late))", "rounds + 1 + late)); kits, opens = kits * MV(row, test)[2], opens * MV(row, test)[2]").replace("+ (lists if late else bodies) * point", "+ bodies * (point + (8 + EK) * (MV(row, test)[2] - 1))"))
    space = {"__file__": str(HERE / "moulin_alone_costs.py"), "MV": lambda row, test: mv(row, test, cap)}
    exec(edit((HERE / "moulin_alone_costs.py").read_text().split('\nprint("1. Controls")\ncheck(f"a helper')[0]), space)
    return space
AL = [alone(0), alone(3)]
for i, want in ((1, (136, 130)), (4, (192, 142)), (8, (45, 34))):
    name, M, f, T, slots = AL[0]["SIZES"][i]
    got = []
    for A in AL:
        res = [A["alone"](M, f, T, slots, four, ["3", "3s"]) for four in (0, 1)]
        got.append([min((A["best"](x, r) for x in res[:1 + (r > 4)] if A["best"](x, r)), key=lambda y: y["top"]) for r in (3.2, 4.2, 4.5, 6)])
    check(f"{name} | " + " | ".join(", ".join(y["text"] for y in g) for g in got) + f" (plain printed {want} at 3.2 and, in the form with four rounds, 4.2)", abs(got[0][0]["top"] - want[0]) < 0.6 and got[0][1]["top"] < want[1] + 0.6)

print("\n5. Large groups on pair keys and keys of three, cap 3 (rough; half as many blinds and one sum more for a double kit): chains with all bodies at once, kB sent/received at rounds")
def large(cap):
    new = ("if chain:\n                    x = PL(round(test, 5), chain[0])\n                    lists, a = x[2] / fit, x[3] / fit\n                    kits, bodies, d = (chain[0] + x[5]) * lists, chain[0] * lists, x[5] / chain[0]\n"
           "                    sums, rounds, blinds = lists + (2 + d) * bodies, 3 * lists, (x[4] + (x[4] - x[3]) / (RM * round(test, 5)) / 2) / fit\n                if False:\n")
    space = {"__file__": str(HERE / "tables_large_costs.py"), "__name__": "large", "RM": ps[0][1], "PL": lambda p, W: next(x for x in plans(p, *ps[0][:2], 0, cap) if x[0] == W)}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / "tables_large_costs.py").read_text().split('\nif __name__ == "__main__":')[0].replace("if chain:\n", "d = 0\n                " + new).replace("+ bodies * 3680 / lanes,", "+ bodies * (3680 / lanes + (8 + eK) * d),"), space)
    return space
LG = [large(0), large(3)]
for M, f, T, w, l, g, size, want in ((34, 11, 23, 6, 3, 2, (36, 270), 106), (64, 21, 43, 8, 4, 2, (44, 264), 77), (100, 33, 67, 8, 4, 2, (68, 272), 68), (100, 33, 67, 8, 4, 3, (68, 272), 61), (128, 42, 86, 8, 4, 2, (66, 264), 69)):
    got = [[S["rows"](S["Large"](M, f, g, w=w, lanes=l), T, size, chain=(c, 1)) for c in cs] for S, cs in zip(LG, ((1, 2, 3, 4), (1, 2, 3, 4, 5)))]
    check(f"{T} of {M}, keys of {g} | " + " | ".join(", ".join("%.0f/%.0f at %.1f" % (y["kB"], y["down"], y["rounds"]) for y in x) for x in got) + f" (a chain of three printed {want})", abs(got[0][2]["kB"] - want) < 0.6)

print("\n6. Serac. A small chance b of a move saves (M - 1) b nonces and adds about b tests, each with its cores")
for name, total, level, p, fit, nonce in (("3 of 5 alone, 8.8 rounds", 96, .0829, .917, .980, 29.8), ("13 of 25 alone, 9.4 rounds", 182, .1243, .878, .977, 29.8), ("17 of 25 on nine slots, 7.8 rounds", 38, .0829, .917, .988, 29.8 / 9)):
    M, test = exp(level), total * p * fit - nonce      # level and mean pass of moulin_cores_table.py; a miss of the format follows a release and cannot move
    t = (1 + 1 / M**2) / (p * fit)
    n = t - 1 / fit                                    # the loss inside the test meets both verdicts: one move for each release
    print(f"   {name}: a nonce times (M - 1) is {nonce * (M - 1):.1f} kB, a test {test:.0f} kB; at the even pair {n * nonce + t * test:.0f} kB for {total}")

print("\n7. Other joint nonces, ideal pair with no cap: tests M + 1/M times the printed share of misses, and one move for each release (rough)")
import _ranked_pick as RP
MJ = {J: RP.fit(RP.bound(5), J)[0] for J in (1, 8)}
def moved(M, tries, nonce, test, online, extra=0, passes=0.590862):
    t = (M + 1 / M) * tries / M
    n = t - tries * passes      # the loss inside the test meets both verdicts: one move for each release
    return n, t, n * nonce + t * (2 * test + online) + (t - n) * extra
kit, row = 764 * 20.25 + 1165 * 25.75 + 6900 + 2200 + 700, 1067 * 172.5
check("unaided Moulin: the parts give %.2f MB, printed 3.44" % (1.763 * (1950e3) / 1e6), abs(1.763 * 1950e3 - 3.44e6) < 1e4)
a, b = (moved(MJ[1], 1.763, 1950e3 - kit - 7063, kit, 7063, x) for x in (0, row))
live = 0.996      # a void attempt meets no message, so it takes no round
print(f"   unaided, 17 of 25: {a[0]:.2f} nonces, {a[1]:.2f} tests, {a[2] / 1e6:.2f} MB if the test row keeps its key and {b[2] / 1e6:.2f} if it is keyed anew; plain 3.44, ranked pick 3.04; rounds {4 * live * a[1]:.1f} for {4 * live * 1.763:.1f} (pick {5 * live * 1.501:.1f})")
for name, each, online, total, rounds, dep in (("majority, 17 of 25", 742.8e3, 9.6e3, 1298, 9.6, 0), ("packed majority, 17 of 25", 201.3e3, 9.6e3, 363, 9.6, 0), ("helped, 13 of 25", 1370e3 * 0.58 - 15.7e3, 0, 1370, 6.9, 15.7e3)):
    x = [moved(MJ[1], 1 / 0.58, each * (1 - s) + 2.7e3 * bool(online) + dep / 2, each * s + dep / 4, max(0, online - 2.7e3))[2] / 1e3 for s in (0.03, 0.05)]
    pk = MJ[8] / MJ[1] / 0.58 * (each * (1 + 7 * 0.006) + dep * (1 + 7 / 16) + online + 7 * 300 * bool(online)) / 1e3
    print(f"   {name}: {x[0]:.0f} to {x[1]:.0f} kB for {total}, if a test takes 3 to 5% of an attempt; a pick among eight about {pk:.0f}; rounds about {(4 if dep else 5) * live * moved(MJ[1], 1 / 0.58, 0, 0, 0)[1] + (not dep):.1f} for {rounds}")
for M in (1.762, 1.692):      # the bound of the test on its rows; the mean attempts are 1.987 (graupel/costs.py), and 8.2 s is the party time in benchmarks/README.md
  n, t = moved(M, 1.987, 0, 0, 0, passes=1 / 1.987)[:2]
  print(f"   Graupel, 17 of 25, M = {M}: {n:.2f} nonces, {t:.2f} tests, {n * 2.8 + t * 7.55:.0f} kB with no second lock and {n * 2.8 + t * 9.55:.0f} with one of 2 kB, for 20.5; {8.2 * n / 1.987:.1f} core-seconds for 8.2 if the {2 * t / n:.1f} coins for a nonce cost no more than one; rounds {3 * t:.1f} for 6.0")

print("\n8. A ranked pick on Frazil (rough): one attempt a step, index first; each further challenge takes a kit with its bits lifted, a number and T sums")
for i in (0, 5, 10):
    name, M, f, T, slots = CELLS[i]
    x = min((y for y in rows(M, f, T, slots, 0, "I") if y["rounds"] <= 6 and y["bodies"] < 2), key=lambda y: y["any"])
    sh, ahead = 1 / slots if slots > 1 else (2 * f + 1) / M, (x["any"] - x["after"]) / x["nonces"]
    out, E = [], 32 if M + slots > 32 else 33
    for J in (1, 2, 4, 8, 16):
        tries = x["nonces"] * RP.fit(0.0583, J)[0] / RP.fit(0.0583, 1)[0]
        out.append("J = %d: %.2f, %.1f" % (J, tries, tries * (ahead + J * (E * T + 15) / 1e3 + (f + 1) * EP / 1e3 + (J - 1) * 2500 * sh / 8e3) + (x["after"] - x["nonces"] * (E * T + 15 + (f + 1) * EP) / 1e3)))
    y = [pick(both(CELLS[i][1:], 0, "I", (5, 6.5), (c,))[2], 6.5, "any")["any"] for c in (2, 3)]
    print(f"   {name}: nonces, kB | " + "; ".join(out) + " | moved, index first, within 6.5 rounds, at the caps 2 and 3: %.1f, %.1f" % tuple(y))
sys.exit(1 if bad else 0)
