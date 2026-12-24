"""Prices of Frazil (proofs/frazil.md), on the counts of the engine on seeds.

Run:  python3 moulin_tables_costs.py              (about two minutes)
      python3 moulin_tables_costs.py --controls   doubles the gates of a place; the first check must then fail

An entry gives kB sent by the busiest party / kB received, for a later signature, at a mean number of rounds after the message.
The search runs over the rows of constants, panels, digits of w and the number of positions that a step names. A cell may mix two schedules under one profile.
Roles turn from batch to batch, but a first batch in two rounds charges whole tables to its garblers.
A row of the last table is charged 33 bytes where the specification has 32. So in two rounds the kB sent read high by under 0.3 (0.4 in a first batch), and the kB that the coordinator keeps by under 2.6.
"""
import contextlib
import io
import sys
from collections import Counter
from math import ceil, comb, exp, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import ndtr

import _cores as CO

HERE, Q, TWICE, bad = Path(__file__).resolve().parent, CO.Q, 2 if "--controls" in sys.argv else 1, []
space = {"__file__": str(HERE / "seed_engine_costs.py"), "__name__": "engine"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_engine_costs.py").read_text().split('print("1. Controls")')[0], space)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


# moulin_tables_constants.py: the chance of at most 55 hints after Pick, by the deviation of the second part with the error of the digits
FIT = dict(zip(range(15000, 21501, 500), (.998, .997, .995, .993, .989, .984, .977, .968, .957, .942, .923, .901, .874, .842)))
NU, SQUARES = 3140, 7450                                # the bound on the shift, and on the squared weights
PARTS = ((1280, 4), (1536, 5))                          # places, and bits of a magnitude
GATES = dict(deep=((55, 74), 10), shallow=((62, 89), 60))      # rows in one block; alias tables compared in groups. Then further products for a place
FAIR = (51, 63)
KIT = {16: (305, 495, 647), 32: (350, 490, 1410), 64: (467, 484, 4427), 128: (708, 477, 16428)}      # gates, bits of squares, products (shallow_circuits.py)
THREE = [dict(row="3", n=17, k=43, v=8, s=(2.6, 1.7), G=128, level=9.13)]
TWO = [dict(row=r, n=18, k=86, v=8, s=(2.6, 1.7), G=G, level=9.12, p=p) for r, G in (("2", 16), ("2f", 32)) for p in (61, 101, 151, 211)]
TWO += [dict(row="2s", n=17, k=44, v=6.8, s=(3.1, 1.72), G=32, level=9.14, p=p) for p in (151, 211)]
primes, EP = lambda n0: (31, 37, 41, 43, 47) if n0 < 2 ** 15 else (41, 43, 47, 53, 59), 37
lifts = lambda n, m: sum(n - i for i in range(m)) + n
nonce_bits = lambda n, gates: sum(c * (TWICE * g + lifts(n - a, m)) for a, ((c, m), g) in enumerate(zip(PARTS, gates))) + 256 * n


def ring_check(M, f, slots, rows, n, products):
    """Name, Join and check of a batch with bits and one ring of n bits. A check that folds has blocks for the products of one slot, and in each slot an Open and two blinds."""
    flat, l = M > 3 * f, 256 if M + slots > 32 else 260

    def count(k):
        x, y = (space["batch"](M, f, int(rows / k), 0, int(r / k), l=l, lr=l, flat=flat) for r in (0, products))
        return {key: x[key] + (y[key] - x[key]) * n / 4 for key in ("sent", "down", "stream", "secs")}

    out = count(1)
    if flat or slots == 1:
        out["stream"] += 8 * (slots - 1) * M * comb(M - 1, f) * (32 + 32 * n)
        return out
    one, more = count(slots), (slots - 1) * l / 8 * (1 + n)
    return dict(sent=one["sent"] + more * (f + 1) / M, down=one["down"] + more, stream=one["stream"] + 8 * more * (2 * M + 1) * comb(M - 1, f), secs=out["secs"])


def chances(row, M, f, T1, T2, r, two):
    step = row["k"] * Q / 2 ** (row["n"] - 1)
    v, (s1, s2), M0 = row["v"], row["s"], float(np.prod(primes(comb(M, f)), dtype=float))
    B, L = NU / (sqrt(12 * v) * step), 2 ** row["n"] / (2 * v * step)
    wide = sqrt((6 * step) ** 2 * (v / 3 + s1 * T1 / (T1 - f)) + 32 * 1183 ** 2 * T1 / (T1 - f))
    narrow = sqrt(step ** 2 * (v + s2 * T2 / (T2 - f)) + 1200 ** 2 * T2 / (T2 - f) + (Q / 2 ** r) ** 2 * T2 / 12)
    eta = L * (10.9 * sqrt(comb(M, f) * (2.0 ** -44 + two * SQUARES / M0 ** 2)) + two * 448 / M0)
    test = exp(-row["level"] * B - eta - two * 2.5 * L / row.get("p", 1)) * -np.expm1(-L / row["G"]) * row["G"] / L
    fit = float(np.interp(narrow, list(FIT), list(FIT.values()), right=0)) * (1 - 2 * ndtr(-(2 ** 19 - 196) / wide)) ** 1280
    return test, fit, wide, narrow, B, L


def level(loads, wide, narrow, T1, T2):
    """The least load of the busiest party once the places of Commit are dealt out. loads: the number of parties of each kind, and their bytes beside Commit."""
    lo = max(x for n, x in loads if n)
    room = lambda top, most: sum(n * min(most, top - x) for n, x in loads if n) + 1e-6
    fits = lambda top: room(top, wide) >= wide * T1 and room(top, narrow) >= narrow * T2 and room(top, wide + narrow) >= wide * T1 + narrow * T2
    hi = lo if fits(lo) else lo + wide + narrow
    while hi - lo > 1e-3:
        lo, hi = (lo, (lo + hi) / 2) if fits((lo + hi) / 2) else ((lo + hi) / 2, hi)
    return hi


def rows(M, f, T, slots, two, depth="deep", size=36, alone=False, first=0, N=None):
    N = N or M                                          # holders, whose sets have the seeds
    show, keys, out, lanes = 1 / slots if slots > 1 else (2 * f + 1) / M, comb(N - 1, f), [], T - f
    size, wide8 = first or slots * round(size / slots), N + slots > 32
    t16, t32, tk = (0.73e-9, 1.75e-9, 7e-9) if wide8 else (0.38e-9, 1.04e-9, 7e-9)      # a piece of 16 or 32 bits times a point; a whole element with its stream
    t16 = t16 if M > 3 * f else t32                     # a check that folds needs all points modulo its whole ring
    E = 32 if wide8 else 33                             # bytes of an element of the check field, at 256 or 260 bits
    for row in TWO if two else THREE:
        if row["row"] == "2s" and comb(N, f) >= 2 ** 15:
            continue
        n, G, (gates, extra), PRIMES = row["n"], row["G"], GATES[depth], primes(comb(N, f))
        bits, (kg, kl, kp) = nonce_bits(n, gates) - 1280 * (row["row"] == "2s"), KIT[G]
        kit, products = kg + kl + 22, sum(c * (g + extra) for (c, _), g in zip(PARTS, gates))
        big = sum(c * sum(n - a - i > 16 for i in list(range(m)) + [0]) for a, (c, m) in enumerate(PARTS))
        work = (bits + sum(c * x for (c, _), x in zip(PARTS, FAIR)) + 1280 * 23 + 256 * n) * keys / CO.AES + keys * (big * t32 + (1280 * 5 + 1536 * 6 - big) * t16 + 2560e-9 + 512e-9) + 2816 * 16e-6
        for T1 in range(f + 1, min(M, f + 6) + 1):
            for T2 in sorted({f + 1, f + 2, (3 * f + 3) // 2, 2 * f + 1, (M + 2 * f + 1) // 2, M}):
                for r in (11, 12, 13):
                    test, fit, wide, narrow, B, L = chances(row, N, f, T1, T2, r, two)
                    if fit < 0.8:
                        continue
                    a = 1 / (test * fit)
                    for K in (1, 2, 3, 4, 5, 6):
                        for ahead in (0, 1) if not two else (1,):
                            steps = 1 / (1 - (1 - test) ** K) / fit
                            bodies, lists = K * steps, 1 / fit
                            if first:      # one batch of this many attempts and kits, spread over the slots, and one list
                                if (K, ahead) != (first, two):
                                    continue
                                a, steps, bodies, lists = K, 1, K, 1
                            point = 3680 / lanes
                            if two:
                                kits, rounds = a, lists + steps
                                online = lists * (64 + T * E) + bodies * (len(PRIMES) * (33 * (f + 1) + 1) + point)
                                table = (sum(p - 1 for p in PRIMES) + row["p"] - G) * 33 + 2 * (M - 1) * 32
                                more, cap = kits * ((f + 1) * (table + 784) + (2 * f + 1) * G * (f + 1) * E), kits * (table + 784 + G * (f + 1) * E)
                                late, early = 0, kits * keys * (385 * 10e-9 + 235 * (f + 1) * 1e-9 + 2 * (f + 1) * tk + 128 * 98 / CO.AES) + lists * keys * 3 * T * tk
                            else:
                                kits, rounds = bodies + ahead * K * lists, (1 + ahead) * lists + (2 - ahead) * steps
                                online = lists * (64 + T * E) + 7 * kits + steps * (f + 1) * EP + bodies * (T * E + point)
                                more = cap = 0
                                early = keys * tk * (bodies * (2 * T + f + 1) + lists * 3 * T + steps * (f + 1))
                                if alone:      # Open and Answer on deposits, as in the first kind of Serac
                                    rounds, online = rounds + steps, online + bodies * (70 + 37 * T)
                                    more = cap = (a * 256 * 37 + kits * (G * 33 + 37 + 70 * T)) * f
                                    cap /= M - T
                            one = ring_check(M, f, slots, size * (products + kits / a * kp), 22, size * (2816 * 6 + 256 * 2816 / 256 + kits / a * 40))
                            cn, ck = ring_check(M, f, slots, size * products, n, size * 2816 * 7), ring_check(M, f, slots, 256 * kp, 22, 256 * 40)
                            apart = {x: cn[x] + ck[x] * kits / a * size / 256 for x in cn}
                            fx = one if two or one["sent"] < apart["sent"] else apart
                            fx = one if first else fx
                            base = bool(first) * a * 32 * n * ((2 * f + 1) / M - show) + a * bits * show * (1.01 if slots > 1 else 1) / 8 + kits * kit * show / 8 + a / size * (fx["sent"] + two * EP * (M - 1))
                            commit = a * (3680 * T1 + 192 * r * T2)
                            move, cap = commit + more, cap + a * (3680 + 192 * r) * (not alone or 1)
                            x, most = min(cap, (move + T * online) / M) if M > T else 0, move / M
                            if first and two:      # tables and rows go whole to arcs of parties, and only Commit is levelled around them
                                whole = Counter(sum((table + 784) * ((j - i * (f + 1)) % M <= f) + G * (f + 1) * E * ((j - i * (f + 1)) % M <= 2 * f) for i in range(K)) for j in range(M))
                                most = level([(c, y) for y, c in whole.items()], a * 3680, a * 192 * r, T1, T2)
                            secs = a * work + kits * keys * ((kit + 700) / CO.AES + 40 * t32) + a / size * (fx["stream"] * keys / comb(M - 1, f) / CO.AES + fx["secs"]) + early
                            out.append(dict(any=(base + most + online) / 1e3, even=(base + move / M + online) / 1e3, fixed=max(base + online + (move - (M - T) * x) / T, base + x) / 1e3, rounds=rounds, after=online / 1e3, secs=secs,
                                            down=(a * (bits / 8 + 2688 + fx["down"] / size) + kits * (kit / 8 + two * 784) + 100 * bodies + 200 * lists) / 1e3,
                                            keep=(3680 + 2688 + two * ((f + 1) * table + G * (f + 1) * E if two else 0)) / 1e3, fill=size * (base + move / M) / a / 1e6, size=size, profile=(row["row"], row.get("p"), T1, T2, r), signs=(1 - (1 - test) ** K) * fit, minutes=size * secs / a / 60,
                                            at=f"row {row['row']}" + (f", p' {row['p']}" if two else "") + f", panels {T1} and {T2}, {r} digits, widths {wide:.0f} and {narrow:.0f}, test {test:.3f}, format {fit:.3f}; "
                                               f"{K} a step{', masks ahead' if ahead and not two else ''}; {a:.2f} attempts, {bodies:.2f} bodies, {kits:.2f} kits; a nonce {bits * show / 8e3:.1f} kB"))
    return out


def pick(res, at, key):
    """The least bytes at this mean number of rounds, on one schedule or on a mix of two, under one profile. A mix mixes every figure and names both schedules."""
    best = None
    for profile in {x["profile"] for x in res}:
        own = [x for x in res if x["profile"] == profile]
        for x in (x for x in own if x["rounds"] <= at):
            for y in [x] + [y for y in own if y["rounds"] > at]:
                w = (at - x["rounds"]) / (y["rounds"] - x["rounds"]) if y is not x else 0
                if best is None or (1 - w) * x[key] + w * y[key] < best[0]:
                    best = (1 - w) * x[key] + w * y[key], x, y, w
    if best is None:
        return None
    _, x, y, w = best
    if w == 0:
        return dict(x)
    a, b = x["at"].split("; "), y["at"].split("; ")
    i = next(i for i, (u, v) in enumerate(zip(a, b)) if u != v)
    mixed = {z: (1 - w) * x[z] + w * y[z] for z in x if isinstance(x[z], float) and x[z] != y[z]}
    return dict(x if w < 0.5 else y, **mixed, at="; ".join(a[:i] + [f"{1 - w:.2f} on ({'; '.join(a[i:])}) and {w:.2f} on ({'; '.join(b[i:])})"]))


show = lambda x, key: "-" if x is None else "%.0f/%.0f" % (x[key], x["down"])


def table(name, M, f, T, slots, **k):
    for two, at in ((0, (3.1, 3.2, 3.5, 4)), (1, (2.1, 2.15, 2.25, 2.5))):
        res = rows(M, f, T, slots, two, **k)
        x, keys = pick(res, at[1], "any"), ("any", "fixed") if M > T else ("any",)
        print("  ", name, "|", " | ".join(", ".join(show(pick(res, r, key), key) for r in at) for key in keys))
        start = [next(y for y in rows(M, f, T, slots, two, depth="shallow", first=n) if y["profile"] == x["profile"]) for n in (2, 3)]
        short, small = pick(rows(M, f, T, slots, two, **dict(k, depth="shallow")), at[1], "any"), pick(rows(M, f, T, slots, two, **dict(k, size=9)), at[1], "any")
        print(f"      at {at[1]}: {x['at']}; {x['after']:.1f} kB after the message, {x['secs']:.2g} core-seconds; a batch of {x['size']} sends {x['fill']:.2f} MB and works {x['minutes']:.2g} core-minutes; the coordinator keeps {x['keep']:.0f} kB an attempt;"
              f" short circuits {show(short, 'any')}; batches of about nine {show(small, 'any')}; a first batch of two and of three: " + ", ".join("%s, %.2g s, signs with %.2f" % (show(y, "any"), y["secs"], y["signs"]) for y in start), flush=True)


print("1. Controls")
serac = 1280 * (TWICE * 91 + lifts(17, 5)) + 256 * 17
check(f"the counts give Serac's nonce {serac / 8e3:.1f} kB, printed 29.8", abs(serac / 8e3 - 29.8) < 0.1)
if TWICE > 1:
    sys.exit(len(bad) != 1)
x = ring_check(25, 8, 9, 36 * 1280 * 91, 17, 1280 * 217)["sent"] / 1e3
check(f"name, Join and check of a batch among 25 on a ring of 17 bits: {x:.1f} kB, one salt, 24 MACs and 24 elements of 32 and of 544 bytes", abs(x - (64 + 24 * (32 + 32 + 544)) / 1e3) < 0.1)
x, y = (ring_check(23, 8, k, k * 36 * 1280 * 91, 17, k * 1280 * 217) for k in (7, 1))
check(f"a check that folds on seven slots among 23 gets the replies of one slot and six more Opens of 585 bytes: {x['down'] - y['down']:.0f} bytes more", abs(x["down"] - y["down"] - 6 * 585) < 1e-6)
rng, p, K = np.random.default_rng(1), 0.57, 3
first = rng.geometric(p, 200000)
check("a chain of three at 0.57: %.3f steps by simulation, %.3f by the formula" % (np.ceil(first / K).mean(), 1 / (1 - (1 - p) ** K)), abs(np.ceil(first / K).mean() * (1 - (1 - p) ** K) - 1) < 0.005)
y = [chances(THREE[0], 25, 8, 12, 17, 12, 0)[0], chances(TWO[1], 25, 8, 12, 17, 12, 1)[0]]
check("the tests pass with %.3f and %.3f among 25 beside 8, where the file on constants has 0.582 and 0.492" % tuple(y), abs(y[0] - 0.582) < 0.002 and abs(y[1] - 0.492) < 0.003)
x = pick([dict(profile=0, rounds=r, any=k, down=1.0, after=1.0, secs=1.0, fill=v, size=36, at=f"a row; {s}") for r, k, v, s in ((3.0, 10.0, 2.0, "long"), (4.0, 6.0, 1.0, "short"))], 3.25, "any")
check("a quarter of the way between two schedules all figures mix: %.2f sent and %.2f for a batch, where the nearer end has 10 and 2" % (x["any"], x["fill"]), (x["any"], x["fill"], x["size"]) == (9, 1.75, 36))
x = next(y for y in rows(25, 12, 25, 1, 1, depth="shallow", first=2) if y["profile"] == ("2", 211, 18, 25, 13))
check("in a first batch of two attempts among 25 with 12 corrupt one party garbles twice and sends %.0f kB, where the mean over parties is %.0f" % (x["any"], x["even"]), x["any"] > x["even"] + 8)
print("   a nonce: %d kbit on rings of 17 and 16 bits, %d on 18 and 17; %d and %d on short circuits" % tuple(round(nonce_bits(n, GATES[d][0]) / 1e3) for d in GATES for n in (17, 18)))
print("\n2. Slots. Three rounds at 3.1, 3.2, 3.5 and 4, then two rounds at 2.1, 2.15, 2.25 and 2.5: any T sign | a fixed set signs")
for name, *s in (("3 of 4, 1 corrupt", 4, 1, 3, 2), ("3 of 5, 1 corrupt (only the fixed set is allowed)", 5, 1, 3, 2), ("5 of 7, 2 corrupt", 7, 2, 5, 3), ("7 of 10, 3 corrupt", 10, 3, 7, 4), ("9 of 13, 4 corrupt", 13, 4, 9, 5), ("13 of 19, 6 corrupt", 19, 6, 13, 7), ("17 of 25, 8 corrupt", 25, 8, 17, 9)):
    table(name, *s)
print("\n3. All 2f + 1 prepare and sign")
for f in (1, 2, 4, 6, 8, 12):
    table(f"{2 * f + 1} sign, {f} corrupt", 2 * f + 1, f, 2 * f + 1, 1)
print("\n4. Fewer preparers beside eight corrupt, 17 sign")
for M in (23, 21, 19):
    table(f"{M} prepare", M, 8, 17, M - 16)
print("   under a key of 25 holders, at 3.2 and 2.15 rounds:", "; ".join(f"{M} prepare: " + ", ".join("%s, %.0f s" % (show(y, "any"), y["secs"]) for y in (pick(rows(M, 8, 17, M - 16, two, N=25), r, "any") for two, r in ((0, 3.2), (1, 2.15)))) for M in (23, 21, 19, 17)))
sys.exit(1 if bad else 0)
