"""Rows and costs for proofs/glaze-committees.md: groups of signers under one joint test on a grid.

Run: python3 committees_costs.py   (a few minutes)
Sessions follow _few.py. The rival takes turns: f + 1 of the signers run Rime, and the others approve with a gate for each
of them. Its constant M comes from Rime's printed rows, plain or with shaped nonces, with ln M scaled as the root of the
share's squared length over V. Its widths are chosen for bytes, as ours are.
"""
import importlib
import json
from itertools import combinations
from math import ceil, comb, exp, floor, log, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

import _committees as cm
from _committees import STEP, V0, best_order, bound, clip, lack, level_for, ranges, rows, statistic
from _few import _fit, at_rounds, key_check, least_level, mean_cost, points, session, widths

row = importlib.import_module("_table").row
ROUNDS, GAUSS, GRID = (3.3, 4, 5, 8), (13994 / 256, 571 / 256), (7.17**2, 1.47**2)
POOL = 0.0252                                       # kB an attempt in a pool of 1,024 (committees_pool.py)
UP, DOWN = (0.960 + POOL + 9 / 8000, 1.840 + 0.064, 0.064 + 0.208), (1.92 + POOL, 0.006, 0.536)
show = lambda pts, at=ROUNDS: " | ".join(f"{at_rounds(pts, r):.1f}" for r in at)
SHAPED = {tuple(x["line"][:2]): (x["line"][6] / 2**30, x["line"][4]) for x in json.loads((Path(_fit.__file__).parent / "_rows_shaped.json").read_text()) if x["set"] == 65}
printed = lambda kind, t, n: SHAPED[t, n] if kind == "shaped" else (lambda r: (log(r.M), r.V))(row("STOCK_65" if kind == "stock" else "MASKED_65", t, n))


def received(p, c, up, down, rounds=4):
    """kB received under the mix of two schedules that sends least at this mean number of rounds."""
    pts = [(r, b, session(K, p, c, *down, want=w)[1]) for r, b, K, w in points(p, c, *up)]
    mix = lambda a, b: [x + (y - x) * (rounds - a[0]) / (b[0] - a[0]) for x, y in zip(a[1:], b[1:])]
    return min([list(a[1:]) for a in pts if a[0] <= rounds] + [mix(a, b) for a in pts for b in pts if a[0] <= rounds < b[0]])[1]


def joint(top, groups, roundings, up, mod=512):
    """The row with the fewest bytes at four rounds: (hidden, V, B, level, ranges, pass, c, schedules)."""
    hidden, v, B, _, c = min(rows(top, groups, roundings), key=lambda r: at_rounds(points(0.99 * exp(-r[3]), r[4], *up)[::3], 4) or 1e9)
    level = ceil(level_for(B, groups) * 1000) / 1000
    span = ranges(B, level, groups, mod)
    if span[3] < 192 and mod == 512:                # ten bits in place of nine: four more bits an attempt
        span, up = ranges(B, level, groups, 1024), (up[0] + 0.0006, *up[1:])
    p = exp(-level) * -np.expm1(-STEP * span[3])
    return hidden, v, B, level, span, p, c, points(p, c, *up)


def turns(kind, t, n, signers, scale=1.0):
    """(attempts, schedules, kB received at four rounds, pass, c): the mean over 'signers', of which t work on the key t of n."""
    if t == 2 and n > 5:
        n, scale = 5, scale * sqrt((1 + (n - 2) / 4) / 1.75)
    (ln_m, v0), a, extra = printed(kind, t, n), t / signers, 0.080 * (t - 1) * (kind == "shaped")
    up = (1.92 * a, 3.68 * a, a * (0.177 + extra) + (1 - a) * 0.048 * t)
    down = (1.92 * a, 0, a * (0.291 + 0.112 * t + (kind == "shaped") * (0.096 * t - 0.030)) + (1 - a) * (0.064 * t + 0.128))
    p, c = min(((exp(-t * ln_m * scale * sqrt(v0 / v)), c) for _, v, c in widths(t, t)), key=lambda x: at_rounds(points(*x, *up)[::3], 4) or 1e9)
    return 1 / (p * c), points(p, c, *up), received(p, c, up, down), p, c


def rest(n, held, weights):
    """The least variance of a rest, over the size j of the sets whose pieces are summed with noise, and the prior gamma."""
    w, best = np.array(weights), (float(np.dot(weights, weights)), 0)
    for j in range(2, held + 1):
        def value(x):
            noise = comb(n - 1, j - 1) / (1 - x)
            a, b = x + comb(held - 2, j - 1) / noise, comb(held - 2, j - 2) / noise
            return w @ w / a - b * w.sum() ** 2 / (a * (a + b * held))
        best = min(best, (minimize_scalar(value, bounds=(0.02, 0.999), method="bounded").fun, j))
    return best


r = row("STOCK_65", 2, 5)
assert abs(session(8, r.M**-2, r.c, 1.92, 3.68, 0.177)[1] - 26.0) < 0.1 and abs(log(r.M) * sqrt(2.5 / 1.75 * r.V / 2364e5) - log(2.088)) < 0.005
print("the model returns Rime's 26.0 kB at 2 of 5, and its scaling returns M = 2.088 at 2 of 8 within half a percent")
print("pieces, N | hid | V/10^5 | B | B^2 over the mean | level | n_min, n_max, chain, W | c | attempts | clip | order, bits lost")
found, least = {}, []
for dist, name in ((None, "stock"), (GAUSS, "Gaussian")):
    for n in (3, 5, 7, 10, 13, 16, 25):
        top, mean = bound(dist, n - 3, 3 * comb(n, 3), 20000)
        found[name, n] = x = joint(top, 3, 2, UP)
        a, loss = best_order(x[2], x[3], 3)
        print(f"{name}, {n} | {x[0]} | {x[1] / 1e5:.0f} | {x[2]:.4f} | {x[2]**2 * 32 * x[1] / mean:.2f} | {x[3]:.3f} | {x[4]} | {x[6]:.3f} | "
              f"{1 / (x[5] * x[6]):.2f} | {clip(x[2], x[3], 3):.2f} | {a}, {loss:.1f}")
        (k, mass), delta, _ = lack(x[2], x[3], 3)
        top = k[np.logaddexp.accumulate(mass[::-1])[::-1] > -200 * log(2)][-1]
        assert a * np.log1p(exp(delta[np.logaddexp.accumulate(mass) > -200 * log(2)][0])) < 130 * log(2)   # the weight to the order
        assert x[4][1] + x[4][3] <= 32 * x[4][2] and 32 * x[4][2] + 31 - x[4][0] < (512 if n <= 10 or dist and n < 25 else 1024) and V0 / x[1] * x[2]**2 > STEP**2 / 31
        least.append(exp(-STEP * top - x[3] / 3) * -np.expm1(-STEP * x[4][3]) / (1 + exp(delta[k == top][0])))
rng, sets = np.random.default_rng(9), [(m, [u for u in range(5) if u not in s]) for s in combinations(range(5), 3) for m in s]
keys = (rng.integers(-4, 5, (5, 11, 256)) for _ in range(1500))
good = np.mean([statistic(np.array([k[m] + k[out].sum(axis=0) / 3 for m, out in sets]))[0].max() <= 32 * 0.0855**2 * (136.4e6 - V0) for k in keys])
print(f"of 1,500 fresh keys on stock pieces at N = 5, {100 * good:.1f}% pass the key check")
print(f"the ranges fit modulo 512, or 1,024 on the largest rows; cells exceed the uniform mass by at most {ceil(1e3 * cm.CELL_RATIO) / 1e3:.3f}; a pass has chance {floor(1e4 * min(least)) / 1e4:.4f} or more "
      f"below the tail 2^-200, so 2^20 trials fail with chance under 2^-{floor(2**20 * min(least) * (0.687 - 1.207 / 4) / 8 / log(2))}")
lambda_s = 3 * 2.0**70 * (2824 * 2**-92.43 + 2 * 2**-118.1 + 2**-86 + 2**-90) + 2.0**64 * 36 * 640 * 2**-105.1
print(f"Lambda_s is at most {ceil(1e4 * lambda_s) / 1e4:.4f}")

print("three signers, one corrupt: pieces of the key | form | attempts | mean kB sent at", ROUNDS, "rounds | received at 4")
for (name, n), x in found.items():
    print(f"{name}, {n} | joint | {1 / (x[5] * x[6]):.2f} | {show(x[7])} | {received(x[5], x[6], UP, DOWN):.1f}")
    for kind in ("stock", "shaped") if name == "stock" else ("Gaussian",):
        t = turns(kind, 2, n, 3)
        print(f"    turns, {kind} | {t[0]:.2f} | {show(t[1])} | {t[2]:.1f} | a signer that always works: {at_rounds(turns(kind, 2, n, 2)[1], 4):.1f}")
print("share of signer sets with no couple:", ", ".join(f"{1 - (n // 2) * (n - 2) / comb(n, 3):.2f} at N = {n}" for n in (5, 10, 25)))
two = [(2 / s, (0.177 * 2 / 3 + 0.032 + K * (1.92 + 3.68 / r.M) * 2 / 3) / s) for K in range(3, 30) for s in [1 - (1 - r.c / r.M**2)**K]]
print("turns in sessions of two rounds, printed row 2 of 5, at 2.3, 2.6 and 3 rounds:", show(two, (2.3, 2.6, 3)))
print("with estimates: N | rest of a group, size | attempts | kB || rest of a signer in turns, size | attempts | kB")
for n in (5, 10, 25):
    (m, j), (mt, jt) = rest(n, n - 2, [1] + [1 / 3] * (n - 3)), rest(n, n - 1, [1] + [1 / 2] * (n - 2))
    x = joint(bound(np.multiply(GRID, m), 0, 3 * comb(n, 3), 20000)[0], 3, 2, UP)
    t = turns("Gaussian", 2, 5, 3, sqrt(mt / 1.75 * (40 * GRID[0] + 1536 * GRID[1]) / (40 * GAUSS[0] + 1536 * GAUSS[1])))
    print(f"{n} | {m:.2f}, {j} | {1 / (x[5] * x[6]):.2f} | {show(x[7])} || {mt:.2f}, {jt} | {t[0]:.2f} | {show(t[1])}")
print("single schedules at 3 of 5: pieces, K, called at most | rounds | sent | of which after the message | received")
for name, K, want in (("stock", 8, 2), ("stock", 4, 1), ("Gaussian", 5, 2), ("Gaussian", 3, 1)):
    a, late, down = (session(K, *found[name, 5][5:7], *z, want=want) for z in (UP, (9 / 8000, UP[1], 0.208), DOWN))
    print(f"{name}, {K}, {want} | {a[0]:.2f} | {a[1]:.1f} | {late[1]:.1f} | {down[1]:.1f}")

hidden, v, B, level, span, p, c, pts = found["stock", 5]
more = lambda per, call=0, fixed=0, **k: points(p, c, UP[0] + per, UP[1] + call, UP[2] + fixed, **k)
print(f"3 of 5, stock: plain slices of two thirds: {show(more(0.32, 0.613))}; responses of 20 bits: {show(more(0, -0.24))}")
print(f"  pools of 64: {show(more(0.0433))}; pools of 16: {show(more(0.1553))}; a first signature on a pool of 16, at four rounds: {2.888 + at_rounds(more(-POOL), 4):.1f}")
print(f"  one signer gathers, at 6, 8 and 10 rounds: {show(more(-0.303, 0.64, 0.032, test=3, release=2), (6, 8, 10))} beside {show(pts, (6, 8, 10))}")
print(f"  challenges from the coordinator: sent {at_rounds(more(0, 0, 0.032), 4):.1f}, received {received(p, c, (*UP[:2], UP[2] + 0.032), (0.048 + POOL, 1.926, 0.568)):.1f} at four rounds")
for bits in (74, 128):
    cm.LOG_QA = bits
    print(f"  counting 2^{bits} tries: level {level_for(B, 3):.3f}, attempts times {exp(level_for(B, 3) - level):.2f}")
cm.LOG_QA = 70
print("  higher levels:", "; ".join(f"{x:.3f} loses {best_order(B, x, 3)[1]:.1f} bits for {100 * (exp(x - level) - 1):.0f}% more attempts" for x in (1.382, 1.424)))
cm.CUT = 140
print(f"  cut and range at 2^-140: {ranges(B, level, 3)}, loss {best_order(B, level, 3)[1]:.1f} bits")
cm.CUT = 200
print("a hidden verdict (estimate): N | level | attempts | kB")
for n in (3, 5):
    w = np.array([[3 if u == i else (0 if u in s else 1) for u in range(n)] for s in combinations(range(n), 3) for i in s])
    nom, tilts = key_check(w, None, 150)
    cost = lambda v: min(least_level(lambda x: 2.0**70 * mean_cost(sqrt(2 * nom / (576 * v)), o, nu, x, v, 3, STEP**2 / 2) > 1640) for nu, o in tilts)
    make = lambda x: points(exp(-x[0]), x[1], UP[0] + 0.092, *UP[1:])
    best = min(((cost(v), c) for _, v, c in widths(3, 2, lo=19500, hi=22001, step=500)), key=lambda x: at_rounds(make(x)[::3], 4))
    print(f"{n} | {best[0]:.3f} | {exp(best[0]) / best[1]:.2f} | {show(make(best))}")

print("larger groups (estimate): T of N, f | groups, holders | pieces | attempts | mean kB at 4 rounds | bits lost | rival's key | its kB (shaped)")
for t, n, f, groups, k, work, out, key in ((4, 4, 1, 2, 2, 4, 0, 2), (9, 9, 2, 3, 3, 9, 0, 3), (16, 16, 3, 4, 4, 16, 0, 4), (17, 25, 2, 3, 3, 9, 2, 4), (4, 5, 1, 3, 2, 4, 0, 3),
                                           (5, 5, 2, 10, 3, 5, 0, 5), (7, 7, 2, 5, 3, 7, 0, 3), (17, 25, 2, 5, 3, 17, 0, 4)):
    for dist, name in ((None, "stock"), (GAUSS, "Gaussian")):
        a, engine = work / t, (133 + 9 * groups + 10) / 8000 + 0.008
        up = (a * (1.92 / k + engine), a * (3.68 / k + 0.032 * (work - 1)), a * (0.064 + 0.048 + 0.080 * (work - 1)) + (1 - a) * 0.048 * work)
        x = joint(bound(dist, out, 12 if out else groups, 8000, part=2)[0], groups, groups, up, 1024)
        rival = lambda kind: f"{at_rounds(turns(kind, f + 1, key, t)[1], 4):.1f}"
        print(f"{t} of {n}, {f} | {groups}, {k} | {name} | {1 / (x[5] * x[6]):.1f} | {at_rounds(x[7], 4):.1f} | {best_order(x[2], x[3], groups)[1]:.1f} | "
              f"{f + 1} of {key} | {rival(name)}" + (f" ({rival('shaped')})" if dist is None else ""))
assert clip(B * 1.03, level, 3) > 4 * clip(B, level, 3)
print(f"control seen: a pad 3% wider at the same level raises the clip from {clip(B, level, 3):.2f} to {clip(B * 1.03, level, 3):.1f} nats")
