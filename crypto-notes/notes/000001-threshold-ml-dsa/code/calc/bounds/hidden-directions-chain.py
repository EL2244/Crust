"""A second sampler for section 3 of proofs/lower-bounds/hidden-directions.md, and three estimates beside its table of thresholds.

Run:  python3 hidden-directions-chain.py            reads _hidden-directions-chain.txt and repeats a slice of it
      python3 hidden-directions-chain.py --write    all runs, about three core-hours

The notation, the tables and the formulas for thresholds are those of hidden-directions-read.py, and only the sampler is new (_overlap_chain.py).
1. Copies tilted by exp(tilt sum(rho_c)) give the means again, over pairs whose overlap H at each root is at most 2. Errors come from four runs.
2. Pairs of key parts that are both long at one root form a second mode. Copies held at a grid of overlaps H at root 0 give the
   share of E[G(rho_c1) ... G(rho_ck)] that lies at H > 2. Times 128 roots, it raises the term k of the bound. Pairs that are long at two roots are left out,
   and at k = 3 the share is read on positive cosines alone, which may put it off by a factor of 2.
3. All orders at one level, if the squared ratios of signal to noise add: the sum of Q signal(s, l) over even s, plus the square of the sum over odd s.
   The tensors are summed once, or each of 2^7 steps passes over the responses. The quantum form of Hastings, if a level costs the fourth root of its size,
   in the same two layouts. Both are rough: neither the sum nor the constant of the quantum form is derived.
"""
import json
import sys
from importlib.util import module_from_spec, spec_from_file_location
from math import log, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.special import gammaln, logsumexp

from _overlap_chain import passes, run, unbias

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("read", HERE / "hidden-directions-read.py")
read = sys.modules["read"] = module_from_spec(spec)
spec.loader.exec_module(read)
DATA, D0, LN2, JS, SEEDS, check = HERE / "_hidden-directions-chain.txt", read.D0, read.LN2, sorted(read.JS), range(4), read.check
HELD = [(k, j, False) for k in (32, 16) for j in (11, 10, 9, 8)] + [(k, j, True) for k in sorted(read.RUNS, reverse=True) for j in (14, 11)]


def tilted(k, seed, sweeps, flat=False):
    """Rows (rho_c1, ..., rho_ck, rho, log weight) as in hidden-directions-read.py, on the side where the sum of the cosines is positive."""
    a = 32 * (k + 1) / D0
    top = 32 / sqrt(a / (1 + a))
    tilt = np.linspace(0, top, int(top * sqrt(k * (k + 1) / D0)) + 3)
    out, swaps = run(k, tilt, 0 * tilt, 0 * tilt, np.zeros(0), 1.0 if flat else read.RATIO, not flat, flat, 1000 * k + seed, 400, sweeps)
    assert swaps > 0.2
    rows = out.reshape(-1, k + 2)
    rows[:, -1] = unbias(np.outer(rows[:, :k].sum(1), tilt))
    rows = rows[rows[:, :k].sum(1) > 0]
    rows[:, -1] -= logsumexp(rows[:, -1])
    return rows


def products(job):
    k, seed, a2 = job
    rows = tilted(k, seed, 3000)
    return {"k": k, "seed": seed, "ln": [round(read.ln_products(rows, a), 6) for a in a2]}


def held(k, lng, checked, seed, top, burn, sweeps, flat=False):
    """log2 of the share of the mean at H > 2, and of the share in each step of H from 1 on."""
    centre = [0.0]
    while centre[-1] < top:
        centre.append(centre[-1] + 0.16 * (1 + centre[-1] / 5))
    centre = np.array(centre)
    stiff = (0.16 * (1 + centre / 5)) ** -2
    out, swaps = run(k, 0 * centre, stiff, centre, lng, read.RATIO, checked, flat, seed, burn, sweeps)
    h = out[:, :, -1].ravel()
    weight = unbias(-stiff * (h[:, None] - centre) ** 2 / 2)
    part = lambda keep: round(logsumexp(weight[keep]) / LN2, 3) if keep.any() else None
    return part(h > 2), part(h <= 2), [part((h > a) & (h <= a + 1)) for a in range(1, int(h.max()) + 1)], round(swaps, 2)


def heavy(job):
    k, j, checked, seed, a2 = job
    r = np.linspace(0, 1, 4001)
    r[0] = 1e-6
    a2 = np.where(np.arange(len(a2)) % 2, 0, a2) if k == 1 else a2  # odd orders of one response cancel between u' and -u'
    lng = (2 * j - 1) * np.log(r) + np.log(np.polynomial.polynomial.polyval(r, a2[2 * j - 1:]))
    above, below, steps, swaps = held(k, lng, checked, 100000 * k + 1000 * j + 10 * checked + seed, 9 if checked else 22, 1000, 2500)
    return {"k": k, "j": j, "checked": checked, "seed": seed, "above": above, "below": below, "steps": steps, "swaps": swaps}


def one(seed):
    return tilted(1, seed, 12000)


def control(name):
    if name == "sphere":
        return tilted(4, 0, 1500, True)
    if name == "held":
        return held(1, np.zeros(0), False, 0, 3, 300, 1500, True)[0]
    if name == "check":
        rng, v = np.random.default_rng(6), np.array([read.RATIO, 1.0])
        a = rng.chisquare(read.COORDS, (40000, 128, 2))
        h = a @ v / (read.COORDS @ v)
        soft = lambda scale: np.mean([np.exp(passes(x.sum(), (x * x).sum(), scale * y.sum())) for x, y in zip(h, a)])
        return (h.mean(1) + 64 / 49 * h.std(1) <= 1.44).mean(), soft(1), soft(0.99)
    rng, n, t = np.random.default_rng(5), 100000, 14.0  # draws with root 0 tilted by exp(t <u, u'>_0), in closed form
    w = np.repeat([read.RATIO, 1.0], read.COORDS) / (read.COORDS @ [read.RATIO, 1.0])
    u = rng.standard_normal((n, 22)) / np.sqrt(1 - (t * w) ** 2)
    v = t * w * u + rng.standard_normal((n, 22))
    rest = [w[0] * rng.chisquare(1270, n) + w[-1] * rng.chisquare(1524, n) for _ in range(2)]
    h = 128 * (u * v) @ w / np.sqrt((rest[0] + (u * u) @ w) * (rest[1] + (v * v) @ w))
    return log2((np.exp(-t * (u * v) @ w) * (h > 2)).mean() / np.sqrt(1 - (t * w) ** 2).prod())


def least(job):
    """log2 of the least Q within the work: one order with its tensor summed once, all orders, and the quantum form of one order.
    An order counts if Q^2 mu_s >= 2^8 or, in the relaxed form that subtracts the terms of a response with itself, if Q^3 mu_s^2 R >= 2^8."""
    normal, work, relaxed = job
    q, best = np.arange(20, 110, 0.025), [np.inf] * 3
    for l in range(1, 120):
        total, through = np.zeros((2, 2, len(q))), [7 + q + read.size(l + 1) / part <= work for part in (1, 4)]
        for s in range(2, min(2 * l + 2, 30)):
            a, b, mu = s // 2, s - s // 2, log2(normal[s])
            counts = (2 * q + mu >= 8) | relaxed & (3 * q + 2 * mu + (read.choose(l, a) + b * log(D0) - gammaln(b + 1)) / LN2 >= 8)
            f, summed = 2.0 ** (q + read.signal(normal[s], s, l)) * counts, q + read.size(s) <= work
            total[:, s % 2] += f * (summed & (read.applied(s, l) <= work)), f * through[0]
            for i, fits in ((0, summed & (read.applied(s, l) <= work)), (2, through[1] | summed & (7 + read.size(l) / 4 + read.size(s) <= work))):
                best[i] = min(best[i], q[fits & (f >= 1)].min(initial=np.inf))
        best[1] = min(best[1], q[(total[:, 0] + total[:, 1] ** 2 >= 1).any(0)].min(initial=np.inf))
    return best


if __name__ == "__main__":
    with Pool() as pool:
        singles, controls = pool.map_async(one, SEEDS, chunksize=1), pool.map_async(control, ("sphere", "held", "direct", "check"), chunksize=1)
        made = dict(zip(read.JS, pool.map(read.table, read.JS, chunksize=1)))
        a2 = {(t, j): read.squares(made[j][read.longest(t)], j) for t in (9, 13, 17) for j in JS}
        at17 = [a2[17, j] for j in JS]
        if "--write" in sys.argv:
            lines = pool.map(heavy, [(k, j, c, seed, a2[17, j]) for k, j, c in HELD for seed in range(2)], chunksize=1)
            lines += pool.map(products, [(k, seed, at17) for k in sorted(read.RUNS, reverse=True) if k > 1 for seed in SEEDS], chunksize=1)
            DATA.write_text("# python3 hidden-directions-chain.py --write\n" + "".join(json.dumps(x) + "\n" for x in lines))
        again = pool.map_async(products, [(2, 0, at17), (4, 1, at17)], chunksize=1), pool.map_async(heavy, [(8, 14, True, 0, a2[17, 14])])
        singles, controls, again = singles.get(), controls.get(), again[0].get() + again[1].get()
        rows = np.concatenate(singles)
        rows[:, -1] -= log(len(singles))
        forms = [(relaxed, work) for relaxed in (False, True) for work in (128, 192)]
        normal = {x: read.mus(rows, a)[1] for x, a in a2.items()}
        cell = dict(zip(a2, np.reshape(pool.map(least, [(normal[x], work, relaxed) for x in a2 for relaxed, work in forms]), (-1, 2, 2, 3)).swapaxes(2, 3).reshape(-1, 12)))
    data = [json.loads(line) for line in DATA.read_text().splitlines()[1:]]
    figures = lambda x: np.array(x["ln"] if "ln" in x else [x["above"], x["below"], *x["steps"][:4]])
    same = lambda x, y: all(x.get(name) == y.get(name) for name in ("k", "j", "checked", "seed")) and np.abs(figures(x) - figures(y)).max() < 0.002
    check("three stored runs repeat", all(any(same(x, y) for y in data) for x in again))

    stored = {}
    for line in (HERE / "hidden-directions-read.out").read_text().splitlines():
        x = [part.split() for part in line.split("|")]
        if len(x) > 4 and x[0][0].isdigit():
            names = ("accepts", "matrix", "three", "twice", "low", "high", "d16", "d32", "one")
            stored[int(x[0][0]), int(x[0][1])] = dict(zip(names, map(float, sum(x[2:], []))))
    print("1. T = 17, log2 of a number of responses by the chain, with its error, and by importance sampling")
    print("    j | matrix | order 3 | bound, D = 16 | bound, D = 32 | log2 advantage of a sum over single accepts")
    gaps, kept = [], {}
    for i, j in enumerate(JS):
        each = []
        for seed in SEEDS:
            direct = read.mus(singles[seed], a2[17, j])[0]
            per = {1: read.ln_products(singles[seed], a2[17, j])} | {x["k"]: x["ln"][i] for x in data if "ln" in x and x["seed"] == seed}
            kept[j, seed] = terms = {k: (per[k] - gammaln(k + 1)) / k for k in sorted(per)}
            each.append([-read.signal(direct[2], 2, 1), -read.signal(direct[3], 3, 1), read.bound(terms, 16), read.bound(terms, 32),
                         min(0, (stored[17, j]["accepts"] + per[1] / LN2 - log2(2 * pi)) / 2)])
        mean, error = np.mean(each, axis=0), np.std(each, axis=0, ddof=1) / 2
        other = [stored[17, j][name] for name in ("matrix", "three", "d16", "d32", "one")]
        gaps.append(mean - other)
        print(f"   {j:2d} | " + " | ".join(f"{m:.2f} +- {e:.2f}, {o:.1f}" for m, e, o in zip(mean, error, other)))
    gaps = np.abs(gaps)
    print("   largest gaps, with the rounding of the stored figures: " + ", ".join(f"{g:.2f}" for g in gaps.max(0)))
    check("both samplers agree within 0.1 bit in all cells", gaps.max() < 0.1)
    grid = np.linspace(-1, 1, 80001)[1:-1]
    sphere = lambda d: (d - 3) / 2 * np.log1p(-grid * grid) - logsumexp((d - 3) / 2 * np.log1p(-grid * grid))
    off = []
    for j in (7, 11):
        g = np.polynomial.polynomial.polyval(grid, a2[17, j])
        off.append([abs(read.ln_products(controls[0], a2[17, j]) - logsumexp(4 * np.log(np.abs(g) + 1e-300) + sphere(d))) / 4 / LN2 for d in (D0, D0 // 2)])
    check("control: on a flat spectrum the chain returns the integral on the sphere within 0.05 bit, and not that in half the dimension", all(a < 0.05 and b > 3 for a, b in off))

    print("\n2. Pairs that are long at one root, with the filter: log2 of 128 times their share over the rest, two runs | bits that the term k loses | where their weight peaks")
    lost = {}
    for k, j, checked in sorted(HELD, key=lambda x: (not x[2], x[1], x[0])):
        runs = [x for x in data if "above" in x and (x["k"], x["j"], x["checked"]) == (k, j, checked)]
        odds = [7 + x["above"] - x["below"] for x in runs]
        lost[k, j, checked] = np.logaddexp2(0, np.mean(odds)) / k
        steps = np.array([v if v is not None else -np.inf for v in runs[0]["steps"]])
        peak = f"H near {2.5 + steps[1:].argmax()}" if steps[1:].argmax() else "none past H = 2"
        print(f"   {'with' if checked else 'without'} the key check, j = {j:2d}, k = {k:2d}: " + ", ".join(f"{v:.1f}" for v in odds) + f" | {lost[k, j, checked]:.2f} | {peak}")
    for j in (11, 14):
        both = [[read.bound({k: v + more * lost[k, j, True] * LN2 for k, v in kept[j, seed].items()}, top) for seed in SEEDS] for top in (16, 32) for more in (0, 1)]
        lost[j] = np.mean(both, axis=1)
        print(f"   j = {j}, with the key check, the bound at D = 16 and 32 without and with these pairs: " + "{:.2f}, {:.2f}; {:.2f}, {:.2f}".format(*lost[j]))
    check("with the key check they move no bound at j = 11 and 14 by 0.05 bit", all(lost[j][0] - lost[j][1] < 0.05 > lost[j][2] - lost[j][3] for j in (11, 14)))
    check("without it the terms k = 16 and 32 lose under 0.15 bit up to j = 9, and over 0.2 and 1 bit from j = 10 on",
          all(lost[k, j, False] < 0.15 if j < 10 else lost[k, j, False] > (0.2 if k == 16 else 1) for k in (16, 32) for j in (8, 9, 10, 11)))
    print(f"   control, no table and flat challenges: log2 Pr[H > 2] is {controls[1]:.1f} by held copies and {controls[2]:.1f} by direct draws")
    print("   control, the share of 40,000 key parts that pass the check: {:.3f}; the mean of the chain's weight: {:.3f}, and {:.3f} at lengths 1% short".format(*controls[3]))
    check("control: the chain's weight returns the share that passes the key check within 0.005, and not at lengths 1% short", abs(controls[3][0] - controls[3][1]) < 0.005 < abs(controls[3][0] - controls[3][2]))
    check("control: held copies return the tail of H within 0.3 bit", abs(controls[1] - controls[2]) < 0.3)

    print("\n3. T, j | accepts | one order, work 2^128, 2^192 | all orders | the quantum form; with Q^2 mu_s >= 2^8, then in the relaxed form")
    accepts = {(t, j): 64 + (t - 1) * log2(made[j][read.longest(t)]["M"]) for t, j in cell}
    for t in (17, 13, 9):
        for j in JS:
            print(f"   {t:2d} {j:2d} | {accepts[t, j]:.1f} | " + " | ".join(f"{cell[t, j][i]:5.1f} {cell[t, j][i + 1]:5.1f}" for i in range(0, 12, 2)))
    first = lambda t, i, q: min((j for j in JS if cell[t, j][i] > (q or accepts[t, j])), default=15)
    print("   first table that is not read, in the order of the columns:")
    for t, q in ((17, 40), (17, 64), (13, 64), (9, 64), (17, 0), (13, 0), (9, 0)):
        print(f"   T = {t}, {'2^' + str(q) + ' responses' if q else 'all accepts'}: " + "; ".join(str(first(t, i, q)) for i in range(12)))
    check("one order returns the stored rows within 0.15 bit", all(c[i] == stored[x][name] or abs(c[i] - stored[x][name]) < 0.15 for x, c in cell.items() for i, name in enumerate(("low", "high"))))
    gain = [[c[i] - c[i + 2] for c in cell.values() for i in pair if c[i] < np.inf] for pair in ((0, 1), (6, 7))]
    print("   all orders need fewer bits than the best one by up to " + " and ".join(f"{max(g):.1f}" for g in gain) + " under the two conditions")
    check("all orders gain under a bit", all(-0.03 <= min(g) and max(g) < 1 for g in gain))
    places = ((17, 64), (13, 64), (9, 64), (17, 0), (13, 0), (9, 0))
    check("the quantum form reads one or two tables more from 2^64 responses and from all accepts", all(1 <= first(t, i + 4, q) - first(t, i, q) <= 2 for i in (0, 1, 6, 7) for t, q in places))
    check("at work 2^192 it leaves j = 10 from 2^64 responses, and j = 12, 11 and 10 or 11 from all accepts", [[first(t, i, q) for t, q in places] for i in (5, 11)] == [[10, 10, 10, 12, 11, 10], [10, 10, 10, 12, 11, 11]])
    sys.exit(1 if read.failed else 0)
