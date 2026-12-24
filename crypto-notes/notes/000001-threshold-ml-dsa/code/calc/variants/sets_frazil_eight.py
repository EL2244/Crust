"""Do tables of eight magnitudes make Frazil cheaper? A search over rows of constants (proofs/other-sets-frazil.md).

Run:  python3 sets_frazil_eight.py            (about two minutes on four cores; reads _sets_frazil_eight_44.txt, _87.txt and _65.txt)
      python3 sets_frazil_eight.py --search 44   writes _sets_frazil_eight_44.txt, and so for 87 and 65 (up to one core-hour each)

Section 1 prints what the short lift of the sign and a Pick over 32,768 offsets save, and the rounds of short circuits. Section 2 compares, for six settings of Table 3 of ideas/across/other-sets.md, the
column of Table 2 with the cheapest rows that one search finds on wide tables of 16 magnitudes and of 8. Loss, far end and prices are those of
sets_frazil_constants.py and sets_frazil_costs.py. A row must lose at most 0.96 bit at the higher advantage, as the columns of Table 2 do, keep
the far end under 2^-160 for an attempt, and pass 0.99 of stock keys. This bar is that of the base. The columns of Table 2 lie under it by 2 to 18 bits
on ML-DSA-44, 179 and 4 bits on ML-DSA-87 (three and two rounds) and over 200 bits on ML-DSA-65, so a row found here may owe its price to a nearer far end.
The search is a descent on a grid from several starts, so it shows no bound. It is looser than Table 2, alike for both sizes of table: each
setting takes a row of its own, k_1 and k_2 are real numbers, orders go up to 1,024, and the ring of the wide part may be w = -2 to 2 bits longer
than that of the narrow one (Table 2 has w = 0, the base w = 1). The narrow table has 32 magnitudes as in Table 2, or 16 or 8. The search reads
the tables at a small shift and at the largest one. Section 3 reads the printed rows at all shifts, with the error of the coin and on other keys.
The factor of Lemma A on Chernoff's bounds, under 1 + 2^-20 on this grid, is left out, and the search does not size the chains for the noise.
Section 5 takes a row near the cheapest points on ML-DSA-87 whose k_1 and k_2 are whole and fit the prime, tests it as a column for all sizes,
and prices the same tables on a ring with one more bit.
"""
import json
import os
import sys
from functools import lru_cache
from math import ceil, comb, exp, lcm, log, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from scipy.special import ndtri

import _sets_frazil_costs as costs
import _sets_frazil_math as sums
from _sets_frazil import FILTER, FIT, HOEFF, LEVELS, PRIME, ROW, SMOOTH, WIDTHS, forms, make
from _sets_frazil_costs import SETS, nonce_bits, parts, pick, rows, shape, widths
from _sets_frazil_math import both, coin, correlations, geometry, lost, mpf, psi, rows_table, xi
from _sets_profile import BY_SET
from _shallow import best as fewest_gates
from _shallow import options

sums.walk = lru_cache(None)(sums.walk)
costs.ring = lambda row: row["n"] + max(0, -row["w"]) + row["odd"]      # u lies in the longer ring; nothing moves at w >= 0
Q, CAP, AT = 8380417, 0.96, {3: 3.2, 2: 2.15}
data = lambda name: Path(__file__).resolve().parent / f"_sets_frazil_eight_{name}.txt"
ORDERS = (192, 256, 320, 384, 512, 640, 768, 1024)
lin = lambda a, b, h: [round(a + h * i, 3) for i in range(round((b - a) / h) + 1)]
geo = lambda a, b, r: [round(a * r ** i, 3) for i in range(int(log(b / a) / log(r)) + 1)]
# by bits of a magnitude: variances of the table, hidden variances and compared bits
VAR = {3: lin(1.2, 1.7, .025), 4: lin(1.5, 5, .1), 5: lin(3.5, 15, .25)}
HID = {3: geo(3, 90, 1.1), 4: geo(1.5, 16, 1.07), 5: lin(1.4, 2.4, .04)}
BITS = {3: range(26, 48), 4: range(30, 60), 5: range(46, 72)}
STEP, LEVEL, CELLS = geo(1200, 9000, 1.01), lin(8.8, 9.6, .04), {3: [(128, 0)], 2: [(G, p) for G in (16, 32) for p in (101, 151, 211)]}
SETTINGS = {"3 of 4, 1": (4, 1, 3, 2), "9 of 13, 4": (13, 4, 9, 5), "17 of 25, 8": (25, 8, 17, 9), "3 of 3, 1": (3, 1, 3, 1), "9 of 9, 4": (9, 4, 9, 1), "25 of 25, 12": (25, 12, 25, 1)}
# a kind: bits of a magnitude and index bits of the wide table, the same for the narrow one, and w
SIXTEEN = [(4, 3, 5, 4, w) for w in (-1, 0, 1)] + [(4, 3, 4, 3, w) for w in (0, 1, 2)]
EIGHT = [(3, i, 5, 4, w) for i in (2, 3) for w in (-2, -1, 0, 1)] + [(3, i, 4, 3, w) for i in (2, 3) for w in (-1, 0, 1)] + [(3, 3, 3, 3, w) for w in (0, 1, 2)]
LIBRARY = {}


def read(table):
    """For each number of compared bits: |E l - 1| and psi at each order, over the square of a shift of 2^-10 steps."""
    m, idx, v, s = table
    out = []
    for t in BITS[m]:
        tab = rows_table(t, str(v), m, idx, 1)
        if tab:
            off, at, _ = psi(tab, str(v), str(s), [mpf(2) ** -10], ORDERS, reach=int(16 * sqrt(v + s)) + 6, fine=4)[0]
            out.append([t, abs(off) * 2 ** 20] + [at[o] * 2 ** 20 for o in ORDERS])
    return table, np.array(out).reshape(-1, 2 + len(ORDERS))


def curve(table):
    if table not in LIBRARY:
        LIBRARY[table] = read(table)[1]
    return LIBRARY[table]


def reach(m, v, s, far):
    """How far the sum for psi runs, in steps, where far is the order times the shift. High orders draw weight beyond the end of a table."""
    return int(max(17 * sqrt(v + s), 2 ** m + far + sqrt(far * far + 280 * s))) + 6


@lru_cache(None)
def largest(table, t, o, shift):
    m, idx, v, s = table
    off, at, _ = psi(rows_table(t, str(v), m, idx, 1), str(v), str(s), [mpf(shift)], (o,), reach=reach(m, v, s, o * shift), fine=4)[0]
    return abs(off) / shift ** 2, {o: min(at[o] / shift ** 2, 1e140)}


@lru_cache(None)
def keys(name, seed):
    a, b = correlations(SETS[name], np.random.default_rng(seed), 24000)
    return a[:, 0], b[:, 0], (a[:, 1:] ** 2).sum(1), (a[:, 1:] * b[:, 1:]).sum(1), (b[:, 1:] ** 2).sum(1)


def gamma(name, rho, seed):
    a, b, aa, ab, bb = keys(name, seed)
    return a + rho * b, aa + 2 * rho * ab + rho * rho * bb


@lru_cache(None)
def caps(name, rho):
    """The least nu_0 over pairs of caps that pass 0.99 of the sample."""
    x, y = gamma(name, rho, 1)
    pairs = [(u, np.quantile(y[x <= u], 0.99 / a)) for a in (0.992, 0.994, 0.996, 0.998, 0.999, 1) for u in [np.quantile(x, a)]]
    return min((sqrt(SETS[name].TAU * u + 2 * sqrt(FILTER[name] * w)), float(u), float(w)) for u, w in pairs)


def build(name, form, n0, kind, v1, s1, v2, s2, d2, level, G, p):
    """The row on the least ring that keeps the far end, with the order and the fewest compared bits that keep the loss; and the least loss at any."""
    S, (m1, i1, m2, i2, w) = SETS[name], kind
    rho = 4.0 ** w * v2 / v1
    nu, c0, c1 = caps(name, rho)
    row = dict(row="found", set=name, form=form, w=w, rho=rho, weights=(1, rho), v=(v1, v2), var=(str(v1), str(v2)), s=(s1, s2), m=(m1, m2), idx=(i1, i2), odd=1, G=G,
               k0=4 if form == 3 else 1, level=level, nu=nu, caps=(c0, c1), **({"p": p} if form == 2 else {}))
    n = int(np.log2(20 * sqrt(v1) * nu))
    while True:
        row.update(n=n, k=d2 * 2 ** (n - w) / Q)
        try:
            g = geometry(S, row, n0, PRIME[name], FILTER[name], HOEFF[name])
        except AssertionError:      # hidden pieces outgrow their room on so long a circle
            return None, 2 ** n * 2.0 ** w / (v2 * d2) / 4.0 ** w
        if g["far"] > g["B"] ** 2 / 2 and g["wrap"] < -160:
            break
        n += 1
        if n > 22:
            return None, 99
    one, two = curve((m1, i1, v1, s1)), curve((m2, i2, v2, s2))
    if not len(one) or not len(two):
        return None, 99
    a, b, X = one[:, None] / g["d1"] ** 2, two[None, :] / d2 ** 2, S.ETA ** 2 * 256 * S.L
    bits, off = S.L * one[:, None, 0] + S.K * two[None, :, 0], 1.01 * nu * nu * np.maximum(a[..., 1], b[..., 1] / rho)

    def fewest(j, more):
        """xi() of _sets_frazil_math.py on all pairs of compared bits at once, with psi of each table raised by a factor."""
        o, x, y = ORDERS[j], more[0] * a[..., j + 2], more[1] * b[..., j + 2] / rho
        mean = S.TAU * np.maximum(y * c0, x * X + y * (c0 - X)) + (1.01 * o * off + nu * nu * np.maximum(x, y)) ** 2 + 1.03 * o * off * off
        loss = lost(g["p0"], g["lack"], 2.0 ** -43 + g["hid"], off, mean, o, LEVELS[name][1])
        i = np.unravel_index(np.where(loss <= CAP, bits + loss, 1e9 + loss).argmin(), loss.shape)
        return bits[i] if loss[i] <= CAP else 1e9, loss[i], j, i

    todo, least = [(*fewest(j, (1, 1)), 0) for j in range(len(ORDERS))], 1e99
    while todo:
        todo.sort()
        count, loss, j, i, tries = todo.pop(0)
        if count < 1e9:      # the same sum with each table read at the largest shift too; if it fails, the bits are chosen again
            o, t, read_, more = ORDERS[j], (int(one[i[0], 0]), int(two[i[1], 0])), [], []
            for table, bits_, d, small in (((m1, i1, v1, s1), t[0], g["d1"], one[i[0]]), ((m2, i2, v2, s2), t[1], d2, two[i[1]])):
                x, y = largest(table, bits_, o, round(S.BETA / d, 5))
                read_.append((max(x, small[1]) / d ** 2, {o: max(y[o], small[j + 2]) / d ** 2}))
                more.append(1.01 * max(1, y[o] / small[j + 2]))
            x, _, y = xi(S, row, read_, o)
            loss = lost(g["p0"], g["lack"], 2.0 ** -43 + g["hid"], x, y, o, LEVELS[name][1])
            if loss <= CAP:
                return dict(row, alpha=o, t=t), loss
            if tries < 2:
                todo.append((*fewest(j, more), tries + 1))
        least = min(least, loss)
    return dict(row, t=None), least


def room(name):
    """Widths at which the wide part keeps 0.98 of all responses and the narrow part 0.97."""
    S = SETS[name]
    return (S.G1 - S.BETA) / -ndtri((1 - 0.98 ** (1 / (256 * S.L))) / 2), float(np.interp(-0.97, [-x for x in FIT[name, 16]], WIDTHS[name]))


def axes(form, kind):
    return VAR[kind[0]], HID[kind[0]], VAR[kind[2]], HID[kind[2]], STEP, LEVEL, CELLS[form]


def price(name, form, st, kind, z):
    """kB sent at a point of the grid. A point with no row gets 1,000 or more, and more the further it is from one."""
    lists = axes(form, kind)
    if any(not 0 <= i < len(x) for i, x in zip(z, lists)):
        return 1e9
    *v, (G, p) = (x[i] for i, x in zip(z, lists))
    row, least = build(name, form, comb(st[0], st[1]), kind, *v, G, p)
    if row is None:
        return 1e6 * (1 + least)
    x = row["t"] and pick(rows([row], BY_SET[name], *st), AT[form])
    if x:
        return x["any"]
    _, _, d1, d2, _, test = shape(row, comb(st[0], st[1]), form == 2)
    got = widths(row, d1, d2, st[1], min(st[0], 2 * st[1] + 2), st[0], 14)
    return 1e3 * (1 + max(0, log(least / CAP)) + sum(max(0, 8 * log(a / b)) for a, b in zip(got, room(name))) + max(0, 4 * log(0.5 / test)))


unit = lambda i, d: [d * (j == i) for j in range(7)]
MOVES = [unit(i, d) for i in range(7) for d in (-1, 1, -3, 3)] + [[a + b for a, b in zip(unit(i, d), unit(j, e))] for i, j in ((0, 1), (0, 2), (1, 2), (1, 4), (2, 3), (2, 4), (3, 4), (4, 5)) for d in (-1, 1) for e in (-1, 1, -3, 3)]


def descend(name, form, st, kind, z, seen):
    def f(y):
        if y not in seen:
            seen[y] = price(name, form, st, kind, y)
        return seen[y]
    moved = True
    while moved:
        moved = False
        for move in MOVES:
            while f(y := tuple(a + b for a, b in zip(z, move))) < f(z) - 1e-3:
                z, moved = y, True
    return f(z), z


def starts(name, form, kind):
    """Three pairs of variances for the wide part. Each fills the room of both parts at panels of about 2f."""
    near, (wide, narrow), s2, out = lambda L, x: min(range(len(L)), key=lambda i: abs(L[i] - x)), room(name), {3: 30, 4: 2.2, 5: 1.64}[kind[2]], []
    for v1, s1 in ((1.3, 14), (1.4, 24), (1.4, 40)) if kind[0] == 3 else ((2, 5), (2.6, 2.8), (3.5, 2.1)):
        d1 = sqrt((wide ** 2 - 1.8 * SMOOTH[name][0]) / (v1 + 1.8 * s1))
        step = lambda v: sqrt((0.95 * narrow ** 2 - 1.8 * SMOOTH[name][1]) / (v + 1.8 * s2))
        v2 = min((v for v in VAR[kind[2]] if v <= {3: 1.4, 4: 3.6, 5: 11.5}[kind[2]]), key=lambda v: abs(v * step(v) * 2.0 ** kind[4] - v1 * d1))
        out.append(tuple(near(L, x) for L, x in zip(axes(form, kind), (v1, s1, v2, s2, step(v2), 9.12))) + (3 * (form == 2),))
    return out


def search(job):
    """Each setting descends from the three starts, and then from the best point that another setting reached."""
    name, form, kind = job
    seen = {label: {} for label in SETTINGS}
    best = {label: min(descend(name, form, st, kind, z, seen[label]) for z in starts(name, form, kind)) for label, st in SETTINGS.items()}
    for label, st in SETTINGS.items():
        z = min((y for other, (_, y) in best.items() if other != label), key=lambda y: price(name, form, st, kind, y))
        best[label] = min(best[label], descend(name, form, st, kind, z, seen[label]))
    return [dict(set=name, form=form, setting=label, kind=kind, kB=round(c, 3), points=len(seen[label]), at=[x[i] for i, x in zip(z, axes(form, kind))]) for label, (c, z) in best.items()]


if "--search" in sys.argv:
    name, kinds = int(sys.argv[-1]), SIXTEEN + EIGHT
    tables = sorted({(m, i, v, s) for k in kinds for m, i in (k[:2], k[2:4]) for v in VAR[m] for s in HID[m]})
    with Pool(len(os.sched_getaffinity(0))) as pool:
        LIBRARY.update(pool.map(read, tables, 8))
    keys(name, 1)
    with Pool(len(os.sched_getaffinity(0))) as pool, data(name).open("w") as out:
        print(f"python3 sets_frazil_eight.py --search {name}", file=out)
        for found in pool.imap(search, [(name, form, kind) for kind in kinds for form in (3, 2)]):
            print("\n".join(json.dumps(x) for x in found), file=out, flush=True)
    sys.exit()

bad = []


def check(text, holds):
    print(("ok   " if holds else "FAIL ") + text, flush=True)
    bad.extend([] if holds else [text])


TABLE3 = [(4, 1, 3, 2), (7, 2, 5, 3), (10, 3, 7, 4), (13, 4, 9, 5), (19, 6, 13, 7), (25, 8, 17, 9)] + [(2 * f + 1, f, 2 * f + 1, 1) for f in (1, 2, 4, 8, 12)]
column = lambda name, form, st, **new: pick(rows([dict(r, **new) for r in forms(name, form)], BY_SET[name], *st), AT[form])


def offsets(job):
    long, short = column(*job, rows=64), column(*job)
    return 1 - long["any"] / short["any"], 1 - long["down"] / short["down"], long["pick"] / short["pick"]


def again(x):
    """The stored point, priced again."""
    st, kind, (*v, (G, p)) = SETTINGS[x["setting"]], tuple(x["kind"]), x["at"]
    row = build(x["set"], x["form"], comb(st[0], st[1]), kind, *v, G, p)[0]
    return dict(x, row=row, got=pick(rows([row], BY_SET[x["set"]], *st), AT[x["form"]]))


def in_full(x, less=0):
    """The loss at all shifts with the error of the coin, the far end, and the share of other keys that pass."""
    row, st = dict(x["row"], t=(x["row"]["t"][0] - less, x["row"]["t"][1])), SETTINGS[x["setting"]]
    name, o = row["set"], row["alpha"]
    S = SETS[name]
    g = geometry(S, row, comb(st[0], st[1]), PRIME[name], FILTER[name], HOEFF[name])
    off, _, mean = xi(S, row, both(S, row, (o,), range(1, S.BETA + 1), reach=max(reach(m, v, s, o * S.BETA / d) for m, v, s, d in zip(row["m"], row["v"], row["s"], (g["d1"], g["d2"])))), o)
    a, b = gamma(name, row["rho"], 2)
    return lost(g["p0"], g["lack"], coin(g["L"], row["G"], row["k0"]) + g["hid"], off, mean, o, LEVELS[name][1]), g["wrap"], float(((a <= row["caps"][0]) & (b <= row["caps"][1])).mean())


[keys(name, seed) for name in SETS for seed in (1, 2)]
with Pool(4) as pool:
    print("1. The two changes and the longer Pick")
    for k in ((44, 3), (44, 2), (87, 3), (65, 3)):
        r = ROW[k]
        full = nonce_bits(r) + sum(c * m for c, _, m, _, _ in parts(r)) - 256      # the sign lifted in full, on integers, with u in a ring one bit shorter
        short = 1 + max(next(x[1] for x in fewest_gates(options("choice", m, t + i - m, m)) if x[0] == g) for (_, _, m, i, t), g in zip(parts(r), costs.gates(r, "short")[0]))
        print(f"   {r['row']}: the short lift of the sign saves {100 * (1 - nonce_bits(r) / full):.1f}% of a nonce; short circuits at the gates that the prices take need {short} rounds with the place for u")
    for name in (44, 87, 65):
        for form in (3, 2):
            got = np.array(pool.map(offsets, [(name, form, st) for st in TABLE3]))
            print(f"   ML-DSA-{name}, {form} rounds, over the settings of Table 3: 32,768 offsets save {100 * got[:, 0].min():.1f} to {100 * got[:, 0].max():.1f}% of bytes sent and {100 * got[:, 1].min():.1f} to {100 * got[:, 1].max():.1f}% of bytes received,"
                  f" at {got[:, 2].min():.1f} to {got[:, 2].max():.1f} times the work of Pick for a signature")

    print("\n2. kB sent; received at 3.2 and 2.15 rounds: the column of Table 2 | the cheapest row found with a wide table of 16 magnitudes | of 8, on one ring | of 8, at any w"
          " | bytes sent on 8 over those on 16, and over the column. In brackets: magnitudes of the narrow table, and w")
    stored = [json.loads(line) for name in (44, 87, 65) for line in data(name).read_text().splitlines()[1:]]
    groups, cells = (SIXTEEN, [k for k in EIGHT if k[4] == 0], EIGHT), [(name, form, label) for name in (44, 87, 65) for form in (3, 2) for label in SETTINGS]
    least = {(cell, i): min((x for x in stored if (x["set"], x["form"], x["setting"]) == cell and tuple(x["kind"]) in group), key=lambda x: x["kB"]) for cell in cells for i, group in enumerate(groups)}
    found = [k for k, x in least.items() if x["kB"] < 1e3]
    best = dict(zip(found, pool.map(again, [least[k] for k in found])))
    show = lambda x: "none" if x is None else "%.1f; %.0f (%d, %d)" % (x["got"]["any"], x["got"]["down"], 2 ** x["kind"][2], x["kind"][4])
    over = {}
    for cell in cells:
        c, (a, b, e) = column(cell[0], cell[1], SETTINGS[cell[2]]), (best.get((cell, i)) for i in range(3))
        low = e["got"]["any"]
        over[cell] = (a["got"]["any"] / c["any"], low / a["got"]["any"], low / c["any"], b["got"]["any"] / c["any"] if b else 99)
        print(f"   ML-DSA-{cell[0]}, {cell[1]} rounds, {cell[2]}: {c['any']:.1f}; {c['down']:.0f} | {show(a)} | {show(b)} | {show(e)} | {100 * (over[cell][1] - 1):+.1f}%, {100 * (over[cell][2] - 1):+.1f}%", flush=True)
    check(f"{len(stored)} descents on {sum(x['points'] for x in stored):,} points are stored, one for each kind, form and setting, of which {sum(x['kB'] >= 1e3 for x in stored)} found no row, and the cheapest points give their stored prices again",
          len(stored) == len(cells) * len(SIXTEEN + EIGHT) and all(abs(x["got"]["any"] - x["kB"]) < 2e-3 for x in best.values()))
    check("control: from starts that do not know Table 2, the search on 16 magnitudes reaches %.3f to %.3f of the bytes of its column" % (min(x[0] for x in over.values()), max(x[0] for x in over.values())), max(x[0] for x in over.values()) < 1.01)
    for name in (44, 87, 65):
        x = np.array([v for cell, v in over.items() if cell[0] == name])
        print(f"   ML-DSA-{name}: rows on 8 magnitudes send {100 * (x[:, 1].min() - 1):+.1f} to {100 * (x[:, 1].max() - 1):+.1f}% beside rows on 16 from the same search, and {100 * (x[:, 2].min() - 1):+.1f} to {100 * (x[:, 2].max() - 1):+.1f}% beside the column;"
              + (f" with one ring from {100 * (x[:, 3].min() - 1):+.1f}% up beside the column" if x[:, 3].min() < 99 else " with one ring no row was found"))
    for cell in ((87, 3, "3 of 3, 1"), (87, 3, "17 of 25, 8"), (65, 3, "9 of 9, 4"), (44, 3, "9 of 9, 4")):
        for i in (0, 2):
            r, g = best[cell, i]["row"], best[cell, i]["got"]
            print(f"   ML-DSA-{cell[0]}, {cell[2]}, {2 ** r['m'][0]} and {2 ** r['m'][1]} magnitudes: rings of {r['n'] + 1} and {r['n'] + 1 - r['w']} bits, v {r['v']}, s {r['s']}, t {r['t']}, order {r['alpha']}, {nonce_bits(r) / 1e3:.0f} kbit; {g['at'].split('; ')[0][11:]}")

    print("\n3. The printed rows in full: the largest loss in bits, the largest log2 of the far end, and the least share of 24,000 other keys that pass")
    whole = dict(zip(found, pool.map(in_full, [best[k] for k in found])))
    for name in (44, 87, 65):
        for tag, kinds in (("16", (0,)), ("8", (1, 2))):
            x = np.array([v for (cell, i), v in whole.items() if cell[0] == name and i in kinds])
            check(f"ML-DSA-{name}, {len(x)} rows on {tag} magnitudes: {x[:, 0].max():.2f}, {x[:, 1].max():.0f}, {x[:, 2].min():.3f}", x[:, 0].max() < 1 and x[:, 1].max() < -160 and x[:, 2].min() > 0.987)
    x = in_full(best[(87, 3, "3 of 4, 1"), 2], 6)[0]
    check(f"control: with six bits fewer in its wide table, the row on 8 magnitudes at 3 of 4 on ML-DSA-87 loses {x:.0f} bits", x > 5)

    print("\n4. A slice of the search again: ML-DSA-87, three rounds, 3 of 4")
    kind = tuple(best[(87, 3, "3 of 4, 1"), 2]["kind"])
    slice_ = lambda z: descend(87, 3, SETTINGS["3 of 4, 1"], kind, z, {})[0]
    x, y = min(slice_(z) for z in starts(87, 3, kind)), best[(87, 3, "3 of 4, 1"), 2]["kB"]
    check(f"the three starts of the cheapest kind on 8 magnitudes reach {x:.1f} kB, and the stored point {y:.1f}", -1e-3 < x - y < 0.01 * y)

print("\n5. A whole row on 8 and 16 magnitudes for ML-DSA-87 in three rounds: one ring of 16 bits, k = 60 and 24, v = 11/8 and 55/16, s = 24 and 2.25, t = 36 and 51, level 9.12 B, order 640")
S, (nu, c0, _) = SETS[87], caps(87, 2.5)
row = dict(make(87, 3, 15, 60, 24, "55/16", (24, 2.25), (36, 51), 128, 4, 9.12, 640, ceil(nu), ceil(2 * c0)), m=(3, 4), idx=(3, 3))
gs = [geometry(S, row, n0, PRIME[87], FILTER[87], HOEFF[87]) for n0 in (3, 715, 24310, 1081575, 5200300)]
g, o = gs[0], row["alpha"]
far = max(reach(m, v, s, o * S.BETA / d) for m, v, s, d in zip(row["m"], row["v"], row["s"], (g["d1"], g["d2"])))


def loss(r):
    off, _, mean = xi(S, r, both(S, r, (o,), range(1, S.BETA + 1), reach=far), o)
    return [off] + [max(lost(x["p0"], x["lack"], coin(x["L"], 128, 4) + x["hid"], off, mean, o, level) for x in gs) for level in LEVELS[87]]


(off, low, high), (a, b) = loss(row), gamma(87, 2.5, 2)
rate = float(((2 * a <= row["caps"][0]) & (4 * b <= row["caps"][1])).mean())
check(f"2 lcm(k_1, k_2) q divides P - 1; caps {row['caps'][0]:,} and {row['caps'][1]:,} give nu_0 = {row['nu']:,}, and {rate:.3f} of other keys pass", (PRIME[87] - 1) % (2 * lcm(60, 24) * Q) == 0 and rate > 0.987)
check(f"from 3 to 5,200,300 seeds: B {g['B']:.4f}, L {g['L']:.3f}, mean pass {g['mean']:.3f} to {gs[-1]['mean']:.3f}, |N - 1| under 2^{log2(off) + 0.05:.1f}, the far end under 2^{max(x['wrap'] for x in gs) + 0.5:.0f}, "
      f"{low:.2f} bit lost at 2^-192 and {high:.2f} at 2^-256; the factor of Lemma A is 1 + 2^{log2(sum(c * 4.01 * exp(-2 * pi * pi * v) for (c, *_), v in zip(parts(row), row['v']))):.0f}", high < CAP and max(x["wrap"] for x in gs) < -160)
check(f"control: with four bits fewer in the narrow table it loses {(x := loss(dict(row, t=(36, 47)))[2]):.1f} bits", x > 1)
text = (Path(__file__).resolve().parent / "moulin_cores_keys.py").read_text()
chain = {}
exec("from math import *\nchain = [1, 6]" + text.split("chain = [1, 6]")[1].split("worst, holds")[0], chain)
fits = [[chain["fit"](2 ** 16 * sqrt((s * d * d + v) / h)) for h in range(1, 25)] for s, d, v in zip(row["s"], (g["d1"], g["d2"]), SMOOTH[87])]
check(f"the chains for the noise of 1 to 24 honest members meet their conditions, with m <= {max(x[0] for x in fits[0])} and {max(x[0] for x in fits[1])}", all(x[4] for part in fits for x in part))
print(f"   a nonce has {nonce_bits(row) / 1e3:.0f} kbit, against {nonce_bits(ROW[87, 3]) / 1e3:.0f}. T of N, f: kB sent; received, attempts | the column of Table 2")
for st in TABLE3:
    x, y = pick(rows([row], BY_SET[87], *st), 3.2), column(87, 3, st)
    print(f"   {st[2]} of {st[0]}, {st[1]}: {x['any']:.1f}; {x['down']:.0f}, {x['a']:.2f} | {y['any']:.1f}; {y['down']:.0f}, {y['a']:.2f} | {100 * (x['any'] / y['any'] - 1):+.1f}%; {100 * (x['down'] / y['down'] - 1):+.1f}%")
wider = dict(make(87, 3, 16, 120, 48, "55/16", (24, 2.25), (36, 51), 128, 4, 9.12, 640, ceil(nu), ceil(2 * c0)), m=(3, 4), idx=(3, 3))
print("   the same tables on 17 bits, k = 120 and 48, with the far end under 2^%.0f: kB sent over the column " % (max(geometry(S, wider, n0, PRIME[87], FILTER[87], HOEFF[87])["wrap"] for n0 in (3, 5200300)) + 0.5)
      + ", ".join(f"{st[2]} of {st[0]} {100 * (pick(rows([wider], BY_SET[87], *st), 3.2)['any'] / column(87, 3, st)['any'] - 1):+.1f}%" for st in TABLE3))
sys.exit(1 if bad else 0)
