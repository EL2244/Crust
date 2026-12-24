"""The ramp keys of proofs/pingo-helpers-ahead.md (sections 1 and 6): sizes of groups, what Sample reads for their noises, the width of the whole key, and rows with no recentring.

Run: python3 helpers_ahead_keys.py   (about six minutes on four cores)

Variances are in units of a hard key's, 7.2^2 and 1.475^2. One piece is hidden, so the precisions of a piece and of all estimates sum to 1, or to 100/101 beside a
centre. All groups of one size take one variance, the same in both parts, and a noise is one draw of Sample. The variance of a rest is that of ../atlas/_rests.py. It is convex in the weights and the shares of the precision
together, so a search that sets them in turns finds its least value on each list of sizes. The least value is flat, and several splits come close to it.
Section 2 continues Ladder of specs/rime.md, section 9, past the 12 levels at which ../rime/sampler.py and the price in proofs/rime.md, Appendix C, end. It counts bits and prices no draw there.
Section 3 adds 49 times the variance of the sum of all pieces, or of the noises of the centre, to the variances that the format meets, as _helped_model.py does, and keeps
the second total within 18,000 to 28,000, where hints are measured. Rows are fitted by _wider_check.py and priced by helpers_ahead_costs.py, with the factor 1.01 on each rest.
The challenge times the key is taken as normal and independent of the nonces, which is rough at 9 of 25, where it adds half to their variances.
Controls: a piece of half the best variance lengthens the rest, the ladder of sampler.py refuses a variance past its range, and the starred rows miss Table 1 once the whole key counts.
"""
import re
from multiprocessing import Pool

import _shared_keys as base
import _wider_check as model
from _helped_model import passing
from _wider_check import *

HERE, RHO, STEPS, sampler, failed = Path(__file__).absolute().parent, (7.2**2, 1.475**2), 2**20, rime("sampler"), []
COSTS = {"__name__": "head"}
exec((HERE / "helpers_ahead_costs.py").read_text().split('print("1. The model')[0], COSTS)
TABLE = {(int(t) - 1, int(n)): (float(v), float(x)) for t, n, v, x in re.findall(r"^ramp (\d+) of (\d+) \| (\S+) \|.*\| (\S+) \| \S+ \| \S+$", (HERE / "helpers_ahead_costs.out").read_text(), re.M)}
RANGE, STARRED, PIECES = 496 * 4**12 * 100 // (RHO[0] * STEPS) / 100, ((6, 19), (8, 17)), [1.5 * 2**(j / 4) for j in range(14)]
need = lambda ok, what: failed.extend([] if ok else [what])


def split(f, n, sizes, boxes=None, budget=1.0, tolerance=1e-10, moved=1.0):
    """(least variance of a rest, variances of a piece and of the noise of each size) for f + 1 signers of n. boxes: the least and the largest value of each variance."""
    t, g = f + 1, n - f
    away = np.arange(max(0, g - t), min(n - t, g - 1) + 1)  # holders of a piece that do not sign
    count, part = np.array([comb(n - t, j) * comb(f, g - 1 - j) for j in away], float), 1 / (g - away)
    kinds = [(k, s, i) for k, s in enumerate(sizes) for i in range(s) if comb(f, i) * comb(n - t, s - 1 - i)]  # i other signers in a group
    held = np.array([[comb(g - 1 - j, i) * comb(j, s - 1 - i) for j in away] for _, s, i in kinds], float)
    groups, kind = np.array([comb(f, i) * comb(n - t, s - 1 - i) for _, s, i in kinds], float), np.array([k for k, *_ in kinds])
    cost = np.array([1] + [comb(g, s) for s in sizes], float)  # a variance is this count over its share of the precision
    low, high = (cost / np.array(x) for x in list(zip(*boxes))[::-1]) if boxes else (0 * cost, 0 * cost + np.inf)
    if low.sum() > budget:
        return None

    def shares(a):
        ends = np.sort(np.concatenate([low / a, high / a, [budget / a.min()]]))
        sums = np.clip(ends[:, None] * a, low, high).sum(axis=1)
        return np.clip(np.interp(budget, sums[ends < np.inf], ends[ends < np.inf]) * a, low, high)
    p, value = shares(np.ones(len(cost))), np.inf
    for _ in range(20000):
        w = cost / np.maximum(p, 1e-30)
        rows = np.vstack([(held * np.sqrt(count * w[0])).T, np.diag(np.sqrt(groups * w[1:][kind]))])
        norm = np.linalg.norm(rows, axis=0)
        beta = np.linalg.lstsq(rows / norm, np.concatenate([part * np.sqrt(count * w[0]), 0 * groups]), rcond=None)[0] / norm
        a = np.sqrt(cost * np.concatenate([[count @ (part - beta @ held)**2], np.bincount(kind, groups * beta**2, len(sizes))])) + 1e-30
        p, last = shares(a), value
        value = (a * a / np.maximum(p, 1e-30)).sum()
        if last - value < tolerance * value:
            break
    if moved != 1:  # a control: the share of the piece moves, and the weights follow
        return split(f, n, sizes, [(moved / p[0],) * 2] + [(1e-9, np.inf)] * len(sizes), budget, tolerance)
    return value, cost / np.maximum(p, 1e-30)


def fair(top):
    """The fair bits of one value, by Ladder with no bound on its levels."""
    m = [min(k for k in range(4, 15) if top >= sampler.THETA[k - 4] * (4**l + 2)) for l in range(next(j for j in range(40) if top <= 496 * 4**j))]
    return sum(m) + m[0] % 2


read = lambda w: 2289 + 20 * fair(ceil(w * RHO[0] * STEPS)) + 24 * fair(ceil(w * RHO[1] * STEPS))  # bits of a string, proofs/rime.md, Appendix C


def lists(g, spans, budget, s=1, used=0.0):
    """All lists of sizes with one span for the noise of each, whose least shares fit the budget."""
    if s == g:
        yield []
        return
    yield from lists(g, spans, budget, s + 1, used)
    for span in spans:
        if used + comb(g, s) / span[1] < budget:
            yield from ([(s, span)] + x for x in lists(g, spans, budget, s + 1, used + comb(g, s) / span[1]))


def boxed(job):
    f, n, budget, top, chosen = job
    found = split(f, n, [s for s, _ in chosen], [(1, top)] + [span for _, span in chosen], budget, 1e-8)
    return found and (*found, [s for s, _ in chosen])


def search(pool, f, n, budget, spans, most=99):
    jobs = [(f, n, budget, spans[0][1], x) for x in lists(n - f, spans, budget) if 0 < len(x) <= most]
    return min((x for x in pool.map(boxed, jobs, 40) if x), key=lambda x: x[0]), len(jobs)


def wide_grid(whole):
    """The grid of _wider_check.py, continued to narrower nonces, with the variances 'whole' in the format."""
    def grid(active, rests, variance, key, rounding, slack, centred, step=1):
        return [(got[0], passing(a, b, whole), a, b) for a in range(60000, 145001, 2500 // step) for b in range(12000, 28001, 250 // step) if 18000**2 <= b * b + 49 * whole[1] <= 28000**2
                for got in [pad_at(active, rests, variance, key, a, b, rounding, slack)] if got]
    return grid


def refit(job):
    """(variance of a rest, width of what the challenge multiplies, the row by the rule of Table 1 or None, the fewest attempts over widths with their B, the same with B at most 0.17)."""
    f, n, piece = job
    t, g, rests = f + 1, n - f, n * comb(n - 1, f)
    v = 1.01 * split(f, n, range(1, g), piece and [(piece, piece)] + [(1e-9, np.inf)] * (g - 1), tolerance=1e-9)[0]
    whole = [comb(n, f) * piece * x if piece else n * (101 * x + 4) / g for x in RHO]
    model.grid, design = wide_grid(whole), Design(2 * f + 1, f, t, load=1, gates=False, kappas=1)
    rows = np.array([x for x in model.grid(t, rests, v, GAUSS, cell(10)[1], design.slack, False, 2) if x[1] > 0 and x[0] < 0.3])
    if not len(rows):
        return v, sqrt(whole[0] / RHO[0]), None, None, None
    nodes = np.linspace(0.1, 0.3, 11)
    tries = np.exp(rows[:, 0] * np.interp(rows[:, 0], nodes, [level(t, f, b, MASS) / b for b in nodes])) / -expm1(-WINDOW) / rows[:, 1]
    least = lambda keep: (tries[keep].min(), rows[keep][tries[keep].argmin()]) if keep.any() else None
    try:
        r = fit_row(design, rests, v, GAUSS, cells=(10,))
        r["five"] = at_rounds(r["points"], 5)
    except ValueError:  # no widths at which the format passes 0.3
        r = None
    return v, sqrt(whole[0] / RHO[0]), r and r["five"] and r, least(rows[:, 0] > 0), least(rows[:, 0] <= 0.17)


def eight(f, n, r):
    x = COSTS["best"](COSTS["plans"](f, r, 4000, "plain", turn=f / (n - f - 1)), 8)
    return f"{x[1]:.0f}; {x[2]:.0f}"


if __name__ == "__main__":
    pool = Pool(4)
    print(f"1. Row | least variance of a rest; times 1.01; Table 1 | the best single size; it adds | variance of a piece; width of the whole key | all draws within the {RANGE:.0f} units of Sample: sizes; it adds")
    for (f, n), (printed, _) in TABLE.items():
        (v, w), budget = split(f, n, range(1, n - f), tolerance=1e-13), (100 / 101 if (f, n) in STARRED else 1)
        one, s = min((split(f, n, [s])[0], s) for s in range(1, n - f))
        (inside, _, sizes), _ = search(pool, f, n, budget, [(1e-9, RANGE)])
        print(f"   {f + 1} of {n} | {v:.4f}; {1.01 * v:.3f}; {printed} | {s}; {100 * (one / v - 1):.1f}% | {w[0] / budget:.1f}; {sqrt(comb(n, f) * w[0] / budget):.0f} | {sizes}; {100 * (inside * budget / v - 1):.1f}%", flush=True)
        need(abs(v / rest(f + 1, f + 1, n, f, range(1, n - f)) - 1) < 1e-4 and abs(1.01 * v - printed) < 6e-4, f"the least rest at {f + 1} of {n}")
        need(("ramp", n, f, f + 1) not in {(r[0], *r[2:5]) for r in base.ROWS} or 0 <= float(base.rest_variance(n, f + 1)[0] / base.RHO[0]) / one - 1 < 1e-3, f"the base's key at {f + 1} of {n}")
        need(split(f, n, range(1, n - f), moved=0.5)[0] > 1.001 * v, f"the control on shares at {f + 1} of {n}")
    need(sum(("ramp", n, f, f + 1) in {(r[0], *r[2:5]) for r in base.ROWS} for f, n in TABLE) == 3, "the base's three keys")
    print("   the least values meet _rests.py, and the single sizes the base's three keys within 0.1%; control seen: a piece of half the variance lengthens each rest")

    f, n, budget = 6, 19, 100 / 101
    (least, noises), fits = split(f, n, range(1, n - f), budget=budget, tolerance=1e-13), [(w, read(w) <= 5440) for w in np.geomspace(1, 1e7, 40000)]
    ends = [1e-9] + [x[0] if x[1] else y[0] for x, y in zip(fits, fits[1:]) if x[1] != y[1]]
    spans = list(zip(ends[::2], ends[1::2]))
    print("2. 7 of 19 beside its centre | sizes | variances of a piece and of the noises | bits read | the rest; over the least")
    show = lambda what, x: print(f"   {what} | {x[2]} | " + ", ".join(f"{w:,.0f}" for w in x[1]) + " | " + ", ".join(f"{read(w):,}" for w in x[1]) + f" | {x[0]:.4f}; {100 * (x[0] / least - 1):.2f}%", flush=True)
    used = [s for s in range(1, n - f) if comb(n - f, s) / noises[s] > 1e-4]
    show("the least over all sizes, to three digits", (least, [float(f"{noises[s]:.3g}") for s in [0] + used], used))
    for most in (1, 2, 3):
        show(f"the best list of at most {most}", search(pool, f, n, budget, [(1e-9, 1e9)], most)[0])
    print("   a string of 5,440 bits holds the variances " + ", ".join(f"{max(a, 1):,.0f} to {b:,.0f}" for a, b in spans) + " and no larger one")
    x, count = search(pool, f, n, budget, spans)
    show(f"the best of all {count:,} lists within 5,440 bits", x)
    show(f"the best list within {RANGE:.0f} units", search(pool, f, n, budget, [(1e-9, RANGE)])[0])
    try:
        refused = not sampler.ladder(496 * 4**12 + 1, 1)
    except ValueError:
        refused = True
    need(all(fair(v) == sum(sampler.ladder(v, 1)) for v in map(int, np.geomspace(2**20, 496 * 4**12, 2000))) and refused and not fits[-1][1], "the ladder")
    print("   the count of fair bits meets sampler.py within its range; control seen: its ladder refuses the next variance")

    print("3. Row, variance of a piece | of a rest | width of what the challenge multiplies | by the rule of Table 1: deviations, B, level, chain, format passes, attempts, kB at five rounds in that rule"
          " | fewest attempts over widths, at B | the same with B at most 0.17")
    print("   none: no widths on the grid, by that rule with a format that passes 0.3, and else with B under 0.3")
    for f, n in STARRED + ((8, 25),):
        found = dict(zip([None] + PIECES, pool.map(refit, [(f, n, x) for x in [None] + PIECES], 1)))
        for piece, (v, width_, r, few, short) in found.items():
            print(f"   {f + 1} of {n}, " + (f"{piece:.2f}" if piece else "recentred") + f" | {v:.3f} | {width_:,.0f} | "
                  + (f"{r['first']:,}; {r['second']:,}, {r['b']:.4f}, {r['top']:.2f}, {r['n']}, {r['passes']:.3f}, {r['attempts']:.1f}, {r['five']:,.0f}" if r else "none")
                  + " | " + " | ".join(f"{x[0]:,.1f}, {x[1][0]:.3f}" if x else "none" for x in (few, short)))
        centred, bare = found.pop(None), min((x for x in found.values() if x[2]), key=lambda x: x[2]["five"])
        (few, piece), (short, _) = (min(((x[k], y) for y, x in found.items() if x[k]), key=lambda z: z[0][0]) for k in (3, 4))
        w, row = split(f, n, range(1, n - f), tolerance=1e-11)[1][0], centred[2]
        kept = passing(row["first"], row["second"], [comb(n, f) * w * x for x in RHO]) if n < 25 else z_rate(PS, sqrt(row["first"]**2 + 49 * comb(n, f) * PIECES[11] * RHO[0]))
        added = "; ".join(f"{4900 * comb(n, f) * piece * x / d**2:.1f}" for x, d in zip(RHO, few[1][2:]))
        chain_ = fast_chain(f + 1, f, short[1][0], level(f + 1, f, short[1][0], MASS), margin(short[1][0]))
        print("   no recentring, at the deviations of the recentred row: " + (f"the format passes {kept:.3f} for {row['passes']:.3f}, so attempts rise {row['passes'] / kept:.2f} times" if n < 25 else
              f"the bound on z alone passes {kept:.0e} on pieces of variance {PIECES[11]:.1f}"))
        print(f"   refitted for the fewest attempts: {few[0]:.1f} for {centred[3][0]:.1f}, {few[0] / centred[3][0]:.2f} times, on pieces of variance {piece:.2f}, where the key adds {added}% to the variances of the summed nonces;"
              f" with B at most 0.17: {short[0]:.1f}, on a chain of {chain_}")
        print(f"   refitted by the rule of Table 1: {bare[2]['attempts']:.1f} attempts for {row['attempts']:.1f}, {bare[2]['attempts'] / row['attempts']:.2f} times, and {bare[2]['five'] / row['five']:.2f} times the bytes at five rounds;"
              f" plain form at eight rounds, kB of a signer; a helper: {eight(f, n, bare[2])} for {eight(f, n, row)}", flush=True)
        if n < 25:
            need(abs(centred[2]["attempts"] / TABLE[f, n][1] - 1) < 0.01, f"the recentred row at {f + 1} of {n}")
            need(bare[2]["attempts"] / TABLE[f, n][1] > 1.03, f"the control on widths at {f + 1} of {n}")
    print("   the recentred rows return the attempts of Table 1 within 1%; control seen: not with the whole key in the format")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
