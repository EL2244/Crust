#!/usr/bin/env python3
"""How many replays of one party of Glaze's key generation bring the error on the hidden piece down to a named deviation (limit 2 of proofs/glaze-keygen.md).

Run: python3 randomness-glaze-keygen-replays.py   (needs numpy, scipy and numba; about six minutes on four cores, and 1 GB)
Party 0 is copied, the other honest parties are recordings, and T - 1 parties cheat. In each replay the cheaters deal other seeds for the sets whose other holders are corrupt.
The tests verdicts_of_* of code/experiments/attacks-glaze play this step on the crate. Here a rest is the sum of four parts: known and fixed, known and drawn again, hidden and fixed
(the hidden piece and the noises of honest groups), and the noise of party 0 alone, which is hidden and new each time. Draws are normal, and are taken at the roots.
The verdict is (K4) of specs/glaze-centred.md, section 3, the test that binds on its row 101, on the one set at which the cheaters aim. The other sets of the party are left out.
The kind of a set is its count of idle honest parties. Row 223 of specs/glaze-joined.md, section 2, gives variances only, and its own key check does not run.
"free" grants the cheaters a bar at which half of the replays fail, which no party has. "best of K" keeps the row's bar, and they take the best of K draws of their seeds in each replay.
"estimates" grants them the estimates of proofs/glaze.md for the live key, which the proof hands out.
The judge forms the Fisher information of a replay at the true hidden part, on a probit model, root by root. The rule is that n replays leave the inverse of the prior plus n times this
information. Part 1 tests the rule on a fit that the cheaters make from verdicts alone. Part 3 scales by it, with one number for each root, mostly far beyond the counts that run.
Its counts suffice for a fit that reaches the rule, and they are no lower bounds. At the row's bar the fit does not part from its control, so the counts there rest on the normal tail
of the model alone. Each kind runs on a draw of its own. The error is read on the second part, on row 223 without its first polynomial, which the check weighs little.
No key is recovered, and no goal is shown to give it. rho is the pair of key widths of a row, and l counts the polynomials of the first part.
"""
import importlib
import os
import sys
from itertools import combinations
from multiprocessing import RawArray, get_context
from pathlib import Path

os.environ["OPENBLAS_NUM_THREADS"] = "1"
import numpy as np
from scipy import optimize, stats

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
kc, keys, rows = map(importlib.import_module, ("_glaze_key_check", "_glaze_key_rows", "_glaze_rows"))

# A row, and the deviation of polynomial l of the nonce. B, level and chain of the second one are not used.
LINES = {"101": (rows.Row(rows.F65, rows.WIDE, 5, 7, 5, 115000, 20250, 910, 2000, 12, 10), 20250), "223": (rows.Row(rows.F87, (700, 450), 7, 10, 7, 97500, 23500, 1, 0, 0, 11), 50000)}
MOST, PART = 2 ** 15, 256
KEPT = np.frombuffer(RawArray("f", MOST * 15 * 256), np.float32)      # what was drawn again, for all workers


class Kind:
    """The variances of the four parts of the rest of party 0, in units of rho^2. These honest parties are idle, beside the cheaters who leave the most to draw again."""

    def __init__(k, name, idle, estimates=False):
        row, dev0 = LINES[name]
        n, m, (alpha, noise), beta = row.n, row.m, keys.read(keys.ROWS[row.t, row.n]), kc.weights(row, False)
        free = [set(U) for x, U in enumerate(combinations(range(n), m)) if U[0] == 0 and U[1] >= m and U[x % m] != 0]
        left, groups = kc.left(row, beta), [set(x) for s in range(1, m + 1) for x in combinations(range(n), s) if x[0] == 0]

        def parts(S):
            weight = lambda G: (-left[len(G & S)] / row.scale if len(G) == m else -beta[len(G), len(G & S) - 1]) / 2 ** 30
            on = {tuple(sorted(G)): (weight(G), float(alpha if len(G) == m else noise[len(G) - 1])) for G in groups}
            size = lambda test: sum(w * w * var for G, (w, var) in on.items() if test(G))
            drawn = size(lambda G: max(G) >= m and any(set(G) <= U for U in free))
            return drawn, size(lambda G: max(G) >= m) - drawn, size(lambda G: len(G) == 1), {G: x for G, x in on.items() if len(G) > 1 and max(G) < m}
        k.drawn, k.known, k.fresh, k.on = max((parts(set(range(n)) - set(idle) - set(c)) for c in combinations(range(m, n), m - 1 - len(idle))), key=lambda x: x[0])
        k.hidden = sum(w * w * var for w, var in k.on.values())
        k.whole = sum(w if len(G) == m else -w for G, (w, _) in k.on.items())      # a noise is its estimate less the hidden piece, up to known pieces
        if estimates:      # the hidden piece keeps the variance 1
            k.known, k.hidden = k.known + k.hidden - k.whole ** 2, k.whole ** 2
        v1, v2 = map(float, row.draw_variances)
        v0 = v2 + (dev0 ** 2 - row.dev2 ** 2) / row.signers
        k.w = np.array([256 * (row.widths[j >= row.fmt.l] / 1000) ** 2 / (v1 if j < row.fmt.l else v0 if j == row.fmt.l else v2) for j in range(row.fmt.l + row.fmt.k)], np.float32).repeat(2)
        k.tau, k.spread, k.bar, k.second = row.fmt.tau, row.fmt.spread, row.big_b ** 2 - kc.D0 ** 2, slice(2 * row.fmt.l + 2 * (dev0 != row.dev2), None)

    def draw(k, rng, var, *count): return rng.standard_normal((*count, 128, len(k.w)), np.float32) * np.float32(np.sqrt(var / 2))      # real and imaginary parts
    def kept(k, j): return KEPT[:MOST * 128 * len(k.w)].reshape(-1, PART, 128, len(k.w))[j]
    def k4(k, x): return (lambda g: k.tau * g.mean(-1) + k.spread * g.std(-1))((x * x) @ k.w)

    def guess(k, x, unseen):
        """(K4) as one expects it, up to a constant, if a normal part of this variance is added, and its slope in the value of Gamma at each root."""
        g = (x * x) @ k.w
        wide = np.sqrt(g.var(-1) + unseen * (2 * ((x * x) @ k.w ** 2).mean(-1) + unseen * (k.w ** 2).sum() / 2))
        return k.tau * g.mean(-1) + k.spread * wide, (k.tau + k.spread * (g - g.mean(-1, keepdims=True)) / wide[..., None]) / 128


def replay(job):
    """Some replays: what the cheaters draw is kept, and the value of (K4) comes back."""
    k, known, hidden, seed, j, best = job
    rng, out = np.random.default_rng((seed, j + 1)), k.kept(j)
    for i in range(PART):
        x = k.draw(rng, k.drawn, best)
        out[i] = x[k.guess(known + x, k.hidden + k.fresh)[0].argmax()]
    return k.k4(known + out + hidden + k.draw(rng, k.fresh, PART))


def scored(job):
    """The guesses for some replays or, with a model, the sums for the score and the information."""
    k, base, unseen, j, refused, model = job
    x = base + k.kept(j)
    guess, slope = k.guess(x, unseen)
    if model is None:
        return guess
    z = model[0] + model[1] * guess
    p, density = np.clip(stats.norm.cdf(z), 1e-12, 1 - 1e-12), stats.norm.pdf(z)
    score, weight = (refused - p) * density / (p * (1 - p)), density ** 2 / (p * (1 - p))
    y = (2 * model[1] * k.w * x * slope[..., None]).transpose(1, 0, 2).astype(np.float64)      # root, replay, place
    return score @ y, score.sum(), weight @ y, weight.sum(), (y * weight[:, None]).transpose(0, 2, 1) @ y, p.sum()


class Run:
    """One key, and replays against it."""

    def __init__(r, pool, k, seed, count, best):
        rng = np.random.default_rng(seed)
        r.pool, r.k, r.known, r.hidden, r.prior = pool, k, k.draw(rng, k.known), k.draw(rng, k.hidden), np.eye(len(k.w)) * 2 / k.hidden
        value = np.array(pool.map(replay, [(k, r.known, r.hidden, seed, j, max(best, 1)) for j in range(count // PART)]))
        bar = k.bar if best else np.median(value)
        r.refused, r.mixed = value > bar, rng.permutation((value > bar).ravel()).reshape(value.shape)
        # The judge: the value of (K4) is a line in the guess at the true hidden part, plus a normal error.
        guess = r.guesses(r.known + r.hidden, k.fresh, r.refused)
        slope, start = np.polyfit(guess, value.ravel(), 1)
        wide = (value.ravel() - slope * guess - start).std()
        _, info, r.expected = r.sums(r.known + r.hidden, k.fresh, r.refused, ((start - bar) / wide, slope / wide))
        r.info = info / count

    def guesses(r, base, unseen, refused): return np.ravel(r.pool.map(scored, [(r.k, base, unseen, j, None, None) for j in range(len(refused))]))

    def sums(r, base, unseen, refused, model):
        top, scores, mean, weights, square, expected = (sum(x) for x in zip(*r.pool.map(scored, [(r.k, base, unseen, j, x, model) for j, x in enumerate(refused)])))
        return top - mean * scores / weights, square - mean[:, :, None] * mean[:, None, :] / weights, expected

    def fitted(r, refused):
        """The error over the prior after four steps of Fisher scoring by the cheaters, under the normal prior."""
        got, unseen = np.zeros_like(r.known), r.k.hidden + r.k.fresh
        for _ in range(4):
            guess = r.guesses(r.known + got, unseen, refused)
            unit = lambda p: (p[0] - p[1] * guess.mean() / guess.std(), p[1] / guess.std())
            cost = lambda p: -stats.norm.logcdf(np.where(refused.ravel(), 1, -1) * (unit(p)[0] + unit(p)[1] * guess)).sum()
            score, info, _ = r.sums(r.known + got, unseen, refused, unit(optimize.minimize(cost, [0, 0.5], method="Nelder-Mead").x))
            got = got + np.linalg.solve(info + r.prior, (score - got @ r.prior)[..., None])[..., 0].astype(np.float32)
            unseen = r.k.fresh + 2 * np.linalg.inv(info + r.prior).diagonal(0, 1, 2).mean()
        return ((got - r.hidden)[:, r.k.second] ** 2).mean() / (r.hidden[:, r.k.second] ** 2).mean()      # judge

    def rule(r, n): return 2 * np.linalg.inv(r.prior + n * r.info).diagonal(0, 1, 2)[:, r.k.second].mean() / r.k.hidden
    def noise(r): return 2 * np.linalg.inv(r.info).diagonal(0, 1, 2)[:, r.k.second].mean(1)      # the error variance times n at large n, for each root


def count(name, noise, estimates, goal):
    """The least count of replays that leaves this error variance on the hidden piece, over the shares of the kinds. Sets of one kind take the roots in turned orders."""
    sets = [(h, Kind(name, idle), np.roll(noise[h], 17 * x)) for h in noise for x, idle in enumerate(combinations(range(1, LINES[name][0].m), h))]
    names = sorted(sets[0][1].on, key=len, reverse=True)
    prior = np.eye(1) if estimates else np.diag([1 / sets[0][1].on[G][1] for G in names])
    M = np.array([[k.whole] if estimates else [k.on[G][0] for G in names] for _, k, _ in sets])

    def least(share):
        share = dict(zip(noise, np.exp(share) / np.exp(share).sum()))
        info = np.einsum("sz,sa,sb->zab", np.array([share[h] / sum(x == h for x, *_ in sets) / a for h, _, a in sets]), M, M)
        return optimize.brentq(lambda e: np.linalg.inv(prior + 10 ** e * info)[:, 0, 0].mean() - goal, -3, 18)
    return 10 ** optimize.minimize(least, np.zeros(len(noise)), method="Nelder-Mead").fun


if __name__ == "__main__":
    found, yes = {}, ("no", "yes")
    with get_context("fork").Pool(4) as pool:
        print("1. row; kind; estimates | variances: known, drawn again, hidden, new | bar | error over prior (row 223: without its first polynomial) by the fit (by the rule) at two counts | on verdicts in a random order")
        for name, h, estimates, best in [(x, h, e, 0) for x in LINES for e in (0, 1) for h in range(LINES[x][0].m)] + [("101", 0, 0, 128)]:
            k, most = Kind(name, range(1, h + 1), estimates), MOST // 2 if best or name == "223" else MOST
            r = Run(pool, k, 10 * h + estimates, most, best)
            fits = ", ".join("%.2f (%.2f) at %d" % (r.fitted(r.refused[:n // PART]), r.rule(n), n) for n in (most // 4, most))
            mixed = "%.2f" % r.fitted(r.mixed) if not estimates else "not run"
            print("%s; %d; %s | %.3f, %.3f, %.3f, %.3f | %s | %s | %s" % (name, h, yes[estimates], k.known, k.drawn, k.hidden, k.fresh, "best of %d" % best if best else "free", fits, mixed), flush=True)
            if not best:
                found.setdefault((name, "free", estimates, 0), {})[h] = r.noise()
        print("2. row 101 at its bar: kind; estimates; best of | refusals in 4096 replays (expected by the model), on three draws")
        for h, estimates, best in [(0, 0, 1), (0, 0, 16)] + [(h, e, 128) for e in (0, 1) for h in range(3)]:
            runs = [Run(pool, Kind("101", range(1, h + 1), estimates), 100 * key + 10 * h + estimates, 4096, best) for key in (1, 2, 3)]
            print("%d; %s; %d | %s" % (h, yes[estimates], best, ", ".join("%d (%.1f)" % (r.refused.sum(), r.expected) for r in runs)), flush=True)
            for key, r in enumerate(runs if best == 128 else ()):
                found.setdefault(("101", "best of 128", estimates, key), {})[h] = r.noise()
    print("3. row; bar; estimates; kinds | deviation of the second part of the hidden piece before the replays | replays for an error of 1; 0.3; 0.2 (row 223: without its first polynomial; scaled; at the row's bar least to most over three draws)")
    for name, bar, estimates, last in [(x, "free", e, z) for x in LINES for e, z in ((0, 0), (0, 1), (1, 0), (1, 1))] + [("101", "best of 128", e, 1) for e in (0, 1)]:
        row = LINES[name][0]
        rho, before = row.widths[1] / 1000, 1 if estimates else float(keys.read(keys.ROWS[row.t, row.n])[0])
        each = [{h: a for h, a in x.items() if last or h < row.m - 1} for at, x in found.items() if at[:3] == (name, bar, estimates)]
        span = lambda x: ("%.0e" % x[0] if x[0] > MOST else "under the counts that run") if len(x) == 1 else "%.0e to %.0e" % (min(x), max(x))
        need = [span([count(name, x, estimates, e * e / rho ** 2) for x in each]) if e * e < before * rho ** 2 else "none" for e in (1, 0.3, 0.2)]
        print("%s; %s; %s; 0 to %d | %.2f | %s" % (name, bar, yes[estimates], row.m - 2 + last, rho * before ** 0.5, "; ".join(need)))
