"""Shares of keys that the check of the pooled pick refuses, and the factor R'.

Run: python3 pooled_pick_keys.py   (about four minutes on two cores)
The top is read 165 steps and the deviation eight steps under their caps. 1 the rows; 2 the tightest caps that each refuse at most 0.5% of the keys; 3 a longer mean against a lower deviation at 17 of 25; 4 controls.
Controls: splitting returns the chances of importance sampling within a factor 1.4; the integer program of the specification gives the verdicts and values of the model on the same rests; whole keys on integers at 7 of 10 and pieces at 17 of 17
fail as often as the model says, at caps where many fail; and a model whose rests have 1% less variance must miss these counts."""
import sys
from importlib import import_module
from math import comb, log2, log10, sqrt
from multiprocessing import Pool
from pathlib import Path
from types import SimpleNamespace

import numpy as np
from scipy import fft
from scipy.optimize import brentq
from scipy.stats import chi2

from _pooled_keys import Design, gr, kc, score

F65, F87, WIDE, NARROW, ALL = gr.F65, gr.F87, gr.WIDE, gr.NARROW, 17 * comb(25, 17)
exact = lambda fmt, w, t, n: kc.variance(gr.Row(fmt, w, t, n, t, 1, 1, 0, 0, 0, 11))
ROWS = (("65; 7 of 10", F65, WIDE, 7, 10, 117500, 24000, None, 0.052, 840), ("65; 17 of 17", F65, WIDE, 17, 17, 127500, 26000, None, 0.141, 17),
        ("65; 13 of 19", F65, WIDE, 13, 19, 130000, 27000, None, 0.182, 352716), ("87; 17 of 25", F87, NARROW, 17, 25, 110000, 23500, None, 0.090, ALL),
        ("87; fours", F87, NARROW, 17, 25, 110000, 24000, 3.035, 0.109, ALL), ("87; triples", F87, NARROW, 17, 25, 112500, 24500, 3.598, 0.124, ALL),
        ("87; two blocks", F87, NARROW, 17, 25, 112500, 24500, 5.216, 0.174, 73133), ("65; 17 of 25", F65, WIDE, 17, 25, 132500, 28500, None, 0.319405, ALL))      # name, format, widths, T, N, deviations, variance of a rest, v, rests
make = lambda r, **k: Design(*r[1:7], (r[7] or exact(*r[1:5])) * k.pop("less", 1), **(k or dict(v=r[8])))
under = lambda d, cap=0.4: cap - 8 / d.steps      # where the deviation is read
peak = lambda d, cap=5.4: d.top_fails(cap - 2 / d.steps)      # top_fails itself reads 163 steps under its argument


def line(x):
    """The chance that the deviation fails the cap 0.4, with its error, and the cap that 0.5% of the keys fail, by secants on the logarithm."""
    i, phi = x
    d, bar = make(ROWS[i], phi=phi) if phi else make(ROWS[i]), log2(0.005 / ROWS[i][9])
    end = None if phi else d.weighed(under(d), 1, 3000)
    pts = {s: log2(d.weighed(s, 2, 1000)[0]) for s in ((0.36, 0.31) if (phi or 1) < 1.29 else (0.31, 0.26))}
    for turn in range(3):
        (a, fa), (b, fb) = sorted(pts.items(), key=lambda p: abs(p[1] - bar))[:2]
        s = a + (bar - fa) * (b - a) / (fb - fa)
        if turn < 2:
            s += 0.004 * (1 - 2 * turn)
            pts[s] = log2(d.weighed(s, 3 + turn, 1000)[0])
    assert abs(s - a) < 0.008
    return end, s + 8 / d.steps


def again(i):
    return [make(ROWS[i]).spread([under(make(ROWS[i]))], 12.5, s, 2000)[0] for s in (1, 2, 3)]


def spectra(d, polys):
    """X at the roots, in units of mbar, from the polynomials of rests in order: l of the first part, the centred row, the other rows."""
    out, cover = 0, 2 ** 27 / d.steps / (1 - d.reserve / 1e4)
    for j, x in enumerate(polys):
        z = fft.ifft((x[:, :128] + 1j * x[:, 128:]) * kc.TWIST, norm="forward")
        out = out + (z.real ** 2 + z.imag ** 2) * cover / float(d.vv[0 if j < d.row.fmt.l else 2 if j == d.row.fmt.l else 1])
    return out


def rests(job):
    """Six figures for each whole key at 7 of 10, or each 850 pieces at 17 of 17: the shares of rests over the sum at phi = 1.04, over the deviation 0.25 and over the top 2.5 at phi = 1.08, the counts over the sum and over the deviation 0.4 at the row's mbar, and whether any rest is over that sum."""
    i, seed, count = job
    d, rng, out = make(ROWS[i]), np.random.default_rng(seed), []
    width = lambda j: d.row.widths[int(j >= d.row.fmt.l)]
    key = kc.Key(d.row, False) if i == 0 else None
    for _ in range(count):
        polys = []
        for j in range(d.row.fmt.l + d.row.fmt.k):
            if key:
                values, u0 = key.polynomial(rng, width(j))
                polys.append(np.vstack([key.rests(p, values, u0) for p in range(d.row.n)]) / d.row.scale)
            else:
                polys.append(kc.gaussian(rng, (width(j) / 1000) ** 2, 850).astype(float))
        x = spectra(d, polys)
        low = [make(ROWS[i], phi=p) for p in (1.04, 1.08)] if not out else low
        s = [np.array([score(y * d.steps / e.steps, e.goal, e.floor, 99.0) for y in x]) for e in low + [d]]
        out.append([(s[0] < 0).mean(), (s[1] > 0.25).mean(), (x * d.steps / low[1].steps + 163 / low[1].steps > 2.5).any(1).mean(), (s[2] < 0).sum(), (s[2] > 0.4).sum(), (s[2] < 0).any()])
    return out


def integers(job):
    """The reference program and the model on the same rests, at a mean at which about half of them pass all tests."""
    i, seed, count = job
    sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "specs" / "reference"))
    ref = import_module("glaze_pooled")
    d, rng, bad, seen, most, alone = make(ROWS[i], phi=1.012), np.random.default_rng(seed), 0, [], 0, [0, 0]
    r, scale = SimpleNamespace(T=d.row.t, dev1=d.row.dev1, dev2=d.row.dev2, l=d.row.fmt.l, mean=d.steps, reserve=d.reserve), d.row.scale
    dev = kc.deviations(d.row, exact(*ROWS[i][1:5]))
    for n in range(count):
        rest = np.rint(rng.standard_normal((d.row.fmt.l + d.row.fmt.k, 256)) * scale * np.array([dev[int(j >= r.l)] for j in range(d.row.fmt.l + d.row.fmt.k)])[:, None]).astype(np.int64)
        if n % 3 == 2:      # a shorter rest with a peak, so that the caps decide
            rest = rest * 9 // 10
            rest[-1] += np.rint(scale * dev[1] * (0.35 + 0.15 * rng.random()) * sqrt(2 * d.shape[1]) / 2.2 * np.cos(np.pi * 37 * np.arange(256) / 256)).astype(np.int64)
        if n >= count - 16:      # crafted at the roots: a short rest with one peak near the top, or a rest with empty roots whose sum lies near the goal
            z = fft.ifft((rest[:, :128] + 1j * rest[:, 128:]) * kc.TWIST, norm="forward")
            back = lambda z: (lambda w: np.rint(np.hstack([w.real, w.imag])).astype(np.int64))(fft.fft(z, norm="forward") / kc.TWIST)
            if n % 2:
                z *= 0.3
                z[:, 9] *= sqrt((5.3 + 0.19 * rng.random()) / spectra(d, back(z)[:, None] / scale)[0, 9])
            else:
                z[:, rng.choice(128, 14, replace=False)] = 0
                z *= sqrt((d.goal - 14 * d.floor / 128 * rng.random() * 1.6) / spectra(d, back(z)[:, None] / scale).mean())
            rest = back(z)
            x = spectra(d, rest[:, None] / scale)[0]
            alone[0] += 0 <= score(x, d.goal, d.floor, 99.0) <= 0.4 and x.max() > 5.4 - 82 / d.steps
            alone[1] += x.mean() <= d.goal and score(x, d.goal, d.floor, 99.0) < 0
        gamma, kappa, mean, caps = ref.design(r, rest, scale)
        s = score(spectra(d, rest[:, None] / scale)[0], d.goal, d.floor, 5.4 - 82 / d.steps)
        s0 = score(spectra(d, rest[:, None] / scale)[0], d.goal, d.floor, 99.0)
        true = sqrt(2 * sum(g * g for g in gamma[1:])) / d.steps
        bad += mean != (s0 >= 0) or (mean and (abs(true - s0) > 1e-3 or caps != (0 <= s <= 0.4)))
        seen.append((mean, mean and caps))
        most = max(most, (kappa[0] + 2 * sum(map(abs, kappa[1:]))) / sqrt(d.steps * 2 ** 29) * mean)
    return bad, *np.sum(seen, 0), most, *alone


if __name__ == "__main__":
    ok = True
    PHI = {3: (1.2, 1.25, 1.3, 1.4), 7: (1.22, 1.26, 1.3, 1.4)}
    with Pool(2) as pool:
        own = pool.map(line, [(i, None) for i in range(8)], 1)
        second = pool.map(again, (1, 3), 1)
        more = pool.map(line, [(i, p) for i in PHI for p in PHI[i]], 1)
        whole = pool.map(rests, [(i, s, 150) for i in (0, 1) for s in (1, 2)], 1)
        ints = pool.map(integers, [(0, 1, 52), (3, 2, 52)], 1)
    print("1. Row: reserve, mbar in steps, mbar over the mean | one rest fails, log2: sum, deviation (standard error), top, sizes of kappa | rests | keys refused, % | log2 R' | log10 of the share that the floor adds to the sum, cut at -12; log2 of the tests on lengths, per key")
    for i, r in enumerate(ROWS):
        d, y = make(r), own[i][0]
        parts = d.mean_fails(), y[0], peak(d), 2 ** d.sizes_fail()
        share = r[9] * sum(parts)
        lift, short = d.mean_fails() / d.mean_fails(0.0) - 1, r[9] * ((r[1].k + r[1].l) * chi2.cdf(64, 256) + sum(chi2.cdf(128 * j, 256 * j) for j in (r[1].k, r[1].l)))
        ok = ok and share < 0.0058 and lift < 1e-9 and short < 2. ** -88 and y[1] < 0.1 * y[0]
        print("  %s: %d, %d, %.3f | %.1f, %.1f (%.0f%%), %.1f, %.0f | %d | %.3f | %.3f | %.0f; %.0f" % (r[0], d.reserve, d.steps, d.phi, log2(parts[0]), log2(parts[1]), 100 * y[1] / y[0], log2(parts[2]), log2(parts[3]), r[9], 100 * share, -log2(1 - share), log10(max(lift, 1e-12)), log2(short)))
    print("2. Row: the least deviation and top that each refuse 0.5% of the keys, and the highest floor that adds 0.5%")
    for i, r in enumerate(ROWS):
        d, y, bar = make(r), own[i], 0.005 / r[9]
        print("  %s: %.3f, %.2f, %.2f" % (r[0], y[1], brentq(lambda g: peak(d, g) - bar, 1.5, 6), brentq(lambda f: d.mean_fails(f) - d.mean_fails() - bar, 0.05, 0.9, xtol=1e-3)))
    print("3. The same at a longer mean: mbar over the mean, v | keys that the sum refuses, log2 | deviation, top, floor")
    for (i, p), y in zip([(i, p) for i in PHI for p in PHI[i]], more):
        d, bar = make(ROWS[i], phi=p), 0.005 / ALL
        print("  %s: %.2f, %.4f | %.0f | %.3f, %.2f, %.2f" % (ROWS[i][0], p, d.v, log2(ALL * d.mean_fails()), y[1], brentq(lambda g: peak(d, g) - bar, 1.5, 6), brentq(lambda f: d.mean_fails(f) - d.mean_fails() - bar, 0.05, 0.95, xtol=1e-3)))
    print("4. Controls. Shares of rests over the sum at 1.04, over the deviation 0.25 and over the top 2.5 at 1.08: on integers, with standard errors over keys | the model | the model with 1% less variance")
    for k, i in enumerate((0, 1)):
        a = np.array(whole[2 * k] + whole[2 * k + 1], float)
        seen, err = a[:, :3].mean(0), a[:, :3].std(0, ddof=1) / sqrt(len(a))
        def model(less):
            e, f = (make(ROWS[i], v=make(ROWS[i], phi=p).v + 1e-12, less=less) for p in (1.04, 1.08))
            return np.array([e.mean_fails(), f.spread([0.25], 3, 5, 40000, 1, 99.0)[0] * (1 - f.mean_fails()), 1 - (1 - f.top_fails(2.5) / 128) ** 128])
        good, off = model(1), model(0.99)
        ok = ok and np.all(abs(seen - good) < 3.5 * err + 0.01 * good) and abs(seen[0] - off[0]) > 3.5 * err[0]
        print("  %s: %s | %s | %s" % (ROWS[i][0], ", ".join("%.4f (%.4f)" % x for x in zip(seen, err)), *(", ".join("%.4f" % x for x in m) for m in (good, off))))
        print("      at the row's caps, %d rests: %d over the sum and %d over the deviation, where the model has %.1f and %.1f" % (len(a) * (840, 850)[k], a[:, 3].sum(), a[:, 4].sum(), len(a) * (840, 850)[k] * make(ROWS[i]).mean_fails(), len(a) * (840, 850)[k] * own[i][0][0])
              + ("; %d of %d keys fail the sum" % (a[:, 5].sum(), len(a)) if i == 0 else ""))
    for i, x in zip((1, 3), second):
        ok = ok and abs(log2(np.mean(x) / own[i][0][0])) < 0.5
        print("  the deviation again, by splitting, %s: %s" % (ROWS[i][0], ", ".join("%.1f" % log2(y) for y in x)))
    for i, x in zip((0, 3), ints):
        ok = ok and x[0] == 0 and 0 < x[2] < x[1] < 52 and x[3] < 5 and x[4] > 0 and x[5] > 0
        print("  the integer program, %s, 52 rests: %d differ from the model; %d pass the sum and %d all tests; sizes of kappa at most %.2f; the top alone refuses %d, and the floor alone turns the sum on %d" % (ROWS[i][0], *x))
    print("ok" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
