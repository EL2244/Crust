#!/usr/bin/env python3
"""Wider steering on the rows of the menus (proofs/glaze-menu.md): rates, rows, conditions, prices, constants and the variants that do not pay.
Run: python3 glaze_menu_steering.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about five minutes on two cores). Times go to the error stream.
Controls: the measurement here returns the printed rates of J's rule and a printed price, and a file of turns of one vector misses the bar."""
from multiprocessing import Pool
from time import process_time

from _glaze_menu_checks import conditions, rise
from _glaze_menu_steer import *

BASE = {r.no: r for r in MENU}
NAMES = {401: "65, 17", 411: "65, 17 on sixes", 402: "65, 18", 403: "65, 19", 415: "65, 21 on sixes", 419: "65, 25 on sixes", 441: "87, 17"}
FITS = [  # row of the menu, log2 of offsets and of points, spread, fixed coefficients, budget, columns
    (401, 18, 12, None, 0, 0.32, (127500, 32000, 60000, 14078, 214, 2089000000, 64, 0, 4262, 18, 13, 872, 0)),
    (401, 20, 12, None, 0, 0.32, (127500, 32500, 60000, 13928, 211, 2068000000, 64, 0, 4218, 18, 12, 874, 0)),
    (401, 20, 14, None, 0, 0.32, (127500, 33000, 60000, 13783, 209, 2048000000, 64, 0, 4175, 18, 12, 868, 0)),
    (401, 22, 14, None, 0, 0.32, (125000, 33000, 60000, 13883, 211, 2062000000, 64, 0, 4205, 18, 19, 902, 0)),
    (401, 22, 16, None, 0, 0.32, (127500, 33500, 60000, 13644, 207, 2028000000, 64, 0, 4134, 18, 15, 884, 0)),
    (401, 24, 16, None, 0, 0.32, (127500, 34000, 60000, 13510, 205, 2010000000, 64, 0, 4100, 17, 11, 880, 0)),
    (411, 22, 14, None, 0, 0.32, (127500, 33500, 60000, 14113, 214, 2094000000, 64, 0, 4273, 18, 13, 870, 0)),
    (402, 22, 14, None, 0, 0.32, (125000, 32500, 60000, 11245, 163, 1692000000, 64, 0, 3472, 16, 8, 922, 0)),
    (403, 22, 14, None, 0, 0.32, (120000, 32000, 60000, 10149, 142, 1540000000, 64, 0, 3199, 15, 10, 950, 0)),
    (415, 22, 14, None, 0, 0.32, (120000, 31500, 55000, 8788, 108, 1354000000, 64, 0, 2887, 14, 7, 966, 0)),
    (419, 22, 14, None, 0, 0.32, (115000, 30500, 60000, 7086, 84, 1126000000, 64, 0, 2513, 13, 8, 990, 0)),
    (441, 20, 12, None, 0, 0.32, (102500, 27000, 50000, 5248, 80, 894000000, 128, 142, 1603, 10, 3, 1004, 0)),
    (441, 22, 14, None, 0, 0.32, (102500, 27500, 50000, 5168, 78, 884000000, 128, 142, 1579, 10, 3, 1008, 0)),
    (401, 22, 16, 42.5, 0, 0.32, (125000, 33000, 60000, 13790, 209, 2049000000, 64, 0, 4177, 18, 17, 902, 0)),
    (401, 22, 16, 43.8, 1, 0.32, (127500, 33000, 60000, 13640, 207, 2028000000, 64, 0, 4133, 18, 11, 876, 0)),
    (401, 22, 14, None, 0, 0.08, (127500, 33500, 60000, 13643, 214, 2028000000, 64, 0, 4232, 18, 13, 870, 0)),
]
made = lambda no, o, m, s, f, mu, cols: steered(lift(BASE[no], mu=mu)._replace(**dict(zip(Menu._fields[5:18], cols))), o, m, s, f)
ROWS = {(NAMES[x[0]], x[1], x[2]): made(*x) for x in FITS[:13]}
prices = lambda r: (lambda x: "; ".join(map(show, x["again"])) + " | " + "; ".join(map(show, x["often"])))(cells_of(r, (18, 22, 26), (7.5, 10), ()))


def job(at):
    r = made(*FITS[at]) if at >= 0 else BASE[-at]
    x = best(firsts(r, True, js=range(1, 13), lever=(1, True)), 22)
    return prices(r), conditions(r) if 0 <= at < 13 else None, x["attempts"], x["calls"]


def profiles():
    """The bound of the key check on a typical rest, over tau times the mean of Gamma: by the spread, with a floor inside the bound, and by a bound on sorted partial sums of the spectrum. B^2 covers the tail of the rests and lies higher."""
    rng, root = np.random.default_rng(1), np.exp(1j * np.pi * np.outer(np.arange(256), 4 * np.arange(128) + 1) / 256)
    c = np.zeros((100000, 256))
    np.put_along_axis(c, np.argsort(rng.random(c.shape), 1)[:, :49], rng.choice((-1.0, 1.0), (len(c), 49)), 1)
    a = np.abs(c @ root) ** 2
    sums = np.cumsum(-np.sort(-a[np.sqrt(((a - 49) ** 2).mean(1)) <= 44.76], 1), 1) / 128
    g = sum(rng.gamma(k, w, (20000, 128)) for k, w in gamma_weights(ROWS["65, 17", 22, 14]))
    bound, down = lambda x, s: float((49 * x.mean(1) + s * x.std(1)).mean() / 49 / g.mean()), -np.sort(-g, 1)
    top = np.append(np.quantile(sums, 0.8, 0)[:-1], 49)
    part = (sums <= top + 1e-9).all(1).sum() / len(c)
    same = float(spreads(49, 0)[int(part * 400000)])
    return bound(g, 44.76), bound(np.maximum(g, 0.7 * g.mean(1, keepdims=True)), 44.76), part, float(((down - np.pad(down[:, 1:], ((0, 0), (0, 1)))) @ top).mean() / 49 / g.mean()), same, bound(g, same)


def spent(f):
    t = process_time()
    f()
    return process_time() - t


def times():
    from _glaze_menu_steer_rule import ML, TOP, Wide, stored
    ps, rng, vs = ML.SETS[65], np.random.default_rng(2), stored()
    for o, m in ((18, 12), (20, 12), (22, 14), (24, 16)):
        w = Wide(ps, rng.integers(-4095, 4097, ps.n2), 33000, 17, vs[:SHAPES[o][1]], counts=(SHAPES[o][0], m, TOP))
        x = rng.integers(0, 2048, ps.n2)
        w.steer(bytes(64), x, (2, 4, 16))
        p = w.points(x, SHAPES[o][0])
        centre, rank, rest = [min(spent(f) for _ in range(3)) for f in (lambda: w.points(x, SHAPES[o][0]), lambda: w.offset(*p, w.estimates(p[2])), lambda: w.steer(bytes(64), x, at=(0, 0, 0)))]
        print("seconds of one core at 2^%d offsets and 2^%d points, the least of three runs: search %.3f, points %.3f" % (o, m, centre + rank, rest - centre), file=sys.stderr)  # the centrings count once, in the search
    long = lambda a, b: sqrt((vs[a:b] ** 2.0).mean())
    half = lambda v: ((16 * w.first(v)[:256] + Q // 2) % Q - Q // 2) / 16
    print("6. The stored vectors, root mean square: v0 %.0f, the next 63 %.0f, the last 128 %.0f; their move of row 0: %.0f, %.0f, %.0f" % (
        long(0, 1), long(1, 64), long(128, 256), *[sqrt(np.mean([half(v) ** 2 for v in vs[a:b]])) for a, b in ((0, 1), (1, 64), (128, 256))]))
    near = min(np.abs(np.abs(t * np.cos(2 * np.pi * np.arange(256) / 256)) % 1 - 0.5).min() for t in (32, 33, 29, 23, 17, 28, 27, 24, 19, 13))
    print("   each part of an estimate is at most %d or %d, under q / 2 = %d; no entry of a table lies within %.4f of a tie" % (1280 * 32 * 102, 1792 * 28 * 83, Q // 2, math.floor(near * 1e4) / 1e4))
    return max(1280 * 32 * 102, 1792 * 28 * 83) < Q // 2 and near > 1e-4


if __name__ == "__main__":
    ok, old = [], {r.no: r for r in sized.ROWS}
    def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text, flush=True)
    for name, no, devs in (("65", 44, range(29000, 34001, 1000)), ("87", 64, range(25000, 30001, 1000))):
        pairs = [(steered(old[no]._replace(dev2=d, dev0=50000), 14, 10).rate[0], hints(old[no].fmt, RULE, d, 50000)) for d in devs]
        check(max(abs(a - b) for a, b in pairs) < 0.015, "control, ML-DSA-%s: J's rule passes the hints in %s here, and in %s as printed" % (name, *[", ".join("%.3f" % x[i] for x in pairs) for i in (0, 1)]))
    x = often(steered(old[44], 14, 10), 7.5, js=range(1, 6), lever=True)
    check(abs(x["cost"][0] / 449e3 - 1) < 0.01 and abs(x["cost"][1] / 235e3 - 1) < 0.01, "control: row 44 on these rates gives %s (printed 449; 235); admissible shares %.4f and %.4f (0.1965 and 0.1981 in glaze_admissible_share.out)" % (show(x), share(49, 44.76), share(60, 54.9)))
    print("1. The second deviation at which the hints fail once in ten, with 55,000 on the centred row: format, log2 offsets | 2^10, 2^12, 2^14, 2^16 points | trials")
    for name, no in (("65", 44), ("87", 64)):
        for o in (14, 18, 20, 22, 24)[:4 + (name == "65")]:
            at = lambda m: optimize.brentq(lambda d: steered(old[no]._replace(dev2=d, dev0=55000), o, m).rate[0] - 0.9, 24000, 37000)
            print("%s, %d | %s | %d" % (name, o, ", ".join("%d" % round(at(m), -2) for m in (10, 12, 14, 16)), data()[name]["trials"][str(o)]))
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        got = dict(zip(list(range(16)) + [-n for n in NAMES], workers.map(job, list(range(16)) + [-n for n in NAMES], 1)))
    print("2. Rows: set; log2 offsets, points | deviations | B; m_1; slack / 10^6; comb; D_0; level; chain; block; bar | format passes | first signature within 18; 22; 26 rounds | later, within 7.5; 10 | attempts; calls within 22 | mu; loss, bits; a key fails")
    for n in NAMES:
        r = BASE[n]
        print("     %s; J's rule | %d; %d; %d | level %.3f | %.3f | %s | %.0f; %.2f" % (NAMES[n], r.dev1, r.dev2, r.dev0, r.level / 1e3, r.rate[0] * math.prod(r.rate[2]), *got[-n][::2], got[-n][3]))
        for i, f in enumerate(FITS[:13]):
            if f[0] == n:
                r, (p, c, a, calls) = made(*f), got[i]
                check(not c["fails"] and c["loss"] < 0.5 and min(c["lower"], c["short"]) > MOST, "%s; %d, %d | %d; %d; %d | %.5f; %d; %d; %d; %g; %.3f; %d; %d; %d | %.3f | %s | %.0f; %.2f | %.3f; %.3f; %.4f %s" % (
                    NAMES[n], f[1], f[2], r.dev1, r.dev2, r.dev0, r.b5 / 1e5, r.m1, r.slack // 10 ** 6, r.comb, r.d0 / 1e4, r.level / 1e3, r.chain, r.k, r.bar, r.rate[0] * math.prod(r.rate[2]), p, a, calls, rise(c["z"], 3), rise(c["loss"], 3), c["key"][0], c["fails"] or ""))
    print("3. Variants on the first row (priced only): the spread 42.5 at 2^22, 2^16 (share %.3f): %s\n   one fixed coefficient there (share %.3f): %s\n   a free choice among four offsets at 2^22, 2^14, as a quarter of the budget: %s" % (
        share(49, 42.5), got[13][0], share(49, 43.8, 1), got[14][0], got[15][0]))
    off = lambda at, base: 100 * (1 - (made(*FITS[at]).big_b / ROWS[base].big_b) ** 2)
    print("   B^2 against the row with the same deviations: %.2f%% less for each halving of the share, and %.1f%% less with the fixed coefficient" % (off(13, ("65, 17", 22, 14)) / log2(share(49, 44.76) / share(49, 42.5)), off(14, ("65, 17", 20, 14))))
    print("   the bound of the key check on a typical rest, over the mean shift: %.3f by the spread, %.3f with a floor at 0.7 of the mean inside the bound; at a share of %.3f, %.3f by sorted sums, where the spread %.1f gives %.3f" % profiles())
    r = ROWS["65, 17", 22, 14]
    poor = steered(r, 14, 14).rate
    check(1024 * poor[0] * poor[2][0] < r.bar - 100, "4. control seen to fail: under J's search with 14 moves, which stands for a file of turns of one vector, Rate counts about %.0f against the bar %d" % (1024 * poor[0] * poor[2][0], r.bar))
    fresh = lambda k: 24 + 16 * log2(512 * k + 1) + 256 * (k - 1) * log2(129 / 2048)
    low, kept = log2((1 - (1 - 0.208) ** 1024) / (256 * 0.208)), (1 - 1 / Q) ** 2048 / LN2      # an image has no coefficient q - 1: the share on ML-DSA-87, the smaller one
    check(fresh(6) < -4890 and fresh(8) < -6900 and low > -5.74 and 2 ** (13 + low) * kept > 221 and 2 ** 8 * kept > 369 and 14 + 10 * log2(3073) + 1280 * log2(129 / 2048) < -4900,
          "5. log2 at 2^24 offsets and 16 moves: a string is an input %.0f and %.0f; the least mass of a pick %.2f; 2^(13 + m) rounds fail %.1f, and 2^(16 + m) at any share %.1f; no pick among 2^12 points %.0f" % (fresh(6), fresh(8), low, -2 ** (13 + low) * kept, -2 ** 8 * kept, 4096 * log2(1 - 0.196)))
    ok.append(times())
    print("all conditions and controls hold" if all(ok) else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
