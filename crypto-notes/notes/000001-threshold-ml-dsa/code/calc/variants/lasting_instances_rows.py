#!/usr/bin/env python3
"""Conditions and prices of proofs/glaze-lasting-instances.md, sections 2 and 3.
Run: python3 lasting_instances_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

Logarithms are base 2. Controls: the deconvolution is summed exactly at three widths, each changed constant must fail a condition, and the counts return printed prices.
"""
import sys
from dataclasses import replace

import mpmath as mp

import _lasting_modules as modules
import lasting_samples_levers as levers
import lasting_samples_rows as own_rows
import sized_samples_prices as sized
from _lasting_instances import *

rows, L2, sm, two, width = fitter.rows, fitter.rows.L2, fitter.rows.sm, fitter.rows.two, fitter.rows.width
inside = lambda h, j, m=5: (1 + sm(mp.mpf(h) / (m * mp.sqrt(j)))) ** j * (1 + two(-220)) - 1      # Lemma I3: the factor for one value, less one
split = lambda s0, h: (lambda flat: sm(h) + sm(flat) + 1.01 * sm(s0) + 1.01 * sm(h * flat / s0))(mp.sqrt(max(s0**2 - mp.mpf(h) ** 2, mp.mpf("1e-9"))))


def exact(h, j, m=5):
    """The largest ratio of D_h to the sum of j values uniform on m integers and j offsets, and whether each offset is a distribution."""
    s, top = mp.mpf(h) / mp.sqrt(j), int(14 * h)
    gauss = lambda s, x: mp.e ** (-mp.mpf(x) ** 2 / (2 * s * s))
    xs = range(-top, top + 1)
    d = {x: gauss(s, x) for x in xs}
    z = sum(d.values())
    mass = [sum(v for x, v in d.items() if x % m == r) / z for r in range(m)]
    cdf = {x: sum(d[y] for y in range(x, -top - 1, -m)) / z / mass[x % m] for x in xs}
    rising = all(cdf[x] <= cdf[x + 1] + two(-400) for x in xs[:-1])
    w = {x: d[x] / z / (m * mass[x % m]) for x in xs}
    out = w
    for _ in range(j - 1):
        out = {x: sum(v * w.get(x - y, 0) for y, v in out.items()) for x in xs}
    zh = sum(gauss(mp.mpf(h), x) for x in xs)
    return max(gauss(mp.mpf(h), x) / zh / out[x] for x in range(-int(8 * h), int(8 * h) + 1)) - 1, rising


def session(x):
    """The conditions of a class that fail: those of the base, at both ends."""
    bad = fitter.failed(x, x["target"], 0.003 / (2.5 * x["slots"]), -78)
    n, s0 = x["slots"], next(v for what, v, *_ in rows.figures("", x) if what == "sigma_0")
    draws = lambda c, count: count * ((x[c][0] + 1) * two(mp.mpf("-104.04")) + x[c][0] * two(mp.mpf("-104.62")))
    iota = 1.01 * (draws("nz", n) + draws("y", x["m"]) + draws("pm", 2.5 * n) + draws("Y", 320)) + (x["m"] + 2.5 * n + 320) * sm(mp.mpf("2.5")) + n * (split(s0, x["hard"]) + inside(x["hard"], 3))
    return bad + ([] if L2(iota) < -78 else ["iota at the new end"]), s0, L2(iota)


def own(c, hard=None):
    """The conditions on own secrets that fail. With hard, the secret's hard part has this width and holds one value on [-2, 2]."""
    skip = ("Q2 is not", "bits over ML-DSA-65", "log2 iota_K", "nats of the factor")
    bad = [x[0] for x in own_rows.figures(c) if not x[3] and not x[0].startswith(skip)]
    dim, hints = c["rank"] * 256, 2 * c["columns"] * (c["parties"] - 1)
    s0 = 1 / mp.sqrt(1 / width(c["s"]) ** 2 + hints / (width(c["leaf"]) ** 2 - mp.mpf("6.25")))
    iota = dim * (split(s0, hard or 3.2) + (inside(hard, 1) if hard else 0) + own_rows.draws(c["s"]) + hints * (own_rows.draws(c["leaf"]) + sm(mp.mpf("2.5"))))
    return bad + ([] if L2(iota) < mp.mpf("-24.3") else ["iota of a party's run"]), s0, L2(iota)


def high(r):
    """The constants of the set-up for ranks over 35, scaled from its second column. Its noise then needs a hard part of width 3.2 only."""
    f, base = modules.Form(key=r, aux=r, **modules.HIGH), modules.Form(key=35, aux=35, **modules.HIGH)
    q, scale = [a / b for a, b in zip(f.sizes, base.sizes)], lambda c, x: fitter.chain(mp.mpf(modules.width(c)) * x)
    return replace(f, y=tuple(scale(c, q[i] ** 0.5) if i in (0, 1, 3, 5) else c for i, c in enumerate(f.y)), bound=tuple(fitter.short(mp.mpf(x) * q[i], 6) if i in (0, 1, 3, 5) else x for i, x in enumerate(f.bound)),
                   cover=(scale(f.cover[0], 0.95 * q[1] ** 0.5), scale(f.cover[1], q[3] ** 0.5), scale(f.cover[2], q[5] ** 0.5)), lift=scale(f.lift, 0.95 * r / 35), hard=3.2, share=(0.97, 0.9, 0.98))


def wide(r):
    """The constants of the set-up with pieces and fresh secrets of width 13.2, whose hard parts have the width SECRET."""
    f, scale = high(r) if r > 35 else modules.Form(key=r, aux=r, **modules.HIGH), lambda c, x: fitter.chain(mp.mpf(modules.width(c)) * x)
    first = scale(f.y[0], 1.1)
    bound = fitter.short(mp.mpf(256 * (modules.width(first) ** 2 + f.sizes[0] / 2 * 13.2**2) * modules.over(256, 24) * 1.01), 6)
    return replace(f, small=13.2, hard=3.2, y=(first, scale(f.y[1], 1 / 16), *f.y[2:]), bound=(bound, f.bound[1] >> 8, *f.bound[2:]), noise=scale(f.noise, 1 / 16), cut=f.cut - 4, step=f.step - 4,
                   open_cut=f.open_cut - 4, cover=(scale(f.cover[0], 1 / 16), *f.cover[1:]), lift=scale(f.lift, 9.9), share=(0.97, 0.9, 0.98))


def stock(f):
    """log2 of the nats for a run when pieces and fresh secrets hold one value on [-2, 2], and all noise three."""
    c, s, h = modules.conditions(f), f.sizes, f.held
    low = min(c["s0"][x] for x in ("secrets", "u", "v"))
    return L2((s[0] + h * s[2] + s[4]) * (split(mp.mpf(low), SECRET) + inside(SECRET, 1)) + (s[1] + h * s[3] + s[5]) * 2 * two(-219) + 2 ** c["hints"] + 2 ** c["exact"])


def holds(f, square=18.9):
    """The conditions of _lasting_modules.py, with 2^-77.6 for the samplers of a run and a bound of choice for the own square."""
    c, w, s = modules.conditions(f), modules.width, f.sizes
    cut, value = lambda x, b: w(x) ** 2 + 4.0**b / 12, w(f.value) ** 2
    mean = [s[0] * f.small**2, s[1] * cut(f.noise, f.cut), 256 * value + s[2] * f.small**2, s[3] * cut(f.pair_noise, f.pair_cut), f.digits * value + s[4] * f.small**2, s[5] * cut(f.pair_noise, f.pair_cut)]
    fits = all(b / (256 * (w(y) ** 2 + x / 2)) >= modules.over(256, 24) for b, y, x in zip(f.bound, f.y, mean))
    grown = all(w(x) / w((x[0], 0)) < modules.GROWTH for x in (f.lift, *f.cover, *f.y))
    return (fits and grown and min(c["s0"].values()) >= 3.6 and min(c["e0"].values()) > 55 and c["shifts"] < 0.1 and c["wrong"] < 1e-9 and c["misfit"] < 1e-7 and c["good"] < -109 and c["tie"] < -112
            and math.log2(2 ** c["hints"] + 2 ** c["exact"]) < -40.9 and c["exact"] < -77.6 and c["square"] < square and max(c["lengths"]) < 129)


def setup(key, aux, keys, star=False):
    """MB sent and received in the set-up on modules, on samples, and MB of store."""
    f = wide(aux) if star else high(aux) if aux > 35 else modules.Form(key=key, aux=aux, **(modules.HIGH if aux > 18 else {}))
    old = modules.ring.Form(degree=256, rank=key, bits=132, base=216, lanes=1)
    return [v / 1e6 for v in modules.total(f, "samples", keys)] + [sampled.store(old, keys) / 1e6]


if __name__ == "__main__":
    ok, mp.mp.prec = True, 500
    print("1. Lemma I3, summed exactly: width, values | largest ratio less one | bound | offsets are distributions")
    for h, j in ((5.0, 1), (6.0, 2), (8.0, 3)):
        got, rising = exact(h, j)
        ok = ok and rising and 0 < got <= inside(h, j) + two(-130)
        print("%.1f, %d | %s | %s | %s" % (h, j, mp.nstr(got, 4), mp.nstr(inside(h, j), 4), rising))
    print("   control: at width 8 one value would give %s, under the ratio for three" % mp.nstr(inside(8, 1), 3))
    ok = ok and inside(8, 1) < exact(8.0, 3)[0]
    print("   log2 of the factor for a value, less one: D_3.2 on one value %.1f; width 5 %.1f; 5.85 %.1f; on three values 15.7 %.1f, 16.05 %.1f" % tuple(
        L2(inside(*a)) for a in ((3.2, 1), (KEY, 1), (SECRET, 1), (15.7, 3), (16.05, 3))))
    print("   an engine key of width %.1f at rank 33: log2 nats for a store %.1f, bits at 2^10 stores %.2f; at the set-up's 3.6: %.0f bits" % (
        KEY, L2(33 * 256 * inside(KEY, 1)), 2**10 * 33 * 256 * inside(KEY, 1) / mp.log(2), 2**10 * 32 * 256 * inside(3.6, 1) / mp.log(2)))
    print("   singular matrices: log2 of 256/(Q - 1) %.1f, of 256/(P - 1) + 256/(Q - 1) %.1f, to the eighth power %.0f" % (
        L2(256 / mp.mpf(sampled.Q - 1)), L2(256 / mp.mpf(sampled.P - 1)), 8 * L2(256.1 / mp.mpf(sampled.P - 1))))
    print("2. classes: name | bits of a slot | sigma_0 | log2 iota | error of the early test | fails | at the next cut")
    for x in CLASSES:
        bad, s0, iota = session(x)
        nxt = session(dict(x, t=x["t"] + 1))[0]
        ok = ok and not bad and bool(nxt)
        print("%s | %d | %.2f | %.2f | %.1f | %s | %s" % (x["name"], 132 - x["t"], s0, iota, fitter.early(x), bad or "none", nxt[0] if nxt else "none"))
    x = CLASSES[0]
    plants = dict(hard=15.2, nz=(18, 100 * 2**42), y=(23, 120 * 2**56), pm=(44, 70 * 2**115), Y=(37, 0), b1=170 * 2**140, X0=66 * 2**63, bW=2**108, zbits=72, m=55, dmax=3, L=6, gram=(60, 20))
    seen = {k: session(dict(x, **{k: v}))[0] for k, v in plants.items()}
    printed = [session(dict(y, hard=z["hard"], target=levers.bounds(y)[0]))[0] == ["iota at the new end"] for y, z in zip(levers.CLASSES[:3], CLASSES)]
    ok = ok and all(seen.values()) and all(printed)
    print("   controls: %d of %d changed constants of A* fail a condition; the printed classes A to C fail at the new end: %s" % (sum(map(bool, seen.values())), len(seen), all(printed)))
    print("3. own secrets: form | sigma_0 | log2 iota of a party's run | fails")
    for name, c, h in (("printed", sampled.C, None), ("rank 43", ONE, None), ("rank 44", dict(ONE, rank=44), None), ("stock secret", OWN, SECRET), ("the same at rank 44", dict(OWN, rank=44), SECRET), ("stock secret, read at 3.2", OWN, None)):
        bad, s0, iota = own(c, h)
        ok = ok and not bad
        print("%s | %.2f | %.2f | %s" % (name, s0, iota, bad or "none"))
    seen = [own(dict(OWN, **{k: v}), SECRET)[0] for k, v in (("leaf", (2, 15)), ("leaf", (1, 18)), ("diff", 14), ("key", 24))] + [own(OWN, 5.5)[0], own(sampled.C, SECRET)[0]]
    ok = ok and all(seen)
    print("   controls: %d of %d changes fail a condition" % (sum(map(bool, seen)), len(seen)))
    print("4. set-up on modules, on samples, 17 of 25: end | MB sent; received; store | bits over ML-DSA-65 after one set-up and at 2^10, in gates; Core; Rough; quantum sieve")
    over = lambda key, hops: "; ".join("-" if a is None else "%+.1f, %+.1f" % (a - b - math.log2(hops), a - b - math.log2(hops) - 10) for a, b in zip(PRICE[key], STOCK))
    K, seeded = sampled.Keys, lambda r: 2 * r + 9 * 22
    control = setup(32, 18, K()), setup(32, 32, K())
    ok = ok and [round(v, 1) for v in control[0][:2] + control[1][:2]] == [27.5, 47.0, 30.3, 55.8]
    for name, cost, ends in (
            ("three instances (control, printed 28; 47)", control[0], [(("3.2", "3.2", 132, 32), 1), (("signs", "3.2", 132, 32), 1), (("3.2", "185000", 176, 39), 9), (("3.2", "2^61", 132, 18), seeded(32))]),
            ("two (control, printed 30; 56)", control[1], [(("3.2", "3.2", 132, 32), 1 + seeded(32)), (("3.2", "185000", 176, 39), 9)]),
            ("one, rank 43", setup(43, 43, K(rank=43)), [(("3.2", "3.2", 176, 43), 10 + seeded(43))]),
            ("one, rank 44", setup(44, 44, K(rank=44)), [(("3.2", "3.2", 176, 44), 10 + seeded(44))]),
            ("one, rank 40, two moduli", setup(40, 40, K(rank=40)), [(("3.2", "3.2", 162, 40), 10 + seeded(40))]),
            ("sums of stock values (not priced; figures for errors from U2)", setup(33, 33, K(rank=43, diff=15, key=25, draws=3), True), [(("U2", "U2", 132, 33), 1 + seeded(33)), (("U2", "U2", 176, 43), 9)]),
            ("sums of stock values, one instance, rank 44 (the same)", setup(44, 44, K(rank=44, diff=15, key=25, draws=3), True), [(("U2", "U2", 176, 44), 10 + seeded(44))])):
        print("%s | %.1f; %.1f; %.0f | %s" % (name, *cost, " || ".join("%s: %s" % (k, over(k, h)) for k, h in ends)))
    fits = {r: [(t, n) for n in range(2, 33) for t in range(2, n + 1) if not holds(replace(high(r), parties=n, signers=t))] for r in (40, 43, 44)}
    plain = holds(modules.Form(key=43, aux=43, **modules.HIGH))
    ok = ok and holds(modules.Form(key=35, aux=35, **modules.HIGH))
    ok = ok and not plain and all(t > 26 for r in (43, 44) for t, _ in fits[r])
    print("   scaled constants of the set-up, sizes 2 <= T <= N <= 32 that fail, by the least T: %s; control, the second column unscaled holds at rank 43: %s" % ({r: min([t for t, _ in x], default=None) for r, x in fits.items()}, plain))
    sizes, odd = [(t, n) for n in range(2, 33) for t in range(2, n + 1)], lambda x: "%d * 2^%d" % (x // (x & -x), (x & -x).bit_length() - 1)
    show = lambda f: "y %s, bounds %s, g g' g'' %s, w %s" % ([(c[0], odd(c[1])) for c in f.y], [odd(b) for b in f.bound], [(c[0], odd(c[1])) for c in f.cover], (f.lift[0], odd(f.lift[1])))
    for r in (43, 44):
        print("   Theorem I2 at rank %d: %s; least log2 sigma_0 on noise %.1f" % (r, show(high(r)), min(min(modules.conditions(replace(high(r), signers=t, parties=n))["e0"].values()) for t, n in sizes)))
    for r in (33, 44):
        f = wide(r)
        factor = lambda t, n: float(mp.e ** (modules.conditions(replace(f, signers=t, parties=n))["shifts"] + (n - t + 1) * 1024 * two(stock(replace(f, signers=t, parties=n))) + 0.005))
        printed = math.exp(0.1 + 31 * 1024 * 2 ** (-18.3 if r == 33 else -17.6) + 0.005)
        ok = ok and max(factor(t, n) for t, n in sizes) < printed < (1.23 if r == 33 else 1.31)
        print("   Corollary I4 at rank %d: %s; least log2 sigma_0 on noise %.1f; the factor eta_W e^iota_X at the cap %.3f at worst, %.3f at 17 of 25, %.3f by the printed bounds" % (
            r, show(f), min(min(modules.conditions(replace(f, signers=t, parties=n))["e0"].values()) for t, n in sizes), max(factor(t, n) for t, n in sizes), factor(17, 25), printed))
        bad, most = [x for x in sizes if not holds(replace(f, signers=x[0], parties=x[1]), 22.0 if f.key == 33 else 22.2)], max(stock(replace(f, signers=t, parties=n)) for t, n in sizes)
        ok = ok and not bad and most < (-18.3 if r == 33 else -17.6) and all(modules.conditions(replace(f, signers=t, parties=n))["s0"]["secrets"] > 6.2 for t, n in sizes)
        print("   pieces of width 13.2 at rank %d: sizes that fail %s; log2 nats for a run %.2f; noise %s, cut %d, step %d, cut of products %d" % (r, bad, most, (f.noise[0], odd(f.noise[1])), f.cut, f.step, f.open_cut))
    f, big = wide(33), dict(parties=32, signers=2)
    seen = [not holds(replace(f, **big, lift=(11, 199 * 2**22)), 22.3), not holds(replace(f, parties=32, signers=32, step=86), 22.3), not holds(replace(f, cut=64), 22.3),
            stock(replace(f, **big, y=((4, 400), *f.y[1:]))) > -17.6, stock(replace(f, **big, small=4.2)) > -17.6]
    ok = ok and all(seen)
    print("   controls on these constants that fail a condition: %d of %d" % (sum(seen), len(seen)))
    old = modules.ring.Form(degree=256, rank=32, bits=132, base=216, lanes=1)
    print("   GB of streams for the keys: printed %.0f, rank 43 %.0f, with wider leaves %.0f; products of ring elements for a sample: rank 32 %d, rank 43 %d" % (
        *[sampled.streams(old, k) / 1e9 for k in (K(), K(rank=43), K(rank=43, draws=3))], 32 * 33, 43 * 44))
    part = lambda r, k: modules.parts(high(r) if r > 35 else modules.Form(key=r, aux=r, **modules.HIGH), "samples", k)
    a, b = part(32, K()), part(43, K(rank=43))
    print("   from two instances to one, MB more sent; received: in all %.1f; %.1f, square and shares %.1f; %.1f" % (*[sum(b[x][i] - a[x][i] for x in a) / 1e6 for i in (0, 1)], *[sum(b[x][i] - a[x][i] for x in ("square", "shares")) / 1e6 for i in (0, 1)]))
    print("   tables of offsets to 480 bits, at most 2^25 entries: log2 error of a draw %d; of the 2^22 draws of a set-up run %d; two more rows at 17 signers %.1f kB" % (25 - 480, 22 + 25 - 480, 2 * 31 * 16.5 * 16 / 1e3))
    print("5. first signature with the levers, kB sent; received (rounds): row | printed classes | classes with a star")
    cells = lambda no, most: sized.show(sized.best(sized.firsts(sized.by[no], True, js=range(1, 9), lever=(1, True)), most))
    often = lambda no: sized.show(sized.often(sized.by[no], 7.5, js=range(1, 6), lever=True))
    keep, out = levers.CLASSES, {}
    for name, cls in (("printed", keep), ("star", CLASSES[:3])):
        levers.CLASSES = cls
        out[name] = {no: (cells(no, most), often(no)) for no, most in ((68, 16), (54, 16), (56, 16), (49, 22))}
    levers.CLASSES = keep
    for no in out["star"]:
        print("%d | %s, often %s | %s, often %s" % (no, *out["printed"][no], *out["star"][no]))
    ok = ok and out["printed"][68][0].startswith("75; 136") and out["printed"][49][0].startswith("634; 371")
    print("all conditions and controls hold" if ok else "A CONDITION OR CONTROL FAILS")
    sys.exit(0 if ok else 1)
