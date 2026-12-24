#!/usr/bin/env python3
"""Prices and figures for proofs/glaze-lasting-adaptive.md and proofs/glaze-lasting-samples-adaptive.md: Glaze on a lasting engine key under adaptive corruption.
Run: python3 lasting_falls_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

kB or MB sent; received by one party. Logarithms are base 2. No lattice instance is priced here.
Controls: the counts return the printed first signatures and set-ups of the lasting pool and of samples, and most checks have a changed form that fails.
"""
import random

import mpmath as mp

import glaze_late_coins as coins
import lasting_samples_levers as levers
import lasting_samples_rows as own
from glaze_late_prices import radius
from lasting_pool_rows import weights, width
from lasting_samples_prices import *

failed = []
cell = lambda x: "none" if x is None else "%.0f; %.0f (%.1f)" % (x[0][0] / 1e3, x[0][1] / 1e3, x[4])
mb = lambda x: "%.1f; %.1f" % (x[0] / 1e6, x[1] / 1e6)
lg = lambda *t: max(t) + log2(sum(2 ** (x - max(t)) for x in t))
guess = lambda t, n, f: log2(math.comb(n, f) / math.comb(t - 1, f))
plain = lambda no, **k: best(no, "late", merged=True, rows=("late 256",), **k)
six = lambda no, rule=0.99: levers.run(by[no], rule=rule, carries=True, cross=True, classes=True, sums=True, ahead=True, hashed=1)
form = lambda rank, **k: setup.Form(degree=256, rank=rank, bits=132, **dict(setup.LATE, **k))


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def sealed(no, every=False, rule=0.99):
    """What the late form adds to a first signature: a string, gates and their sums, roots and paths over private parts, listed commitments, longer seeds, and the radius.
    Each round is a node. Five requests of a session and that of an answer hold private parts; with every, all requests hold a root and a path."""
    r, x, (_, p, f, blocks, calls) = by[no], plain(no, rule=rule), signing(no, False, True)
    s, rad, pools = r.signers, radius(r, 48, 64), 1 if rule else 1 / signs(x[1], x[2], p, f)
    parts = dict(strings=(64 * pools, 64 * s * pools), gates=(32 * (s - 1) * x[4], 32 * (x[4] - pools)), roots=(0, 64 * (1 + ceil(log2(s))) * (x[4] - pools if every else 5 * pools + calls)),
                 lists=(0, 64 * s * blocks), seeds=(32 * pools + 32 * blocks, 32 * s * (pools + calls)), radius=(1e3 * rad[0], 1e3 * rad[1]))
    return x, parts, costs.add(x[0], *parts.values())


def phi(f, k, b=11, columns=31):
    one = (1 + 2.0 ** -b) ** columns
    return min(1 + k * (one ** f - 1), k ** (1 / b) * (1 + one ** b) ** (f / b))


def back(f):
    """The exponent of Lemma T3 forward, and back from the redrawn game to the real one."""
    whole, tied = setup.lengths(f)
    top, sw, sy = 2 ** (f.e - 1), setup.width(f.wide), setup.width(f.lane)
    x1, x2, x3 = whole / sw, top * tied * sqrt(f.lanes + 2 * sqrt(98 * f.lanes) + 196) / sy, top * tied * sqrt(f.lanes * f.tied) / sy
    part, reach = lambda x, most: 14 * x + 1.5 * most ** 2, lambda most, dim: (sqrt(dim) + 14 + most) * most
    return 2 ** setup.conditions(f)["iota"], part(x1, x1) + part(x2, x3) + (reach(x1, f.dealt) + reach(x3, f.lanes)) ** 2 / 2, x1, x2, x3


def direction(cosine, scale=4096, side=1.01):
    """A lower bound on the min-entropy of a rounded direction, given its cosine with one fixed vector. The directions with this cosine form a sphere of dimension 255.
    Its part in a cube has at most the area of the boundary of the cube's section, 514 faces of at most sqrt(2) side^255 each."""
    rho = scale * sqrt(1 - cosine ** 2)
    return float(mp.log(2 * mp.pi ** 128 / mp.gamma(128), 2)) + 255 * log2(rho / side) - log2(514 * sqrt(2))


if __name__ == "__main__":
    base = form(32)
    seen = [cell(plain(142, toss=True)), cell(least(142)), mb(setup.total(base)), setup.store(base) / 1e6, mb(smp.total(base)), smp.store(base) / 1e6]
    check(seen[0].startswith("217; 503") and seen[1].startswith("149; 185") and seen[2] == "37.4; 24.3" and round(seen[3]) == 19 and seen[4] == "45.9; 36.4" and round(seen[5]) == 38 and not cell(plain(142)).startswith("217"),
          "controls: first signatures %s and %s, set-ups %s MB with a store of %.1f and %s with %.1f (printed 217; 503, 149; 185, 37; 24; 19 and 46; 36; 38)" % tuple(seen))

    check(cell(six(142)).startswith("115; 159"), "control: the six levers give %s on row 142 (printed 115; 159)" % cell(six(142)))

    print("1. A first signature, chance 0.99: row | plain | tossed | tossed, repeated | samples | samples, no tree | samples, repeated | six levers | six levers, repeated | the guess at f = T - 1")
    for no, n in ((142, 25), (149, 25), (203, 25), (221, 25), (147, 19), (211, 10), (214, 25)):
        r = by[no]
        print("%d %s | %s | %.1f" % (no, r.name, " | ".join(map(cell, (plain(no), plain(no, toss=True), plain(no, toss=True, rule=None), least(no), least(no, trees=(False,)), least(no, rule=None), six(no), six(no, None)))), guess(r.t, n, r.t - 1)))

    print("2. Set-ups at higher ranks, 17 of 25: form | MB | store | ciphertexts, pairs, largest row | log2 iota, all lanes, tie, masks | GB of streams | conditions at 17 of 25; for all T <= N <= 32")
    forms = [("late, 256, rank %d" % k, form(k)) for k in range(32, 40)] + [("late, 1,024, rank %d" % k, setup.Form(rank=k, bits=132, **setup.LATE)) for k in (8, 9)]
    forms += [("main, rank %d" % k, setup.Form(rank=k, bits=160, **setup.MAIN)) for k in (10, 11)] + [("main, rank 11, 52 lanes", setup.Form(rank=11, bits=160, **dict(setup.MAIN, lanes=52)))]
    everywhere = lambda f: all(setup.conditions(replace(f, parties=n, signers=t))["holds"] for n in range(4, 33) for t in range(2, n + 1))
    for name, f in forms:
        c, x = setup.conditions(f), setup.layout(f)
        print("%s | %s | %.1f | %d, %d, %d | %.1f, %.1f, %.2f, %.2f | %.0f | %s; %s" % (name, mb(setup.total(f)), setup.store(f) / 1e6, x[0], x[1], x[4], c["iota"], c["lanes"], c["tie"], c["masks"], setup.streams(f) / 1e9, c["holds"], everywhere(f)))
    check(all(everywhere(form(k)) for k in range(32, 39)) and not setup.conditions(form(39))["holds"] and setup.conditions(form(39))["masks"] < -81.9,
          "the late form holds as printed up to rank 38; at rank 39 only the term 2^-82 of the masks moves, to 2^%.2f" % setup.conditions(form(39))["masks"])
    print("   samples: own rank | MB and store on the engine's rank 32; 35; 36 | conditions of Lemmas X1 to X7 that fail, prices left aside")
    kept = lambda k: [x[0] for x in own.figures(dict(smp.C, rank=k)) if not x[3] and "priced" not in x[0]]
    for k in range(39, 46):
        print("   %d | %s | %s" % (k, "; ".join("%s, %.1f" % (mb(smp.total(form(e), smp.Keys(rank=k))), smp.store(form(e), smp.Keys(rank=k)) / 1e6) for e in (32, 35, 36)), kept(k) or "none"))
    check(not any(kept(k) for k in range(39, 46)) and bool(kept(48)), "samples hold at own ranks 39 to 45; control, rank 48 fails: %s" % kept(48)[0])
    small_ = lambda k: form(k, parties=19, signers=13)
    print("   13 of 19, ranks 32, 34, 35: %s; samples on rank 34 with own rank 41: %s, %.1f" % ("; ".join("%s, %.1f" % (mb(setup.total(small_(k))), setup.store(small_(k)) / 1e6) for k in (32, 34, 35)),
          mb(smp.total(small_(34), smp.Keys(rank=41))), smp.store(small_(34), smp.Keys(rank=41)) / 1e6))

    print("3. The late form with the plain proof and a merged block: row | late check as printed | under falls | with a root at every node | pools repeated: as printed; under falls | added, kB, by part")
    for no in (221, 203, 211, 214):
        (x, parts, whole), most, again = sealed(no), sealed(no, True)[2], sealed(no, rule=None)
        print("%d %s | %s | %.0f; %.0f | %.0f; %.0f | %s; %.0f; %.0f | %s" % (no, by[no].name, cell(x), *[y / 1e3 for y in (*whole, *most)], cell(again[0]), *[y / 1e3 for y in again[2]],
              ", ".join("%s %.1f; %.1f" % (a, u / 1e3, v / 1e3) for a, (u, v) in parts.items())))
    check(all(1.01 < sealed(no)[2][0] / sealed(no)[0][0][0] < 1.05 and sealed(no, True)[2][1] / sealed(no)[0][0][1] < 1.03 for no in (221, 203, 211, 214)), "the late form adds 1 to 5% to the bytes sent and under 3% to those received")

    print("4. The guess, log2 of C(N, f) / C(T - 1, f): T of N | f = T - 1 | T - 2 | T - 3 | the sum over all sets of under T")
    for t, n in ((7, 10), (13, 19), (17, 25)):
        print("%d of %d | %s | %.1f" % (t, n, " | ".join("%.1f" % guess(t, n, t - j) for j in (1, 2, 3)), log2(sum(math.comb(n, c) for c in range(t)))))
    N, T, m, RS, RUN, g, p, q = 25, 17, 9, 10, 64, guess(17, 25, 16), log2(P), 132
    f9, f25, f32 = phi(16, m * 2 ** RS), phi(24, 2 ** RS), phi(31, 2 ** RS)
    tie, wide_tie = setup.conditions(base)["tie"], setup.conditions(replace(base, signers=25))["tie"]
    print("   phi at the cap: static %.2f; for one named verifier beside 24 and 31 corrupt provers %.2f, %.2f" % (f9, f25, f32))
    print("   terms at 17 of 25, 2^10 set-ups, 2^64 runs (in the union, of each party), 2^72 attempts, R = 1: term | static | times the guess | as a union over verifiers or pairs")
    once = [("digits, rows", RS + log2(m * 16) - 99, RS + log2(N * 24) - 99), ("digits, samples", RS + log2(m * 16) - 100, RS + log2(N * 24) - 100),
            ("early test of all runs, rows", RUN + log2(f9) - 131.2, RUN + log2(N * f25) - 131.2), ("the same on samples", RUN - 131.2, RUN + log2(N) - 131.2),
            ("the same in classes A to C", RUN - 128.4, RUN + log2(N) - 128.4),
            ("tossed lanes, 64 groups a run", RUN + 6 + log2(f9) - 3 * p, RUN + 6 + log2(N * f25) - 3 * p), ("early test and tossed lanes, two groups", lg(RUN + log2(f9) - 131.2, RUN + 1 + log2(f9) - 3 * p), lg(RUN + log2(N * f25) - 131.2, RUN + 1 + log2(N * f25) - 3 * p)),
            ("early test after one set-up, rows", RUN + log2(phi(16, m)) - 131.2, RUN + log2(N * phi(24, 1)) - 131.2), ("the same with tossed lanes, two groups", lg(RUN + log2(phi(16, m)) - 131.2, RUN + 1 + log2(phi(16, m)) - 3 * p), lg(RUN + log2(N * phi(24, 1)) - 131.2, RUN + 1 + log2(N * phi(24, 1)) - 3 * p)), ("tossed lanes, two groups a run", RUN + 1 + log2(f9) - 3 * p, RUN + 1 + log2(N * f25) - 3 * p), ("engine of set-ups, 2^-130.7 a run", RS + log2(m) - 130.7, RS + log2(N) - 130.6),
            ("the tie", RS + log2(m) + tie, RS + log2(N) + wide_tie), ("tails of lift and claims", RS + log2(3) - 98 / math.log(2), None), ("runs of transfers", RS + log2(m * N) - 158, RS + log2(N * N) - 158),
            ("long tags, samples", RS + log2(m) - 104, RS + log2(N) - 104), ("links, Q_a P^-4", 72 - 4 * p, None), ("the core's terms over attempts", -89.6, None), ("finite draws", 72 - 299, None)]
    calls_ = [("false proof, plain and merged", MERGED[2], MERGED[2]), ("false proof, tossed and merged", -194.9, -194.9), ("false proof, tossed with key blocks", -194.26, -194.26), ("false proof, samples", -195.8, -195.8),
              ("hashed lanes of Check, rows", log2(m * f9) - 219.4, log2(N * f25) - 219.4), ("the same on samples", log2(m) - 219.4, log2(N) - 219.4), ("weights of five lanes", -214.5, log2(N) - 214.5),
              ("keys of runs of transfers", RS + log2(5 * m * N) - 216, RS + log2(5 * N * N) - 216), ("D of a base transfer", 1 - 5 * p, 1 - 5 * p + log2(N)), ("hidden leaves", -254, None), ("seeds and pieces of set-ups", -253, None), ("hashed projections", -193.5, log2(N) - 193.5),
              ("salts and own positions", -242.4, None), ("keys of a deal", -246, None)]
    for title, rows in (("   once", once), ("   per hash call", calls_)):
        print(title)
        for name, a, b in rows:
            print("   %s | %.1f | %.1f | %s" % (name, a, a + g, "none" if b is None else "%.2f" % b))
    pick = lambda *names: [x for x in calls_ if x[0] in names or x[0] in ("weights of five lanes", "keys of runs of transfers", "D of a base transfer", "hidden leaves", "seeds and pieces of set-ups", "salts and own positions", "keys of a deal")]
    for name, rows in (("plain", pick("false proof, plain and merged", "hashed lanes of Check, rows")), ("tossed", pick("false proof, tossed and merged")), ("samples", pick("false proof, samples", "the same on samples"))):
        sums = lg(*[x[1] for x in rows]), lg(*[x[1] + g for x in rows]), lg(g - 215, *[x[1] + g if x[2] is None else x[2] for x in rows])
        print("   sum per hash call, %s: static %.1f; all under the guess %.1f; local terms first, with rows of honest pairs at 2^-215 under the guess, %.1f" % (name, *sums))
    print("   event b in all %.1f; the statistical terms of the walk, times twice the guess, %.1f" % (lg(RS + log2(N) - 130.6, RS + log2(N) + wide_tie), 1 + g + lg(RS + log2(m) - 129.6, log2(5 * 2 ** RS + 1) - 98 / math.log(2), RS + log2(m * N) - 158, RUN - 248)))
    print("   with 240 base transfers in place of 216 the keys of runs stand at %.1f under the guess, for %.2f MB more in the set-up" % (RS + log2(5 * m * N) - 240 + g, (setup.total(form(32, base=240))[0] - setup.total(base)[0]) / 1e6))

    print("   bits over ML-DSA-65 (203.8 in gates), from the estimator's figures as given: instance | figure | under the guess, one set-up | at 2^10 set-ups, with the factor on stores for the lasting key | the same for a walk there and back")
    named = dict(forms)
    for name, given, hops in (("late, 256, rank 32", 217.2, 1), ("late, 256, rank 35", 240.4, 1), ("late, 1,024, rank 9", 248.3, 1), ("main, rank 10", 225.7, 1), ("main, rank 11", 251.3, 1), ("own, rank 39", 222.9, m), ("own, rank 42", 242.6, m), ("own, rank 43", 249.3, m)):
        left, (a, b) = given - 203.8 - g - log2(hops), back(named.get(name, named["late, 256, rank 35"]))[:2]
        print("   %s | %.1f | %.1f | %.1f | %s" % (name, given, left, left - RS - 2 ** RS * a / math.log(2), "%.1f; %.1f" % (left - 1, left - 1 - RS - 2 ** RS * (a + b) / math.log(2)) if name.startswith("late") else "none"))
    print("   at the cap in Core and Rough: rank 35 %.1f, %.1f; own rank 42 %.1f" % tuple(x - 181.0 - g - h - RS - 2 ** RS * back(named["late, 256, rank 35"])[0] / math.log(2) for x, h in ((216.1, 0), (214.1, 0), (217.0, log2(m)))))
    print("   a key at (0.7, 0.5), from the printed 227.0, 217.2 and 204.1 less a loss of 0.5: %.1f, %.1f, %.1f" % (227.0 - 203.8 - 0.5 - g, 217.2 - 181.0 - 0.5 - g, 204.1 - 181.0 - 0.5 - g))
    print("   the core on groups, from the printed +38.6 and +17.8: wider %.1f; narrower %.1f, with one fall fewer %.1f, at 13 of 19 %.1f" % (38.6 - g, 17.8 - g, 17.8 - guess(17, 25, 15), 17.8 - guess(13, 19, 12)))

    print("5. Lemma T3 back: form | log2 iota, forward; back | bits of both factors at 2^10 stores | log2 x1, x2, x3")
    for name, f in forms:
        a, b, *x = back(f)
        print("%s | %.2f; %.2f | %.2f | %.1f, %.1f, %.1f" % (name, log2(a), log2(b), 2 ** 10 * (a + b) / math.log(2), *map(log2, x)))
    check(all(back(f)[1] < 1.25 * back(f)[0] for name, f in forms if name.startswith("late")) and back(replace(base, wide=(11, None)))[1] > 4 * back(base)[1], "back costs under 1.25 times forward in the late form; control, a narrower mask costs over four times as much")

    print("6. Shifts under P / 2 on masks, late form")
    for name in ("late 256", "late 1024"):
        x = engine.ROWS[name]
        a, b = P / 2 / float(width(x["pm"])), P / 2 / float(width(x["Y"]))
        tot = sqrt(2.0 ** 64 * (16384 * a * a + 64 * 5 * 32 * b * b))
        most = lambda ch: 155 * (sum(weights(ch[0])) + ch[1])
        noise = most(x["nz"]) + 2 ** (x["t"] - 1)
        side = 6 * 32 * x["bW"] + 128 * P / 2 * (x["X0"] + 2 * 6 * 128 * noise)
        share, dev = (2 * 32 * x["bW"] / P + 1) / x["Q"], sqrt(float(width(x["Y"])) ** 2 + 16384 * P ** 2 / 12 * (float(width(x["nz"])) ** 2 + 4.0 ** x["t"] / 12))
        check(14 * tot + tot * tot < 2.0 ** -22 and log2(side) < 131 and share < 1 / P and sqrt(2) * x["bW"] / dev > 9 and not log2(side * 2 ** 10) < 131,
              "%s: x = 2^%.1f on pm and 2^%.1f on g, 2^%.1f over all runs, factor exp(2^%.1f); K9 on the total: sides 2^%.1f under 2^131, share of residues 2^%.1f under 1 / P, and the bound holds %.0f deviations at two signers"
              % (name, log2(a), log2(b), log2(tot), log2(14 * tot + tot * tot), log2(side), log2(share), sqrt(2) * x["bW"] / dev))
        print("      a shift moves the printed K9, whose bound leaves out the own mask, across its edge with chance up to 2^%.1f for a lane" % log2(P / 2 / (dev / sqrt(2) * sqrt(2 * math.pi))))
        print("      a total phase has a reading under X_0 + 6 |ph| = 2^%.2f, and two readings agree, since 12 times this lies under Q / 2" % log2(x["X0"] + 6 * 128 * noise))

    print("7. Samples: own rank | log2 of the secrets that the table can return | proofs after which a late draw fits no secret but with 2^-128")
    low, tail = direction(0.8), float(mp.log(mp.betainc(128, mp.mpf(1) / 2, 0, 1 - mp.mpf("0.64"), regularized=True), 2))
    for k in (39, 42, 43):
        count = k * 256 * log2(311)
        print("%d | %.0f | %d" % (k, count, ceil((count + 128) / low)))
    print("   new long keys toward 24 partners: %.1f MB of differences, so %.2f MB for each of 36 proofs" % (24 * 40 * 39 * 256 * 14 / 8e6, 24 * 40 * 39 * 256 * 14 / 8e6 / 36))
    rng = np.random.default_rng(1)
    e = rng.normal(size=(400000, 2))
    tiny = np.rint(40 * np.c_[np.full(400000, 0.6), 0.8 * e / np.linalg.norm(e, axis=1)[:, None]] @ np.linalg.qr(rng.normal(size=(3, 3)))[0])
    top = np.unique(tiny, axis=0, return_counts=True)[1].max() / 400000
    check(low > 2100 and tail < -128 and top < 6 * sqrt(2) / (2 * math.pi * 32) and top > 1 / (2 * math.pi * 32),
          "a direction has %.0f bits given a cosine of 0.8, which is passed with 2^%.0f (%.0f bits at 0.25); in three dimensions the largest mass %.4f lies under the like bound %.4f" % (low, tail, direction(0.25), top, 6 * sqrt(2) / (2 * math.pi * 32)))

    print("8. The draw at a late death, and messages first on the merged block")
    for c in (64, 128):
        e = np.sort(np.array(COMBS[c]) * UNIT)
        grid = np.linspace(0, LN2, 200001)
        near = sum(np.exp(x - y) * np.exp(-(grid - x) ** 2 / (2 * R1 * R1)) for y in (-LN2, 0, LN2) for x in e + y)
        check(near.max() / near.mean() < 2 ** 9 < 16 * near.max() / near.mean(), "comb of %d: a round is kept with 1 / %.0f in the mean over totals" % (c, near.max() / near.mean()))
    coins.WIDTH, rng = 25, random.Random(2)
    kinds = "p" * 1414 + "m" * 470 + "b" * 215
    b = coins.Block(84, 3, 5, 5, 21, 17, kinds + "s", rng)
    for t in range(5):
        b.lin[t][-1] = b.quad[t][-1] = 0
    w = coins.witness(b, rng)
    msg = b.simulate(b.targets(w))
    c, free = b.solve(msg, w)
    total_, sent_ = b.counts()
    false = w[:1500] + [(w[1500] + 1) % P] + w[1501:]
    check((b.nc, b.deg, b.layer) == (35, 82, 30) and b.prove(c, w) == msg and total_ - sent_ == free and b.prove(b.solve(msg, false)[0], false) != msg,
          "84 rows of 25, three layers of 35 columns: %d field values among the coins, %d sent, %d free; the prover returns all messages; polynomials of degree 29 that vanish at five points have dimension %d; control, a false witness misses"
          % (total_, sent_, free, b.layer - b.lp))
    print("FAILED: %d" % len(failed) if failed else "all checks hold")
    sys.exit(int(bool(failed)))
