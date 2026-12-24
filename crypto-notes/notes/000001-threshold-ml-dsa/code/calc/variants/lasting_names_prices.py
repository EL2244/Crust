#!/usr/bin/env python3
"""The figures of proofs/glaze-lasting-names.md and ideas/test-hidden/glaze-lasting-hardened.md: clean failures of single projections, the margin on samples, bytes of honest runs, records, complaints and disputes, the width of one party's masks, and the mean count of sessions when no one is named.
Run: python3 lasting_names_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

kB sent; received by one party for the first signature of a new set. Chances of honest and clean failures are for normal values.
Controls: with no change the counts return the printed prices of the bases, and most figures that the file bounds miss their bounds once a constant is changed. Some have no such control, the prices among them.
"""
import mpmath as mp
from scipy import optimize

import _lasting_samples as smp
import lasting_pool_rows as rows
import lasting_samples_prices as sampled
import lasting_samples_rows as srows
from lasting_late_prices import *

R, SIG, HASH64, NODE = engine.ROWS, {87: 4627, 65: 3309}, 64, 32
TAIL = stats.chi2.isf(2.0 ** -30, 48)
pair = lambda x: "%.0f; %.0f" % (x[0] / 1e3, x[1] / 1e3)
square = lambda r, n: rows.width(r["y"]) ** 2 + r["s"] ** 2 * n * (rows.width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12)


@functools.cache
def spectrum(n):
    """Eigenvalues of G G^T over 128^2 n, falling, for the draw with the largest one among five."""
    g = np.random.default_rng(n)
    return max((np.linalg.eigvalsh((lambda a: a @ a.T / n)(g.normal(size=(48, n))))[::-1] for _ in range(5)), key=lambda e: e[0])


def shape(r, n):
    """Variances of an honest z along these eigenvectors, in squared widths."""
    own = float(rows.width(r["y"]) ** 2 / square(r, n))
    return own + (1 - own) * spectrum(n)


def tail(x, lam, shift):
    """The chance that a sum of (root lam_i N_i + shift at i = 0)^2 passes x, by the saddle point."""
    a = np.zeros(48)
    a[0] = shift * shift
    if x <= lam.sum() + a[0]:
        return 1.0
    k = lambda t: (-0.5 * np.log(1 - 2 * t * lam) + t * a / (1 - 2 * t * lam)).sum()
    k1 = lambda t: (lam / (1 - 2 * t * lam) + a / (1 - 2 * t * lam) ** 2).sum()
    k2 = lambda t: (2 * lam ** 2 / (1 - 2 * t * lam) ** 2 + 4 * a * lam / (1 - 2 * t * lam) ** 3).sum()
    t = optimize.brentq(lambda u: k1(u) - x, 1e-12, (1 - 1e-9) / (2 * lam.max()))
    w, v = math.sqrt(2 * (t * x - k(t))), t * math.sqrt(k2(t))
    return float(stats.norm.sf(w + math.log(v / w) / w))


def p3(r, bound, n, s, f, runs=40000):
    """Some honest party fails K3, if f vectors of length root beta_1 point along the top eigenvector: a union below 0.002, else by draws."""
    lam, b = shape(r, n), float(bound / square(r, n))
    x = min(1.0, (s - f) * tail(b, (s - 1 - f) * lam, f * TAIL ** 0.5))
    if x < 0.002:
        return x
    z = np.random.default_rng(f).normal(size=(runs, s - f, 48)) * np.sqrt(lam)
    total = z.sum(1)
    total[:, 0] += f * TAIL ** 0.5
    return float((((total[:, None] - z) ** 2).sum(2).max(1) > b).mean())


def rush(r, bound, n, s, f, runs=100000):
    """K3 fails at a corrupt party. The total of the f vectors is fixed ahead, at its best length, and the other f - 1 cheaters see the honest sum before they take their part of it."""
    lam, b, one, best_ = shape(r, n), float(bound / square(r, n)), TAIL ** 0.5, 0.0
    z = np.random.default_rng(f).normal(size=(runs, 48)) * np.sqrt((s - f) * lam)
    x, y, far = z[:, 0], np.sqrt((z[:, 1:] ** 2).sum(1)), (f - 1) * one
    for a in np.linspace(max(f - 2, 0.05), f, 21) * one:
        t = (far * far - one * one + a * a) / (2 * a)
        most = (x + t) ** 2 + (y + max(far * far - t * t, 0) ** 0.5) ** 2
        u, v = np.hypot(x, y), np.hypot(x + a, y)
        most = np.where(np.hypot(far * x / u - a, far * y / u) <= one, np.maximum(most, (u + far) ** 2), most)
        most = np.where(np.hypot(a + one * (x + a) / v, one * y / v) <= far, np.maximum(most, (v + one) ** 2), most)
        best_ = max(best_, float((most > b).mean()))
    return best_


LATE17 = dict(R["late 256"], parties=17, t=55, b1=11 * 2 ** 142, X0=45 * 2 ** 63, pm=(44, 19 * 2 ** 117))
MAIN17 = dict(R["final"], parties=17, slots=4096, gram=(27, 20), y=(23, 21 * 2 ** 58), b1=39 * 2 ** 137, X0=121 * 2 ** 60, pm=(45, 205 * 2 ** 117), lg=(51, 53 * 2 ** 133))


def bad(r):
    """Conditions of lasting_pool_rows.py that fail, with the false decoding read at each size."""
    out = [x[0] for x in rows.figures("refit", r) if not x[3]]
    slip = lambda s: r["slots"] * mp.erfc(1 / (2 * mp.sqrt(2) * mp.sqrt(s * (rows.width(r["pm"]) / r["Q"]) ** 2 + s * (P * rows.two(-engine.bt(s))) ** 2 / 12)))
    return out + ["a false decoding at %d signers" % s for s in range(5, r["parties"] + 1) if slip(s) > 0.006][:1]


def under(name, r, fun):
    keep = dict(R[name])
    R[name].update({k: r[k] for k in ("t", "zbits")})
    out = fun()
    R[name].update(keep)
    return out


tossed_ = lambda no: best(no, "late", merged=True, toss=True, rows=("late 256",))
main_ = lambda no, toss=False: best(no, "early", merged=True, toss=toss, trees=(False,))
samples_ = lambda no: sampled.least(no)
small = lambda x: "%.0e" % x if x < 0.001 else "%.3f" % x

if __name__ == "__main__":
    checks = []
    check = lambda name, good: checks.append(good) or print("   %-4s %s" % ("ok" if good else "FAIL", name))
    print("0. Controls on the bases")
    for name, x, want in (("samples, row 142", samples_(142), "149; 185"), ("late, tossed", tossed_(142), "217; 503"), ("main, no tree", main_(142), "232; 693"), ("main, tossed, no tree", main_(142, True), "221; 518"),
                          ("samples, row 147", samples_(147), "95; 129"), ("late, tossed, row 147", tossed_(147), "150; 365"), ("main, tossed, no tree, row 147", main_(147, True), "158; 379")):
        check("%s gives %s (printed %s)" % (name, pair(x[0]), want), pair(x[0]) == want)
    print("1. beta_1 is %.1f squared widths of an entry of z, at the slots n of the session. An honest z is longer with 2^-30 if all variances are equal, and on the spectrum of G G^T with %s" % (
        TAIL, ", ".join("2^%.1f (%s, %d)" % (log2(tail(TAIL, shape(R[a], n), 0)), a, n) for a, n in (("late 256", 2304), ("late 256", 3840), ("late 256", 16384), ("final", 3072)))))
    print("   clean failures of K3, along the top eigenvector: constants, slots, signers | the top variance over the mean | f = 0 to 8")
    got = {}
    for what, r, bound, cases in (("late", R["late 256"], 31 * R["late 256"]["b1"], ((16384, 17), (3840, 17), (4352, 17))),
                                  ("main", R["final"], 31 * R["final"]["b1"], ((16384, 17), (3072, 17))),
                                  ("late, refit", LATE17, 16 * LATE17["b1"], ((16384, 17),)), ("main, refit", MAIN17, 16 * MAIN17["b1"], ((4096, 17),))):
        for n, s in cases:
            got[what, n, s] = [p3(r, bound, n, s, f) for f in range(9)]
            print("   %s, %d, %d | %.2f | %s" % (what, n, s, shape(r, n)[0] / shape(r, n).mean(), ", ".join(map(small, got[what, n, s]))))
    check("LP's constants at 16,384 slots: under 0.002 at f = 3, over 0.3 at f = 4", max(got[a, 16384, 17][3] for a in ("late", "main")) < 0.002 and got["late", 16384, 17][4] > 0.3)
    check("late at 3,840 slots: under 0.01 at f = 8, and over it at 4,352", got["late", 3840, 17][8] < 0.01 < got["late", 4352, 17][8])
    waits = [(rush(r, bound, n, 17, f), got[what, n, 17][f]) for what, r, bound, n, f in (
        ("late", R["late 256"], 31 * R["late 256"]["b1"], 16384, 3), ("late", R["late 256"], 31 * R["late 256"]["b1"], 16384, 4), ("late", R["late 256"], 31 * R["late 256"]["b1"], 3840, 8),
        ("main", R["final"], 31 * R["final"]["b1"], 3072, 4), ("late, refit", LATE17, 16 * LATE17["b1"], 16384, 8), ("main, refit", MAIN17, 16 * MAIN17["b1"], 4096, 8))]
    check("at a corrupt party, a play that waits for the honest vectors stays under p_3 (late at 16,384 slots and f = 3 and 4, late at 3,840 and 8, main at 3,072 and 4, the refits at 8): %s; with one more cheater at 16,384 slots it passes p_3(3)" % ", ".join(
        "%.5f against %s" % (u, small(v)) for u, v in waits), all(u <= v for u, v in waits) and rush(R["late 256"], 31 * R["late 256"]["b1"], 16384, 17, 4) > waits[0][1])
    for what, r, name in (("late, refit", LATE17, "late 256"), ("main, refit", MAIN17, "final")):
        check("%s: under 0.01 at f = 8, and over it with B_3 less a tenth" % what, got[what, r["slots"], 17][8] < 0.01 < p3(r, 16 * r["b1"] * 9 // 10, r["slots"], 17, 8))
        worse = [dict(r, X0=r["X0"] * 9 // 10), dict(r, b1=r["b1"] * 5 // 4), dict(r, pm=(r["pm"][0] - (name == "final"), r["pm"][1] // (8 if name == "final" else 2)))] + ([dict(r, lg=(50, r["lg"][1] // 64))] if name == "final" else [dict(r, t=57)])
        check("%s: all conditions of LP hold, and each of four changed constants fails one" % what, not bad(r) and all(bad(x) or p3(x, 16 * x["b1"], x["slots"], 17, 8) > 0.01 for x in worse))
    a, b = tossed_(142)[0], under("late 256", LATE17, lambda: tossed_(142))[0]
    print("   the late refit adds %.2f; %.2f kB on row 142; slots of the pools: late tossed %s; main %s" % ((b[0] - a[0]) / 1e3, (b[1] - a[1]) / 1e3, *[", ".join("%d %d" % (no, d * up(f(no)[3], d)) for no in (141, 142, 143, 147, 203, 214)) for f, d in ((tossed_, 256), (main_, 1024))]))

    c = smp.C
    spread = mp.sqrt(rows.width(c["y"]) ** 2 + 1024 ** 2 * rows.width(c["e"]) ** 2)
    miss = lambda w: 2.001 * mp.e ** (-mp.mpf(w) ** 2 / 2 / spread ** 2)
    margin = lambda w: [rows.L2(miss(w))] + [rows.L2(miss(w) * v * 20 * 992) for v in (691, 577, 8207)]
    print("2. The margin on samples: wd | widths | log2 of a false key for a place and column | a session, a call and a set-up at the caps | shifts barred at P, Q | bits of counters at P, Q | other conditions that fail")
    for w in (47 * 10 ** 9, 72 * 10 ** 9):
        x = dict(c, W=w)
        f_ = srows.figures(x)
        bits_ = [srows.mean_counter(p, x)[0] for p in "PQ"]
        print("   %.0fe9 | %.2f | %.1f | %.2f, %.2f, %.2f | %s | %.3f, %.3f | %d" % (w / 1e9, w / spread, *margin(w), ", ".join("%d" % y[1] for y in f_ if y[0].startswith("shifts")), *bits_, sum(not y[3] for y in f_)))
    fits = lambda w: all(u < v for u, v in zip(margin(w), (-153, -129, -129, -125.9))) and all(y[3] for y in srows.figures(dict(c, W=w)))
    check("72e9 meets 2^-153, 2^-129 and 2^-125.9 and all conditions of LX; 70e9 and 2^38 do not", fits(72 * 10 ** 9) and not fits(70 * 10 ** 9) and not fits(2 ** 38))
    narrow, before = smp.COUNTER["Q"], samples_(142)[0]
    wide = smp.COUNTER["Q"] = ceil(100 * bits_[1]) / 100
    check("with %.2f bits at Q row 142 adds %.2f; %.2f kB, under 0.1" % (wide, *[(u - v) / 1e3 for u, v in zip(samples_(142)[0], before)]), max(u - v for u, v in zip(samples_(142)[0], before)) < 100)

    print("3. Honest runs: row | form | base (rounds) | names at the coordinator | at outsiders too, ML-DSA-87; sent with ML-DSA-65 | received more if each verifier gets all signatures")
    table = {}
    for no in (142, 147, 141, 143, 211):
        s = by[no].signers
        smp.COUNTER["Q"] = narrow
        plain = samples_(no)
        smp.COUNTER["Q"] = wide
        for form, was, x, calls in (("samples", plain, samples_(no), sampled.sign(no, True)[4]), ("late, tossed", tossed_(no), tossed_(no), signing(no, True, True)[4]), ("main", main_(no), main_(no), None), ("main, tossed", main_(no, True), main_(no, True), None)):
            again, more = (1 / (1 - fails(s, "main", x[3])), (s - 1) * (31 + 9) * 20) if calls is None else (1, 0)
            count = 2 * again if calls is None else 1 + calls
            own = table[no, form] = costs.add(x[0], [again * y for y in costs.add(costs.listed(s, HASH64 + 256), (more, more))] if calls is None else (0, 0))
            print("   %d | %s | %s (%.0f) | %s | %s; %.0f | %.0f" % (no, form, pair(was[0]), was[4], pair(own), pair((own[0] + count * SIG[87], own[1])), (own[0] + count * SIG[65]) / 1e3, count * (s - 1) * (SIG[87] + HASH64 * ceil(log2(s))) / 1e3))

    late_, big = setup.Form(degree=256, rank=32, bits=132, **setup.LATE), setup.Form(rank=10, bits=160, **setup.MAIN)
    o, path, k = 24, HASH64 * 5, smp.Keys()
    values = late_.tied + late_.lanes + 1 + c["setup_lanes"]
    diff, listed_, ctr = k.n * k.diff / 8, smp.sample("Q", values), ceil(values * wide / 8)
    record = dict(rows=HASH64 + 31 * 3 * HASH64, samples=HASH64 + 40 * 3 * HASH64 + 2 * HASH64)
    once, wider = (SIG[87] + o * path, o * (SIG[87] + path)), o * values * (wide - narrow) / 8
    print("4. The set-up at 25 parties adds %s kB on rows and %s on samples; a record holds %d B on rows and %d on samples" % (pair(once), pair([y + wider for y in once]), record["rows"], record["samples"]))
    kept = o * (record["rows"] + path + SIG[87]), o * (record["samples"] + path + SIG[87]), o * 20 * 11 * NODE, o * 20 * diff, o * ctr, o * listed_
    print("   the store grows by %.2f MB on rows; on samples by %.2f for records, %.2f for paths of trees, %.2f for shallow differences, %.2f for counters and %.2f for listed samples, from %.0f to %.0f MB" % (
        *[y / 1e6 for y in kept], smp.store(late_) / 1e6, (smp.store(late_) + sum(kept[1:])) / 1e6))

    from _lasting_rates import BYTE, stored
    SAMPLES = stored("glaze-lasting-levers", "cpu-party-setup", n=25)      # a set-up on samples, 48 directions
    print("5. A complaint: form | MB | GB of streams at the verifier, and again at the judge | seconds of one core, by _lasting_rates.py")
    for name, f_ in (("late", late_), ("main", big)):
        size, flow = record["rows"] + path + 2 * SIG[87] + 31 * 11 * NODE + 43 + f_.rows * 31 * f_.res, f_.rows * 31 * 2 ** 11 * f_.res
        print("   %s | %.2f | %.2f | %.1f, at the rate of the stored set-up" % (name, size / 1e6, flow / 1e9, flow * BYTE))
    print("   samples | %.2f | %.2f | %.1f, one of the 48 directions of the stored set-up" % ((record["samples"] + path + 2 * SIG[87] + 20 * 11 * NODE + 28 + 40 * diff + ctr + listed_) / 1e6, 20 * 96 * k.n * 16 * k.draws / 1e9, SAMPLES / 48))
    n_late, n_main, chain_ = 3840, 3072, 17 * 64 + 6 * (4 * HASH64 + path)
    row_, a_, b_ = by[142], tossed_(142), main_(142)
    seen = lambda x, form, g, tree: 5.5 * sum(late.shape(form, row_.chain, row_.comb, row_.k, x[1], g, tree)[1:])
    print("   toward an outsider a complaint also holds the head, the messages of the prover and the replies that its weights read: %.0f kB (early test), %.0f (Check) and %.0f (final test)" % (
        (SIG[87] + chain_ + (31 * up(48 + 6 * a_[2], 12) + 9 + 23) * 16.5 + 128) / 1e3,
        (SIG[87] + chain_ + (31 * up(48 + 6 * a_[2], 12) + 9 + 65) * 16.5 + 128 + seen(a_, "late", a_[2], True) + 5.5 * late.call_openings(row_.chain, row_.comb, True)) / 1e3,
        (SIG[87] + chain_ + (31 * 6 + 27 + 23) * 20 + 128 + n_main * 111 / 8 + seen(b_, "early", 0, False)) / 1e3))
    one_, all_ = 16 * 16.5 + SIG[87], 17 * 16 * 16.5 + SIG[87]
    print("   a dispute sends %.1f kB for one h and %.1f for all 17 under one signature (%.1f in the main form, %.0f with a signature for each h)" % (one_ / 1e3, all_ / 1e3, (17 * 16 * 20 + SIG[87]) / 1e3, 17 * one_ / 1e3))
    print("   an outsider reads %.0f kB for the test of one sender in a dispute (late), %.0f (main, early test), %.0f for an opened pad key and %.1f MB for a sum of samples that the coordinator signed" % (
        (2 * SIG[87] + 16 * 16.5 + n_late * 75 / 8 + 438 + 23 * 16.5 + 96 + chain_) / 1e3, (2 * SIG[87] + 16 * 20 + n_main * 106 / 8 + 432 + 23 * 20 + 96 + chain_) / 1e3,
        (2 * SIG[87] + 16 * 16.5 + record["rows"] + path + 32 + chain_) / 1e3, (17 * n_late * 75 / 8 + SIG[87] + 17 * HASH64) / 1e6))
    print("   refused or spoiled tags: %.0f and %.0f kB sent in five and seven rounds, and %.2f and %.2f MB received beside eight cheaters" % (*[u * SIG[87] / 1e3 for u in (5, 7)], *[8 * u * (SIG[87] + path) / 1e6 for u in (5, 7)]))
    part = dict(products=n_main * 20, tosses=2 * (64 + 16 * 32), claims=4 * 20, test=16 * (23 * 20 + 96), values=16 * ((12 + 4 + 2) * 20 + 3 * 5.5), signatures=2 * SIG[87])
    print("   the review sends %.0f kB at 3,072 slots, or %.0f toward outsiders: %s" % (sum(part.values()) / 1e3, (sum(part.values()) + SIG[87]) / 1e3, ", ".join("%s %.1f" % (a, b / 1e3) for a, b in part.items())))

    late_sum = rows.L2(rows.width(R["late 256"]["pm"]) * mp.sqrt(3840))
    check("late, degree 256: the masks pm of one party under weights of size 1 sum to the width 2^%.1f at 3,840 slots, over Q / 2 = 2^131" % late_sum, late_sum > 131)

    mean_ = lambda f, N=25, T=17: (math.comb(N, T) / math.comb(N - f, T) + 1) / 2
    print("6. With no names, sessions in the mean, at least (proofs/cheaters.md, Proposition 4), 17 of 25 beside 1 to 8 cheaters: %s" % ", ".join("{:,.0f}".format(mean_(f)) for f in range(1, 9)))
    check("one, three and eight give 2, 21 and 540,788", [round(mean_(f)) for f in (1, 3, 8)] == [2, 21, 540788])
    x, r_ = main_(142), by[142]
    pool_ = pool_of(r_, "early", x[1], 0, False, True, False, "late 256")[0][0] + r_.k * (352 * r_.fmt.k + 5.5) + 96 + 16 * 40 * 20 + 320
    start, _, call = late.first_rounds("early", r_.chain, 6, 4, False, False)
    lost = pool_ + 17 * 16 * 20 + SIG[87] + sum(part.values())
    print("   a pool that fails at the final check sends %.2f MB in %d rounds with dispute and review; at a quarter for each name, eight cheaters spoil 32 pools in the mean: %.0f MB and %d rounds" % (lost / 1e6, start - call + 7, 32 * lost / 1e6, 32 * (start - call + 7)))
    print("%d checks, %d failed" % (len(checks), checks.count(False)))
    sys.exit(0 if all(checks) else 1)
