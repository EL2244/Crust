#!/usr/bin/env python3
"""Constants and prices of proofs/glaze-lasting-quantum.md: Glaze on the lasting key at the wide level.
Run: python3 lasting_quantum_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; a few minutes)

kB sent; received by one party for the first signature of a new set, on the counts of lasting_late_prices.py and lasting_samples_levers.py.
Controls: with the narrow constants the count returns the printed 236; 687, 217; 503, 149; 185 and 115; 159 and both set-ups, the merged block misses its bound with one position, test, point or combination less, and the test on samples at 68 rows.
The factor of a run counts the masks of crosses, and the false mark counts the values of a session at six lanes. With five lanes both return the bounds of the narrow level.
"""
import _lasting_samples as smp
import lasting_late_prices as base
import lasting_pool_rows as rows
import lasting_samples_levers as lev
import lasting_samples_relation as rel
import lasting_samples_rows as xr
from lasting_late_prices import *

QM = engine.LATE["Q"]
summed_up = lambda e: log2(sum(2.0 ** (min(x, 0) + 230) for x in e)) - 230


def merged(s=25, beta=3, q=26, eta=19, rho=6, lp=6, m=82, short=-230.1, log_n=14, work=(8, 14)):
    size, e, _, shape = argument(743 + m + BITS, 400 + m, 27 + m * 26 / 8 + 32, s, beta, q, eta, log_n, work, short, rho, lp)
    return size + 16 * (nodes(q, 2 ** log_n) + 1), e, shape


def irreducible(f, p):
    """Rabin's test for a monic polynomial of degree 6, given by its lower coefficients."""
    def mul(a, b):
        c = [0] * 11
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                c[i + j] += x * y
        for i in range(10, 5, -1):
            for j in range(6):
                c[i - 6 + j] -= c[i] * f[j]
        return [x % p for x in c[:6]]

    def power(a, e):
        out = [1, 0, 0, 0, 0, 0]
        for bit in bin(e)[2:]:
            out = mul(mul(out, out), a) if bit == "1" else mul(out, out)
        return out

    def prime_to(b):
        a = f + [1]
        while any(b):
            while b[-1] == 0:
                b.pop()
            while len(a) >= len(b):
                t = a[-1] * pow(b[-1], -1, p) % p
                a = [(u - t * v) % p for u, v in zip(a, [0] * (len(a) - len(b)) + b)][:-1]
            a, b = b, a
        return len(a) == 1
    x, y = [0, 1, 0, 0, 0, 0], [[0, 1, 0, 0, 0, 0]]
    for _ in range(6):
        y.append(power(y[-1], p))
    return y[6] == x and all(prime_to([(u - v) % p for u, v in zip(y[i], x)]) for i in (2, 3))


WIDE = merged()
VALUES, ZED = 557 + 11, ceil(70 * 25 / 8)
SAMPLES = (lambda x: (x[0] + ZED + 32, x[1]))(smp.proof(VALUES, 4, field=6, lanes=6))
more = lambda x, y: (x[0] + y[0], x[1] + y[1])


def extras(r, b, blocks, calls, chance, toss=False):
    """What longer digests, seeds and secrets and the tossed name add beside the proof."""
    s, depth = r.signers, max(1, ceil(log2(r.k)))
    pool_ = more(costs.listed(s, (32 if toss else 16) * b + (64 if toss else 32)), (64, 64 * s))
    call = (16 * depth + 64 * toss, 16 * depth * (r.t - 1) + 32 * s + 64 * toss * s)
    return [w / chance + 32 * blocks * (i == 0) + calls * c for i, (w, c) in enumerate(zip(pool_, call))]


def priced(no, wide, rule=0.99, samples=True, **k):
    r, keep = by[no], (lev.PROOF, lev.MERGED)
    if wide:
        lev.PROOF, lev.MERGED = SAMPLES, WIDE
    x = lev.run(r, rule=rule, samples=samples, lanes=6 if wide else 5, **k)
    lev.PROOF, lev.MERGED = keep
    if x is None or not wide:
        return x
    _, p, f, blocks, calls = signing(no, False, True)
    return (more(x[0], extras(r, x[1], blocks, calls, 1 if rule else signs(x[1], x[2], p, f))), *x[1:])


def by_base(no, wide, form, toss, size=None, **k):
    """The tossed and the main form, on the count of lasting_late_prices.py."""
    keep = base.MERGED, base.MERGED_TOSSED, late.shape.__defaults__, late.call_openings.__defaults__
    if wide:
        base.MERGED, base.MERGED_TOSSED = WIDE, (size,)
        late.shape.__defaults__, late.call_openings.__defaults__ = (0, True, 6), (True, 6)
    signing.cache_clear()
    x = best(no, form, toss=toss, merged=True, rows=("late 256",), **k)
    _, p, f, blocks, calls = signing(no, toss, True)
    base.MERGED, base.MERGED_TOSSED, late.shape.__defaults__, late.call_openings.__defaults__ = keep
    signing.cache_clear()
    return (more(x[0], extras(by[no], x[1], blocks, calls, 1, toss)), *x[1:]) if wide else x


def set_up(f, samples, wide):
    """Sent and received. A group has four values a and five or six values D."""
    f, dim = replace(f, base=256) if wide else f, 6 if wide else 5
    x, old, s = (smp.parts if samples else setup.parts)(f), setup.layout(f), f.parties
    groups, count = up(comb(s, 2) * f.base // 4, 16384), comb(s, 2) * f.base
    lay = old[0] + (dim - 5) * groups, old[1] + 4 * (dim - 5) * groups, old[2], old[3], max(old[4], 4 * dim)
    handed = count * (1 + dim) + count // 4 * dim
    x["engine"], x["hand over"] = setup.session(s, lay), (5.5 * handed * (s - 1) / s + 32 * (s - 1), 5.5 * handed / s + 32 * (s - 1))
    return costs.add(*x.values(), (64 * wide, 64 * s * wide)), lay


cell = lambda x, add=0: "none" if x is None else "%.0f; %.0f (%.1f)" % (x[0][0] / 1e3, x[0][1] / 1e3, x[4] + add)

if __name__ == "__main__":
    every = dict(carries=True, cross=True, classes=True, sums=True, ahead=True, hashed=1)
    four = dict(samples=False, carries=True, cross=True, sums=True, ahead=True)
    late256, main = setup.Form(degree=256, rank=32, bits=132, **setup.LATE), setup.Form(rank=10, bits=160, **setup.MAIN)
    c = [cell(priced(142, False, samples=False)), cell(by_base(142, False, "late", True)), cell(priced(142, False)), cell(priced(142, False, **every))]
    d = ["%.0f; %.0f" % tuple(y / 1e6 for y in set_up(late256, x, False)[0]) for x in (False, True)]
    ok = [x.split(" (")[0] for x in c] == ["236; 687", "217; 503", "149; 185", "115; 159"] and d == ["37; 24", "46; 36"]
    print("controls: narrow constants give %s kB and set-ups of %s MB: %s" % (", ".join(c), " and ".join(d), "hold" if ok else "MISSED"))
    size, e, shape = WIDE
    total, weak = summed_up(e + [-255]), [summed_up(merged(**k)[1]) for k in (dict(q=25), dict(eta=18), dict(rho=5), dict(lp=5))]
    near = min(merged(s, b, q, t)[0] for s in range(20, 34) for b in (2, 3, 4) for q in (25, 26, 27, 28) for t in range(17, 24) if summed_up(merged(s, b, q, t)[1] + [-255]) <= -229.5)
    ok = ok and total <= -229.5 and min(weak) > -228 and near == size and 15 * (shape["d0"] + 2) + 1 <= 961 and 743 + 82 + BITS <= 25 * shape["rows"]
    print("1. The merged block: %.0f B (narrow %.0f), %d entries in %d rows of 25, %d columns, %d a layer, d_0 %d; degree test, combinations, points, positions, shortness %s; sum %.2f; controls, 25 positions, 18 tests, five combinations, five points: %s"
          % (size, MERGED[0], 743 + 82 + BITS, shape["rows"], shape["nu"], shape["nc"], shape["d0"], " ".join("%.1f" % v for v in e), total, " ".join("%.1f" % v for v in weak)))
    t = lambda m, big: rel.test(m, 32, 14, big, 9, 1.1, 7651, 0.7 * sqrt(P), 391)
    x, a, b = t(70, 2.25), t(68, 2.25), t(70, 2)
    env = rel.base.centred.S[3]
    entry = 2.0 ** -95 * 1.0001 + env["d_round"] + env["shifts"](0, rel.SIGMA * 2.0 ** -78 + 2.0 ** -64)[1] + env["D_CONV"]
    mine = 4.5 / x["kept"] * (2.0 ** x["clip"] / (2.25 - x["kept"]) + 70 * entry + 2.0 ** -88)
    joined_ = rel.base.TRIALS * (2.0 ** rel.base.TEST["clip"] / (rel.base.BIG - rel.base.TEST["kept"]) + rel.base.M * entry + 2.0 ** -88)
    ok = ok and x["error"] <= -232.4 and x["clip"] <= -102 and a["error"] > -228 and b["clip"] > -80 and 70 * entry + 2.0 ** -88 <= 2.0 ** -87.2 and mine < joined_
    print("2. The signed test (70; 32; 14; 2.25): error 2^%.2f, clip 2^%.1f, %.2f trials, a trial 2^%.2f, a test 2^%.2f against 2^%.2f in the joined form, min-entropy of y %.0f bits; controls, 68 rows 2^%.1f, M = 2 a clip of 2^%.1f"
          % (x["error"], x["clip"], 2.25 / x["kept"], log2(70 * entry + 2.0 ** -88), log2(mine), log2(joined_), 70 * log2(rel.SIGMA * sqrt(2 * math.pi)), a["error"], b["clip"]))
    fields = irreducible([-3, -1, 0, 0, 0, 0], QM), irreducible([-7, 0, 0, 0, 0, 0], P), irreducible([-4, 0, 0, 0, 0, 0], P)
    six = [[w for w, _, _, good in rows.figures("", dict(r, lanes=6)) if not good] for r in engine.ROWS.values() if "digits" not in r]
    six += [lev.fitter.failed(dict(r, lanes=6), *lev.bounds(r)) for r in lev.CLASSES[:3]] + [[w for w, _, _, good in rows.figures("", dict(lev.WIDE, lanes=6)) if not good]]
    sig = min(float(v) for r in [engine.ROWS["late 256"], engine.ROWS["late 1024"], lev.WIDE] + lev.CLASSES[:3] for w, v, _, _ in rows.figures("", dict(r, lanes=6)) if w == "sigma_0")
    broken = [w for w, _, _, good in rows.figures("", dict(engine.ROWS["late 256"], lanes=60)) if not good]
    ok = ok and fields == (True, True, False) and not any(six) and bool(broken)
    print("3. X^6 - X - 3 modulo Q and X^6 - 7 modulo P are irreducible: %s, %s (control X^6 - 4: %s). Conditions of the session that fail at six lanes, on both degrees, classes A to C and W: %s; least sigma_0 %.4f; control, 60 lanes: %s" % (*fields, sum(six, []) or "none", sig, broken[:1]))
    named = list(zip(("degree 256", "degree 1,024", "W", "A", "B", "C"), [engine.ROWS["late 256"], engine.ROWS["late 1024"], lev.WIDE] + lev.CLASSES[:3]))
    mask = lambda r: 1.01 * ((r["pm"][0] + 1) * 2 ** -104.04 + r["pm"][0] * 2 ** -104.62) + float(rows.sm(2.5))
    crossed = lambda r, **k: log2(next(2.0 ** float(v) for w, v, _, _ in rows.figures("", dict(r, **k)) if "iota" in w) + 1.5 * r["slots"] * mask(r))
    at6, at5 = [crossed(r, lanes=6) for _, r in named], [crossed(r, lanes=5) for _, r in named]
    most = max(g for g in range(1, 65) if crossed(named[1][1], lanes=6, groups=g) < -78)
    ok = ok and most == 59 and max(at6) < -77.9 and at6[1] > -78 > max(at6[:1] + at6[2:] + at5)
    print("   log2 of the factor of a run with the 2.5n masks of crosses, at six lanes: %s; under -78 at degree 1,024 up to %d groups; control, the largest at five lanes: %.3f" % (
        ", ".join("%s %.3f" % (n, v) for (n, _), v in zip(named, at6)), most, max(at5)))
    miss = next(float(v) for w, v, _, _ in xr.figures(xr.C) if w.startswith("log2 of a false key"))
    mark = lambda values, s=32: miss + log2(values * xr.C["columns"] * s * (s - 1))
    plain_, levers = 48 + 3 + 12 * 64, 67 + 3 + 5 + 12 * 64
    upto = [max(s for s in range(2, 33) if mark(v, s) < -41) for v in (plain_, levers)]
    ok = ok and mark(levers) < -40.7 and mark(plain_) > -40.8 and upto == [29, 29] and mark(VALUES + 24) < -41 and mark(48 + 3 + 640) < -41 and mark(99 + 3 + 5 + 640) < -40.8
    print("   log2 of a false mark at 32 signers and 64 groups: a session on %d values %.2f, on %d in class C %.2f, under -41 up to %d and %d signers; a call on %d values %.2f; controls, five lanes on 691 and 747 values %.2f and %.2f" % (
        plain_, mark(plain_), levers, mark(levers), *upto, VALUES + 24, mark(VALUES + 24), mark(691), mark(747)))
    print("   errors per call: six lanes 2^%.1f, weights of a coin 2^%.1f, column test 2^%.1f; a proof on samples lists %.0f B and hands %.0f (narrow %.0f and %.0f)" % (
        -6 * log2(P), 6 * log2(2 / (P - 1)), 19.4 - 6 * log2(P), *map(ceil, SAMPLES), *map(ceil, lev.PROOF)))
    draws = lambda v, count: count * (20 * v + 1) * 2.0 ** -99.7
    iota = max(QA * max(r.honest) / r.k * (draws(r.t - 1, VALUES) + draws(1, 24 * (r.t - 1))) for r in by.values()) + 2.0 ** 64 * (draws(31, 99) + draws(1, 31 * 776)) + 2 ** 15 * (2 ** -24.3 + draws(31, 8207))
    tests = [log2(draws(31, m) + draws(1, 31 * v)) for m, v in ((48, 771), (67, 776), (48, 643))]
    ok = ok and iota < 0.005 and max(tests) < -80.6 and tests[2] < -80.9
    print("   the factor of the samplers on samples: %.4f nat; log2 of its part for the tests of a run at the caps: %.2f, in class C %.2f; control, five lanes %.2f" % (iota, *tests))
    found = []
    for s, beta, q, eta in ((s, b_, q, t_) for s in range(16, 40) for b_ in range(2, 7) for q in range(10, 13) for t_ in range(9, 14)):
        z, y, _ = merged(s, beta, q, eta, log_n=13, work=(8, 0))
        if summed_up([y[1], y[2], y[4], -255]) <= -229.5 and y[0] <= TOSSED["test"] + 6 and y[3] <= TOSSED["call"]:
            found.append((z - 4, (s, beta, q, eta)))
    print("4. The tossed block with six combinations, six points, 82 rows and digests of 64 bytes (no theorem): %.0f B on %s, narrow %.0f" % (*min(found), MERGED_TOSSED[0]))
    print("5. A first signature, narrow -> wide, names made ahead (one round more otherwise): row | rows, plain | the same with four levers | samples | samples, repeated | samples, five levers and hashed weights | the same, repeated | main, no tree | tossed (no theorem)")
    for no in (141, 142, 143, 145, 147, 221, 203, 211, 214):
        two_ = lambda f: " -> ".join(cell(f(w)) for w in (False, True))
        print("%d %s | %s" % (no, by[no].name, " | ".join(two_(f) for f in (
            lambda w: priced(no, w, samples=False), lambda w: priced(no, w, **four), lambda w: priced(no, w), lambda w: priced(no, w, rule=None), lambda w: priced(no, w, **every), lambda w: priced(no, w, rule=None, **every),
            lambda w: by_base(no, w, "early", False, trees=(False,)), lambda w: by_base(no, w, "late", True, min(found)[0])))))
    for no in (212, 213):
        print("%d %s, cap 65,536, levers | 0.99: %s | repeated, one block: %s" % (no, by[no].name, *[" -> ".join(cell(priced(no, w, cap=65536, **every, **k)) for w in (False, True)) for k in ({}, dict(rule=None, only=1))]))
    x, y = priced(142, True), priced(142, False)
    print("   row 142 on samples: %d blocks, %d groups, %d slots, against %d, %d, %d" % (*x[1:4], *y[1:4]))
    z, calls = on_squares(142), signing(142, False, False)[4]
    print("   the pool of squares on row 142 with proofs at level 228 (no theorem): %.2f; %.2f MB, narrow %.2f; %.2f" % (
        (z[0][0] + calls * (34487 - block()[0]) + 36684 - KEY_PROOF) / 1e6, (z[0][1] + 16 * calls * (34487 - block()[0]) + 17 * (36684 - KEY_PROOF)) / 1e6, *[v / 1e6 for v in z[0]]))
    keep, base.MERGED = base.MERGED, WIDE
    signing.cache_clear()
    whole = on_squares(142, merged=True)[0]
    base.MERGED = keep
    signing.cache_clear()
    print("   the same with a merged block: %.2f; %.2f MB; new sets of a party that repay the wide set-up: rows %d, samples %d" % (
        whole[0] / 1e6, whole[1] / 1e6, *[ceil(set_up(late256, s_, True)[0][0] / (whole[0] - priced(142, True, samples=s_)[0][0])) for s_ in (False, True)]))
    print("   listed sums add, kB received: %s" % ", ".join("row %d %.0f" % (no, signing(no, False, True)[3] * (64 * by[no].signers + by[no].k * 352 * by[no].fmt.k - 64) / 1e3) for no in (142, 145)))
    print("   a group at chain 13 with the tree: %d slots, %d places, %d openings at a call" % (6 * (sum(late.squares(13, 128, True)) + 1), 12, 6 * sum(late.squares(13, 128, True))))
    print("6. Set-ups, MB sent; received, narrow -> wide | ciphertexts, pairs, largest row | stored")
    for name, f, s_ in (("rows, late", late256, False), ("samples", late256, True), ("rows, main", main, False), ("samples, 13 of 19", replace(late256, parties=19, signers=13), True), ("samples, 17 of 32", replace(late256, parties=32), True)):
        a, b = set_up(f, s_, False), set_up(f, s_, True)
        ok = ok and b[1][0] <= 176 and b[1][1] <= 192 and b[1][4] <= 24
        print("%s | %.1f; %.1f -> %.1f; %.1f | %d, %d, %d | %.0f" % (name, *[v / 1e6 for v in (*a[0], *b[0])], b[1][0], b[1][1], b[1][4], (smp.store if s_ else setup.store)(f) / 1e6))
    sys.exit(0 if ok else 1)
