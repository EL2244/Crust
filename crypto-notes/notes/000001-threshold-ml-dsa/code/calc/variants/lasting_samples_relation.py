#!/usr/bin/env python3
"""The relation of a score on samples (proofs/glaze-lasting-samples.md, section 6): the test, the bounds against a wrap, honest failure, counts, and runs at full size.
Run: python3 lasting_samples_relation.py   (from code/calc/variants; needs numpy, scipy and mpmath; about three minutes)

The runs take dealt tags and weights from a generator. A play that needs a long search of hashes or tosses is granted its result, as the lines say.
"""
import _lasting_samples as smp
import glaze_joined_rows as base
from _lasting_samples_relation import *

failed = []


def check(ok, text):
    print(("ok    " if ok else "FAIL  ") + text)
    failed.extend([] if ok else [text])


def test(m, s, g, big, d, reach, length, floor, n):
    """Lemmas J1 and J2 of proofs/glaze-lean.md for the signed test on n entries of this length, with short read as under floor."""
    b2, best = (reach * g * s * length) ** 2, (9.0, 0.0, 0.0)
    w = sqrt(b2) * np.exp(np.linspace(-0.5, 8, 1500))
    e, c = np.exp(b2 / (2 * w * w)), w * sqrt(2 * math.pi) / P
    for t in np.arange(2.5, 9, 0.05):
        q = 1 - d * t / (math.pi * s)
        if q > 0.05:
            tau = (exp(-t * t / 2) + 3 * n * exp(-math.pi ** 2 * s * s / 2)) * (1 + c)
            x = np.exp(np.linspace(log(floor), log(t * P / (math.pi * s)), 61))
            second = max((e * (c + w / (s * a) + (b / P + 1 / (s * sqrt(2 * math.pi))) / q + tau)).min() for a, b in zip(x, x[1:]))
            first = (e * (1 / (d + 1) + c + tau)).min()
            best = min(best, (max(first, second), first, second))
    factor, x = -n * m * log2(1 - 6.3 * s * 2.0 ** -32), 2 * g * g * log(big)
    kept = stats.chi2.cdf(reach ** 2 * m, m) - 2 * m * stats.norm.sf(4)
    return dict(error=m * log2(best[0]) + factor, rows=(-log2(best[1]), -log2(best[2])), clip=-(x - m - m * log(x / m)) / 2 / LN2 + factor, kept=kept, sigma=g * s * length)


def wide(st, name, places):
    return dict(st, spec=dict(st["spec"], **{name: (plain(places), -4 ** places // 2, None)}))


def two_squares(n, top, d):
    """n - d^2 rest = x^2 + y^2 for some rest up to top."""
    for rest in range(top + 1):
        m = n - d * d * rest
        for x in range(math.isqrt(m), math.isqrt(m // 2) - 1, -1):
            if math.isqrt(m - x * x) ** 2 == m - x * x:
                return [x, math.isqrt(m - x * x)], rest


def fraction(r, rng, wraps):
    """Ninths in a and kappa, with each cut moved by a multiple of P / 81 from its list. The search moves kappa and a in place of new challenges and tosses."""
    st, b = scene(r, rng), r.derived[2]
    while True:
        kappa = 9 * st["kappa"] + rng.integers(-4, 5, 128)
        u = st["turn"] @ kappa
        if (u * u).sum() % 81 == 0 and (u * u).sum() <= 81 * b * b:
            break
    key = np.append(u, 9 * math.isqrt(b * b - int((u * u).sum()) // 81)).astype(object)
    v1, v2, inverse = key @ st["o1"].astype(object), key @ st["o2"].astype(object), pow(P, -1, 81)
    small = [np.array(v % 81, np.int64) for v in (v1, v2)]
    while True:
        a = 9 * (st["a"] * 4090 // 4096) + rng.integers(-4, 5, (4000, 257))
        k = [(-(a @ v) * inverse + 40) % 81 - 40 for v in small]
        hit = np.flatnonzero(np.isin(k[0], wraps[0]) & np.isin(k[1], wraps[1]) & ((a * a).sum(1) % 3 > 0))
        if len(hit):
            break
    st["a"], st["kappa"] = a[hit[0]], kappa
    rest = 81 * (b * b // r.fmt.tau) - 2 * int((kappa * kappa).sum()) + int(kappa[0]) ** 2
    third = next(t for t in range(math.isqrt(rest) - 300, 0, -1) if (rest - t * t) % 3)
    pair, left = two_squares(rest - third * third, 31, 9)
    return st, dict(d=9, granted=True, gap=two_squares(81 * NORM ** 2 - int((st["a"] ** 2).sum()), 63, 9), kgap=([third] + pair, left))


def long_direction(r, rng):
    """Three entries of a are long. They meet the norm and give both cuts chosen values, in place of about 2^15 tosses that put both cuts in range."""
    while True:
        st = scene(r, rng)
        b, a = r.derived[2], [int(x) for x in st["a"]]
        u = st["turn"] @ st["kappa"]
        key = np.append(u, math.isqrt(b * b - int((u * u).sum()))).astype(object)
        v, w = key @ st["o1"].astype(object), key @ st["o2"].astype(object)
        t1, t2 = (10 ** 6 << 16) - int(v[3:] @ np.array(a[3:], object)), -int(w[3:] @ np.array(a[3:], object))
        inv = pow(int(v[0] * w[1] - v[1] * w[0]), -1, P)
        p0, p1 = (t1 * w[1] - t2 * v[1]) * inv % P, (v[1] * w[2] - v[2] * w[1]) * inv % P
        q0, q1 = (t2 * v[0] - t1 * w[0]) * inv % P, (v[2] * w[0] - v[0] * w[2]) * inv % P
        qa, qb, qc = 1 + p1 * p1 + q1 * q1, 2 * (p0 * p1 + q0 * q1), p0 * p0 + q0 * q0 + sum(t * t for t in a[3:]) - NORM ** 2
        disc = (qb * qb - 4 * qa * qc) % P
        if late.residue(disc):
            x = (late.root(disc) - qb) * pow(2 * qa, -1, P) % P
            st["a"] = np.array([(p0 + p1 * x) % P, (q0 + q1 * x) % P, x] + a[3:], object)
            return st, dict(gap=([0, 0], 0), cheat=True)


def long_key(r, rng):
    """kappa c is longer than b by a wrap of the equation on the pad. The search over rotations stands for about 30 tosses."""
    while True:
        st, b = scene(r, rng), r.derived[2]
        grow = sqrt((P + b * b - 2.0 ** 28) / ((st["turn"] @ st["kappa"]) ** 2).sum())
        st["kappa"] = np.rint(st["kappa"] * grow + rng.integers(-40, 41, 128) * (np.arange(128) > 0)).astype(np.int64)
        for _ in range(4):
            u = st["turn"] @ st["kappa"]
            st["kappa"][0] += round((P + b * b - 2 ** 28 - int((u * u).sum())) / (2 * int(u @ st["turn"][:, 0])))
        w, x = witness(st, rng, granted=True, kgap=([0, 0, 0], 0))
        if all(0 <= t <= 3 for n in st["spec"] for t in w[n]):
            return st, dict(granted=True, kgap=([0, 0, 0], 0))


def longest_key(r, rng):
    """kappa wraps its own norm once and the equation on the pad many times. The searches stand for about 10^4 challenges and 10^3 tosses."""
    st, b = scene(r, rng), r.derived[2]
    norm, goal = lambda k: 2 * (k * k).sum(-1) - k[..., 0] ** 2, P + b * b // r.fmt.tau - 2 ** 24
    while True:
        k = np.rint(st["kappa"] * sqrt(goal / norm(st["kappa"]))).astype(np.int64) + rng.integers(-60000, 60001, (4000, 128))
        k[:, 0] = [math.isqrt(goal - int(t)) for t in norm(k) - k[:, 0] ** 2]
        room = (b * b - ((k @ st["turn"].T) ** 2).sum(1)) % P
        if (room < b * b).any():
            break
    st["kappa"] = k[np.argmin(room)]
    key = np.append(st["turn"] @ st["kappa"], math.isqrt(int(room.min()))).astype(float)
    while True:
        a = rng.standard_normal((4000, 257))
        a = np.rint(4094 * a / np.linalg.norm(a, axis=1)[:, None])
        hit = np.flatnonzero((abs(a @ (key @ st["o1"])) < NA * 2.0 ** 16) & (abs(a @ (key @ st["o2"])) < 2.0 ** 34.9))
        if len(hit):
            st["a"] = a[hit[0]].astype(np.int64)
            return st, dict(cheat=True, kgap=greedy(goal + 2 ** 24 - int(norm(st["kappa"])), 3))


def rooted(st, rng):
    st = dict(st, a=st["a"] * 41 // 40)
    gap = NORM ** 2 - int((st["a"] ** 2).sum())
    rest = next(t for t in range(64) if late.residue(gap - t))
    return st, dict(gap=([late.root(gap - rest), 0], rest), cheat=True)


def plays(r):
    s = lambda f: lambda rng: f(scene(r, rng), rng)
    top = lambda st: dict(st, j=[(31 - st["shift"][0]) % 32, st["j"][1]])
    mid = lambda st: dict(st, j=[(12 - st["shift"][0]) % 32, st["j"][1]])
    rule = lambda *d: lambda st: (st, d)
    longer = lambda st, rng: (dict(st, a=st["a"] * 41 // 40), dict(gap=([0, 0], 0)))
    return [("a long direction with chosen cuts, granted tosses; the bound and the width of z together", lambda rng: long_direction(r, rng), rule("bound on z", "width of z")),
            ("a direction of length 4,200 on a root of a negative gap, with the sign 0; the equation on the sign", s(lambda st, rng: (lambda t, k: (t, dict(k, e=0)))(*rooted(st, rng))), rule("sign")),
            ("a direction of length 4,200; the norm of a", s(longer), rule("norm of a")),
            ("a key vector of 90 b, granted tosses and rows; the norm of kappa", lambda rng: long_key(r, rng), rule("norm of kappa")),
            ("a kappa of length sqrt(P), granted challenges and tosses; its columns in the test", lambda rng: longest_key(r, rng), lambda st: (dict(st, untested=list(range(257, 385))), ())),
            ("a radius past its shell on a root of -1; its column in the test", s(lambda st, rng: (mid(st), dict(r=HI[12] + 1, last=([late.root(P - 1)], 0), cheat=True))), lambda st: (dict(st, untested=[390]), ())),
            ("ninths, the first cut moved by P / 81, granted challenges, tosses and rows; twelve digits on n_a", lambda rng: fraction(r, rng, ([-2, -1, 1, 2], [0])), lambda st: (wide(st, "na", 12), ())),
            ("ninths, the second cut moved by P / 81, granted challenges, tosses and rows; ten digits on n_b", lambda rng: fraction(r, rng, ([0], [-2, -1, 1, 2])), lambda st: (wide(st, "nb", 10), ())),
            ("ninths, the second cut moved by P / 81 into e_a, granted challenges, tosses and rows; the range of its digits", lambda rng: (lambda st, k: (st, dict(k, onto=True)))(*fraction(r, rng, ([0], [-2, -1, 1, 2]))), rule("digits of ea")),
            ("a direction of length 4,200 on a root of a negative gap; its column in the test", s(rooted), lambda st: (dict(st, untested=[385]), ())),
            ("the same on a negative rest; the range of its digits", s(lambda st, rng: (lambda t: (t, dict(gap=([0, 0], NORM ** 2 - int((t["a"] ** 2).sum())))))(dict(st, a=st["a"] * 41 // 40))), rule("digits of gap")),
            ("n_1 less one; eleven digits on n_0", s(lambda st, rng: (st, dict(n1=lambda t: t - 1))), lambda st: (wide(st, "n0", 11), ())),
            ("a slack one unit past its end; 17 digits", s(lambda st, rng: (st, dict(slack=r.slack + 1))), lambda st: (wide(st, "slack", 17), ())),
            ("a slack of 2^40; the range of its digits", s(lambda st, rng: (st, dict(slack=2 ** 40))), rule("digits of slack")),
            ("a pad less one; a sign on the second distance", s(lambda st, rng: (st, dict(pad=math.isqrt(r.derived[2] ** 2 - int(((st["turn"] @ st["kappa"]) ** 2).sum())) - 1))), lambda st: (wide(st, "xx", 9), ())),
            ("the same on a negative bit; its range", s(lambda st, rng: (st, dict(pad=math.isqrt(r.derived[2] ** 2 - int(((st["turn"] @ st["kappa"]) ** 2).sum())) - 1, beta=lambda x, pad: 2 * pad - x))), rule("beta")),
            ("a false share of the link; its equations", s(lambda st, rng: (st, dict(link=1))), rule("link")),
            ("a radius past its shell; the upper end", s(lambda st, rng: (mid(st), dict(r=HI[12] + 1, hi=HI[12] + 1))), rule("high")),
            ("a radius under its shell; the lower end", s(lambda st, rng: (mid(st), dict(r=LO[12] - 1, lo=LO[12] - 1))), rule("low")),
            ("the mark of the top shells set; its equation", s(lambda st, rng: (lambda t: (t, dict(top=1, r=LO[12] + LO[31 + (t["j"][1] + t["shift"][1]) % 32] + 5, lo=LO[12] + LO[31 + (t["j"][1] + t["shift"][1]) % 32],
                                                                                               hi=HI[12] + HI[31 + (t["j"][1] + t["shift"][1]) % 32])))(mid(st))), rule("top")),
            ("a product of bits that is chosen after the shifts, granted a top shell; its equation", s(moved), rule("joins")),
            ("an index digit of 2, granted a top shell; its range", s(doubled), rule("bits"))]


def ends(st, bits, joins):
    """The two ends that the tables give at any values of bits and products, in a top shell."""
    Term.power = [embed(1)] * 5
    t = lambda x: [Term(embed(y)) for y in x]
    return [centred([lookup(tables(*st["shift"], e)[1], t(bits[5:]), t(joins[1:])).v[0]])[0] for e in (LO, HI)]


def past(st, change):
    """The false values, if they give a radius outside the due shell."""
    bits = [j >> i & 1 for j in st["j"] for i in range(5)]
    bits, joins = change(bits, [bits[0] * bits[1], bits[5] * bits[6], bits[7] * bits[8]])
    lo, hi = ends(st, bits, joins)
    if lo <= hi < lo + 5000 and lo > 0 and (hi > HI[shell(st)] or lo < LO[shell(st)]):
        return dict(bits=bits, joins=joins, lo=lo, hi=hi, r=hi if hi > HI[shell(st)] else lo)


def outside(st, rng, change):
    while True:
        st = dict(st, j=[(31 - st["shift"][0]) % 32, int(rng.integers(0, 32))])
        if k := past(st, change):
            return st, k
        st = dict(st, shift=[st["shift"][0], int(rng.integers(0, 32))])


MOVE, DOUBLE = (lambda b, m: (b, m[:2] + [m[2] + 1])), (lambda b, m: (b[:9] + [2], m))
moved = lambda st, rng: outside(st, rng, MOVE)
doubled = lambda st, rng: outside(st, rng, DOUBLE)

if __name__ == "__main__":
    floor, top, op = 0.7 * sqrt(P), 45200, 2 ** 13 * (1 + 2.0 ** -16) + 257
    print("1. The signed test, (m; s; g; M) = (59; 32; 14; 2) on 391 entries of length 7,651, d_max = 9, bound 1.1 sigma sqrt(m), short under 0.7 sqrt(P)")
    x = test(ROWS_G, S_G, G_G, BIG, DMAX, REACH, RX, floor, 391)
    check(x["error"] <= -195.5 and x["clip"] <= -88 and 4 * SIGMA < 2 ** 24 and Z_BITS == 25 and 2 * DMAX * floor < P and ROWS_G * log2(SIGMA * sqrt(2 * math.pi)) > 1100,
          "error 2^%.2f (bits per row %.3f and %.3f), clip 2^%.2f, %.2f trials, entries of 25 bits, min-entropy of y %.0f bits, the cap of 2^12 fails at 2^%.0f"
          % (x["error"], *x["rows"], x["clip"], BIG / x["kept"], ROWS_G * log2(SIGMA * sqrt(2 * math.pi)), 4096 * log2(1 - x["kept"] / BIG)))
    a, b, c, e = (test(*y) for y in ((57, 32, 14, 2, 9, REACH, RX, floor, 391), (59, 32, 12, 2, 9, REACH, RX, floor, 391), (59, 32, 14, 2, 9, REACH, 45400, floor, 520), (44, 256, 14, 2, 32, 1.05, NORM, sqrt(P), 257)))
    check(a["error"] > -192.6 and b["clip"] > -85 and c["error"] > -150 and abs(e["error"] + 221.7) < 0.1 and abs(e["clip"] + 106.4) < 0.1,
          "controls: 57 rows give 2^%.1f, g = 12 a clip of 2^%.1f, a test on kappa c 2^%.1f; the signed test of glaze-lean.md returns 2^%.1f and 2^%.1f" % (a["error"], b["clip"], c["error"], e["error"], e["clip"]))
    env = base.centred.S[3]
    entry = lambda s: 2.0 ** -95 * 1.0001 + env["d_round"] + env["shifts"](0, s * 2.0 ** -78 + 2.0 ** -64)[1] + env["D_CONV"]
    mine = 2 * BIG / x["kept"] * (2.0 ** x["clip"] / (BIG - x["kept"]) + ROWS_G * entry(SIGMA) + 2.0 ** -88)
    old = base.TRIALS * (2.0 ** base.TEST["clip"] / (base.BIG - base.TEST["kept"]) + base.M * entry(base.TEST["sigma"]) + 2.0 ** -88)
    check(ROWS_G * entry(SIGMA) + 2.0 ** -88 <= 2.0 ** -87.3 and mine < old / 3 and 2 * BIG / x["kept"] * 2.0 ** x["clip"] / (BIG - x["kept"]) < base.TRIALS * 2.0 ** base.TEST["clip"] / (base.BIG - base.TEST["kept"]) / 3, "programs: a trial 2^%.2f; a test 2^%.2f, against 2^%.2f in the joined form" % (log2(ROWS_G * entry(SIGMA) + 2.0 ** -88), log2(mine), log2(old)))
    total = log2(sum(2.0 ** (t + 200) for t in (x["error"], -200.1, -5 * log2(P), -254))) - 200
    four = log2(sum(2.0 ** (t + 200) for t in (x["error"], -200.1, -4 * log2(P) - 18, -254))) - 200
    check(max(total, four) <= -192.6, "per hash call, with the column test at 2^-200.1: 2^%.2f; four coordinates with 18 bits of work 2^%.2f" % (total, four))

    print("2. No wrap, as shares of P, at d = 9 and b = 45,200")
    br, reach = top * NORM, lambda w, off: max(abs(off), 3 * sum(w) + off)
    one = lambda d, na: d * d * (2 ** 16 * na + 2 ** 15 + (op + 850) / 16 * br) / P
    two = lambda d, nb, norm=850: d * d * (2 ** 20 * nb + 2 ** 20 + norm * br) / P
    check(all(r.derived[2] <= top for r in ALL) and max(one(9, NA), two(9, 2 ** 15)) < 1 < min(one(10, NA), two(10, 2 ** 15), one(9, 2 ** 21), two(9, 2 ** 17), two(9, 2 ** 15, 257 * 15), 2 * one(9, NA)),
          "cuts %.3f and %.3f; controls, d = 10 %.3f and %.3f, eleven plain digits on n_a %.3f, nine on n_b %.3f, the sure norm 257 * 15 %.2f, kappa doubled in the test %.2f"
          % (one(9, NA), two(9, 2 ** 15), one(10, NA), two(10, 2 ** 15), one(9, 2 ** 21), two(9, 2 ** 17), two(9, 2 ** 15, 257 * 15), 2 * one(9, NA)))
    pad = lambda d, places: d * d * (60 * top ** 2 + (2 * 4 ** places) ** 2 + 2 * 4 ** places) / P
    check(2 * floor ** 2 < P and 81 * top ** 2 / 49 < P and floor ** 2 + 81 * 2 ** 16 < P and pad(9, 8) < 1 < min(pad(9, 9), 2 * P / P, pad(12, 8)),
          "norms: right sides 0.49 and 0.98; the pad %.3f; controls, nine digits %.2f, d = 12 %.2f, short under sqrt(P) 2.00" % (pad(9, 8), pad(9, 9), pad(12, 8)))
    event, coins = 514 * log2(9) + 1 - 2 * 425 ** 2 / 256 / LN2, 1 - 2 * ((2 ** 15 - 2) * 2 ** 20 / br) ** 2 / 256 / LN2
    check(event < -405 and coins < -380 and all(r.n1 + 2 ** 15 <= NA for r in ALL) and 2 ** 20 - 1 + 3 * NA_TOP == 2 * NA and NA_TOP <= 2 ** 20,
          "the norm of the low part passes 850 with 2^%.1f; n_b leaves its range with 2^%.0f; the largest N_1 + 2^15 is %d" % (event, coins, max(r.n1 for r in ALL) + 2 ** 15))
    rest = lambda most, n: max(greedy(v, n)[1] for v in range(most + 1))
    width, third = max(h - l for l, h in zip(LO, HI)), rest(2 * math.isqrt(top ** 2 // 49), 2)
    check(rest(2 ** 17 - 1, 2) <= 63 and third <= 31 and rest(width, 1) <= 255 and width < 4 ** 7 and top < 4 ** 8 and NORM ** 2 + top ** 2 // 49 + width <= RX ** 2 and rest(2 ** 17 - 1, 1) > 63,
          "rests after squares: %d, %d and %d; widest shell %d; length %.1f; control, one square on the gap of a leaves %d" % (rest(2 ** 17 - 1, 2), third, rest(width, 1), width, sqrt(NORM ** 2 + top ** 2 // 49 + width), rest(2 ** 17 - 1, 1)))
    hit = lambda v, s: (lambda d: all(0 <= t <= 3 for t in d) and v - s[1] - sum(t * w for t, w in zip(d, s[0])) in (0, s[2]))(spell(v, s))
    rng = np.random.default_rng(1)
    good = all(all(hit(v, (*free(t)[:1], 0, free(t)[1])) for v in range(t + 1)) and not hit(t + 1, (free(t)[0], 0, free(t)[1])) and 3 * sum(free(t)[0]) + free(t)[1] == t for t in range(8, 700))
    good = good and all(all(hit(int(v), s) for v in [s[1], -s[1], *rng.integers(s[1], -s[1], 2000)]) and not hit(1 - s[1], s) for r in ALL for s in (ranges(r)["slack"], ranges(r)["na"]))
    check(good, "digits with a free bit reach each value of [0, R] and not R + 1, for R from 8 to 699, for the slack of each row and for n_a")
    share = max(sum(shell(dict(j=[j, k], shift=[s, t])) == x for s in range(32) for t in range(32)) / 1024 / CHANCE[x] for j in (0, 7, 31) for k in (0, 30) for x in range(63))
    mp.mp.dps = 80
    fails = [log2(2.0 ** (base.honest_failure(r)[1] + 200) + 2.0 ** (coins + 200)) - 200 for r in ALL]
    check(share == 1 and max(fails) <= -165, "each shell has its due chance; honest failure at most 2^%.2f over %d rows" % (max(fails), len(ALL)))

    print("3. Counts: row | listed values in the leaf, before and after the matrix | handed masks | bytes listed, at 59 bits a value; handed, with %.2f bits of counters a value" % smp.COUNTER["P"])
    for r in ALL:
        if r.no in (142, 143, 147, 211, 213):
            a, b, c, e = counts(r)
            print("%d | %d, %d, %d | %d | %.0f; %.0f" % (r.no, a, b, c, e, up(59 * (a + b + c), 8) + up(25 * ROWS_G, 8) + 32, up(59 * e, 8) + up(44 * e, 8) + 96 + smp.counters("P", a + b + c + e)))

    print("4. Runs at full size on dealt tags")
    by, rng, trials, good = {r.no: r for r in ALL}, np.random.default_rng(2), [], True
    for no in (142, 142, 142, 143, 145, 147, 149, 203, 221, 211, 212, 213, 214):
        for force in (None, 0, 31, 62):
            st = scene(by[no], rng)
            if force is not None:
                st["j"] = [(min(force, 31) - st["shift"][0]) % 32, (force - 31 - st["shift"][1]) % 32]
            w, x = witness(st, rng, **({} if force is None else dict(slack=by[no].slack * (1 if force else -1))))
            good = good and accepted(w, st, rng) and sum(map(len, w.values())) == sum(counts(by[no])[:3])
            trials.append(x["trials"])
    check(good, "%d honest witnesses pass, in low and top shells and at both ends of the slack, after %.1f trials on average" % (len(trials), np.mean(trials)))
    st, k = fraction(by[142], rng, ([0], [0]))
    w, x = witness(st, rng, **k)
    check(accepted(w, st, rng) and abs(x["n1"]) <= by[142].n1, "ninths with their true score pass on granted rows (n_1 = %d)" % x["n1"])
    for no in (142, 213):
        for text, make, ease in plays(by[no]):
            seed = int(rng.integers(1 << 30))
            st, k = make(np.random.default_rng(seed))
            w, x = witness(st, np.random.default_rng(seed), **k)
            under = accepted(w, st, rng)
            st, drop = ease(st)
            w, x = witness(st, np.random.default_rng(seed), **k)
            check(not under and accepted(w, st, rng, drop), "row %d: %s: refused, and passes without (n_1 = %d, length of kappa c %.0f)" % (no, text, x["n1"], x["length"]))
    for no in (142, 213):
        st, k = long_direction(by[no], np.random.default_rng(no))
        w, x = witness(st, np.random.default_rng(no), **k)
        check([accepted(w, st, rng, d) for d in (["bound on z"], ["width of z"], ["bound on z", "width of z"])] == [False, False, True],
              "row %d: a long direction is refused with only the bound or only the width of z dropped, and passes with both dropped" % no)
    fit = [[sum(bool(past(dict(j=[31, j], shift=[0, s]), change)) for s in range(32)) for j in range(32)] for change in (MOVE, DOUBLE)]
    mean, best = [32 * 1024 / sum(x) for x in fit], [32 * 32 / max(x) for x in fit]
    check(38 < min(best) and 43 < min(mean) and max(mean) < 52, "the two plays on the index are granted a top shell and a second shift that fits: one attempt in %.0f and %.0f in the mean over the second index, and in %.0f and %.0f at the best one" % (*mean, *best))
    sys.exit(1 if failed else 0)
