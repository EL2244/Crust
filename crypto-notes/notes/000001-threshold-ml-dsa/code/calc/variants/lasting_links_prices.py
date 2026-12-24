#!/usr/bin/env python3
"""Figures for proofs/glaze-lasting-links.md, and prices: links that two parties make alone, lost marks, and the scan on rounded samples.
Run: python3 lasting_links_prices.py   (from code/calc/variants; needs numpy, scipy, mpmath and sympy; under a minute)

Logarithms are base 2. Bytes are those of one party, sent; received. Sessions are counted as in lasting_late_prices.py and lasting_samples_prices.py, on the pools that these choose.
Controls: the counts return the printed 217; 503, 236; 687 and 149; 185, the printed phi and bound for lost marks, and the printed bits of differences and keys; a factor that is too small fails in a game that is solved exactly.
"""
from functools import lru_cache
from math import comb, prod

import mpmath as mp
import numpy as np

import lasting_anchor_rows as anchored
import lasting_pool_rows as lp
import lasting_samples_rows as xr
from lasting_samples_prices import *

L2, two, width, weights, sm = lp.L2, lp.two, lp.width, lp.weights, lp.sm
P, Q, B, W = engine.P, engine.LATE["Q"], 11, 132
HANDLE, TURN = 16, (6096 + 2 * 106, 32 * 640 + 32 + 2 * 106)
bad = 0


def check(what, ok):
    global bad
    bad += not ok
    print("%-4s %s" % ("ok" if ok else "FAIL", what))


def hull(q, b=B):
    g = int(mp.floor(L2(q) / b + mp.mpf("1e-30")))
    return 2 ** g * (1 + (mp.mpf(q) - two(b * g)) / (two(b * g + b) - two(b * g)))


theta = lambda nc, b=B: (1 + two(-b)) ** nc
phi_q = lambda q, nc=31, f=16, m=9: 1 + m * ((theta(nc) * hull(q)) ** f - 1)
psi = lambda F, nc, b=B: sum(comb(nc, g) * comb(F + g, g) * two(-b * g) for g in range(nc + 1))
phi_f = lambda F, nc, f=16, m=9, b=B: 1 + m * (psi(F, nc, b) ** f - 1)


def both_(q, F, nc, b=B):
    """The bound on links, for one pair: q links and F lost marks on each."""
    base = two(b) / (2 * F + 1)
    g = int(mp.floor(mp.log(q) / mp.log(base) + mp.mpf("1e-30")))
    return (1 + (F + 1) / (two(b) - F)) ** nc * 2 ** g * (1 + (q - base ** g) / (base ** (g + 1) - base ** g))


phi_qf = lambda q, F, nc, f=16, m=9: 1 + m * (both_(q, F, nc) ** f - 1)


def narrowed(b, nc, q, F):
    """The best mean, over plays that narrow some columns to one size at the check of trees, of the summed chances that a family of columns is read with F failures."""
    def read(sizes):
        x = np.array([1.0])
        for n in sizes:
            x = np.convolve(x, np.ones(n) / n)[:F + 1]
        return x.sum()
    weight = lambda k, n: sum(comb(k, i) * comb(nc - k, j) * read([n] * i + [2 ** b] * j) for i in range(k + 1) for j in range(nc - k + 1))
    return max((1 - (1 - (n / 2 ** b) ** k) ** (q - 1)) * weight(k, n) + (1 - (n / 2 ** b) ** k) ** (q - 1) * weight(0, 1) for k in range(nc + 1) for n in range(2, 2 ** b + 1))


@lru_cache(None)
def early(m, anchor=True):
    """The error of the early test on m rows, and the bound beta_z in units of 2^140. With the anchor it is counted as in lasting_anchor_rows.py."""
    r = dict(engine.ROWS["late 256"], m=m)
    row2 = width(r["y"]) ** 2 + r["s"] ** 2 * 16384 * (width(r["nz"]) ** 2 + mp.mpf(4) ** r["t"] / 12)
    r["b1"] = next(x for x in range(30, 120) if mp.gammainc(mp.mpf(m) / 2, x * two(140) / row2 / 2, mp.inf, regularized=True) < mp.mpf("1e-4")) * 2 ** 140
    if anchor:
        x = anchored.figures("late 256", r, anchored.ANCHOR["late 256"])
        assert all(y[3] for y in x), [y[0] for y in x if not y[3]]
        return two(next(y[1] for y in x if y[0] == "log2 error of the anchored test")), r["b1"] >> 140
    return (1 - mp.mpf("6.3") * r["s"] * two(-32)) ** -(m * r["slots"]) * max(lp.row_error(r)) ** m, r["b1"] >> 140


def fit(phi, toss, anchor=True):
    """One test in form T if it serves at 48 rows, else two, and then the least rows of G from 48 up and the least lanes that keep a run and a tossed group under 2^-128, and a hash call under 2^-196."""
    run = lambda m, t: phi * (early(m, anchor)[0] + mp.mpf(Q) ** -t) + anchor * two(-139)
    t = 1 if run(48, 1) <= two(-128) else 2
    m = next(x for x in range(48, 120) if run(x, t) <= two(-128))
    l = next(x for x in range(3, 9) if (phi * mp.mpf(P) ** -x <= two(-128) and phi * mp.mpf(Q) ** -2 <= two(-196) if toss else 9 * phi * (mp.mpf(P) ** -x + mp.mpf(Q) ** -2) <= two(-196)))
    return m, t, max(l, 3 if toss else 5)


def tests(o, groups, calls_, m=48, t=1, lanes=3, k=12, d=8, anchor=False):
    """Bytes each way of all tests on rows in a session and its calls, but for the projection."""
    nc, pack = 2 * k - 1 + d, engine.pack
    rows = up(m + 2 * lanes * groups, k)
    pair = pack(rows * nc + t * (d + 1), W) + pack(t * (2 * k - 1), W) + calls_ * pack(lanes + 2 * (d + 1) + 2 * (2 * k - 2), W) + HANDLE * anchor
    return o * pair


def projected(o, m=48, anchor=False):
    """More bytes of the projection than on 48 rows with no anchor, sent and received. With no anchor the sum comes back with the bits of a sum."""
    bits = 73, 73 + o.bit_length()
    return [engine.pack(m, W if anchor else b) - engine.pack(48, b) for b in bits]


def session_lp(no, toss, **new):
    x = best(no, "late", merged=True, toss=toss, rows=("late 256",))
    o, calls_, lanes = by[no].signers - 1, signing(no, toss, True)[4], 3 if toss else 5
    more = tests(o, x[2], calls_, **dict(dict(lanes=lanes), **new)) - tests(o, x[2], calls_, lanes=lanes)
    z = projected(o, new.get("m", 48), new.get("anchor", False))
    return x[0][0] + more + z[0], x[0][1] + more + z[1]


def session_x(no, columns=20, anchor=False, m=48):
    x, r = least(no), by[no]
    o, calls_, c = r.signers - 1, sign(no, True)[4], dict(smp.C, columns=columns)
    new, old_ = smp.upload(r.signers, x[2], 5, m, c), smp.upload(r.signers, x[2], 5)
    more = calls_ * o * (smp.counters("P", VALUES + 20, c) - smp.counters("P", VALUES + 20)) + anchor * o * HANDLE
    z = projected(o, m, anchor)
    return x[0][0] + new[0] - old_[0] + more + z[0], x[0][1] + new[1] - old_[1] + more + z[1]


def leaves(links, columns=20):
    """The chain of a leaf's entry for this many links of one prover, with the bits of a difference and of a long key, and log2 of the factor."""
    dim, n = 39 * 256, 2 * columns * links
    for m in range(1, 12):
        top = weights(m + 1)[-1]
        for a in sorted({int(top * i / 40) for i in range(1, 41)}):
            ch = (m, a)
            s0, f = xr.hinted(width((1, 0)), n / (width(ch) ** 2 - mp.mpf("6.25")), 3.2)
            if s0 > mp.mpf("3.6") and dim * f < two(-24.3):
                dev = mp.sqrt(64 * width(ch) ** 2 + width((1, 0)) ** 2)
                diff = next(x for x in range(8, 60) if 2 * columns * dim * mp.erfc(two(x - 1) / mp.sqrt(2) / dev) < mp.mpf("1e-8"))
                tag = width(ch) * mp.sqrt(1024 * sum((x - 32) ** 2 for x in range(64)) + sum(x * x for x in range(32)))
                key = next(x for x in range(8, 70) if L2(2.001 * columns * dim) - (two(x - 1) / tag) ** 2 / 2 / mp.log(2) < -109)
                return ch, diff, key, L2(dim * (f + xr.draws((1, 0)) + n * (xr.draws(ch) + sm(mp.mpf("2.5"))))), s0


def lost_x(n, F, joined=1):
    """The bound for a pair on n columns."""
    split = lambda parts, p: prod(2 ** (B * ((n + i) // parts)) // p + 1 for i in range(parts))
    points = max(split(joined, Q), 32 * split(5, P))
    narrow = sum(comb(n, i) * two(-5 * (n - i)) for i in range(F + 1))
    return min(0, L2(two(-5 * n) + narrow + (F + 1) * sum(comb(n, i) * points * two(-B * (n - i)) for i in range(F + 1))))


def scan(n, b, left, F, runs=400000):
    """A cheater lowers a threshold on each digit by single steps until 2^left digits are left, and bears F failures: its rate of narrowing all n columns."""
    return ((np.random.default_rng(7).integers(0, 2 ** b, (runs, n)) >= 2 ** left).sum(1) <= F).mean()


def game(b, nc, f, q):
    """The best mean of Psi at a step of the cheaters' choice, for f pairs with nc columns of b bits and q links each, on guesses of single digits. Solved exactly."""
    @lru_cache(None)
    def one(left, g):
        stay = 2 ** g * (1 + 2.0 ** -b) ** (nc - g)
        fresh = one(left - 1, 0) if left > 1 else 0
        go = 2.0 ** -b * one(left, g + 1) + (1 - 2.0 ** -b) * fresh if g < nc else 0
        return max(stay, go)
    return one(q, 0) ** f


def irreducible(f, p):
    """Rabin's test for a monic polynomial with the lower coefficients f."""
    import sympy
    x = sympy.symbols("x")
    return sympy.Poly([1] + f[::-1], x, modulus=p).is_irreducible


if __name__ == "__main__":
    kb = lambda x: "%.0f; %.0f" % (x[0] / 1e3, x[1] / 1e3)
    check("control: sessions on row 142 take %s, %s and %s (printed 217; 503, 236; 687, 149; 185)" % (kb(session_lp(142, True)), kb(session_lp(142, False)), kb(session_x(142))),
          (kb(session_lp(142, True)), kb(session_lp(142, False)), kb(session_x(142))) == ("217; 503", "236; 687", "149; 185"))
    check("control: phi for one link is %.3f (printed under 3.5); nine digits after 15 lost marks 2^%.1f (printed -79)" % (phi_q(1), L2(comb(15 + 9, 9)) - 99), abs(phi_q(1) - mp.mpf("3.4656")) < 0.001 and round(L2(comb(24, 9)) - 99) == -79)
    check("control: the anchor adds %d; %d bytes to the projection at 17 signers (printed 354 and 324)" % tuple(projected(16, 48, True)), projected(16, 48, True) == [354, 324])
    c = leaves(31)
    check("control: 31 links give differences of %d bits and keys of %d (printed 14 and 24)" % c[1:3], c[1:3] == (14, 24))
    check("control: the bound of lasting_samples_rows.py for one lost mark on samples is 2^%.1f (printed -80)" % xr.lost(100, 1), round(xr.lost(100, 1)) == -80)
    check("control: 24 links on rows send %.2f MB for rows (printed 8.42 with two more rows)" % (24 * 686 * 31 * 16.5 / 1e6), abs(24 * 686 * 31 * 16.5 / 1e6 - 8.42) < 0.01)
    check("control: 48 rows give the printed bound %d and the errors 2^%.2f and 2^%.2f (printed 36, -132.6 and, with the anchor, -131.1)" % (early(48)[1], L2(early(48, False)[0]), L2(early(48)[0])), early(48)[1] == 36 and -132.8 < L2(early(48, False)[0]) < -132.6 and -131.3 < L2(early(48)[0]) < -131.1)
    for b, nc, f, q in ((3, 5, 3, 4), (3, 5, 3, 40), (4, 6, 2, 300), (2, 6, 3, 20)):
        best_, bound = game(b, nc, f, q), (theta(nc, b) * hull(q, b)) ** f
        check("a game on %d pairs, %d columns of %d bits, %d links each: best mean %.2f, bound %.2f; control, the bound for one link %.2f fails" % (f, nc, b, q, best_, bound, theta(nc, b) ** f), theta(nc, b) ** f < best_ <= bound)
    for b, nc, q, F in ((5, 4, 40, 1), (6, 4, 300, 2), (6, 3, 30, 4)):
        got = narrowed(b, nc, q, F)
        check("links and lost marks, %d columns of %d bits, q = %d, F = %d: a play reaches %.2f, bound %.2f; control, the factor for one link %.2f fails" % (nc, b, q, F, got, both_(q, F, nc, b), psi(F, nc, b)), psi(F, nc, b) < got <= both_(q, F, nc, b))
    for F in (1, 2):
        rate, count = scan(6, 4, 2, F), sum(comb(6, i) * 4.0 ** (i - 6) for i in range(F + 1))
        check("a scan narrows six columns of 4 bits to 4 digits with %d failures at %.4f, count %.4f; control, the count with no choice of columns %.4f fails" % (F, rate, count, 4.0 ** (F - 6)), 4.0 ** (F - 6) < rate <= 1.03 * count)
    print("1. Links per pair q | log2 phi at 17 of 25, 13 of 19, the worst T at N = 32 | eps_col on rows, on samples | rows of G, tests, lanes and kB: tossed; plain | samples: chain, bits, kB")
    for e in (0, 6, 10, 20, 22, 30):
        q, d = 2 ** e, 8 if e <= 24 else 9
        nc = 23 + d
        f = phi_q(q, nc)
        out = []
        for toss in (True, False):
            m, t, l = fit(f, toss)
            out.append("%d (%d), %d, %d: %s" % (m, early(m)[1], t, l, kb(session_lp(142, toss, m=m, t=t, lanes=l, d=d, anchor=True))))
        cols = 20 if e <= 24 else 22
        c = leaves(31 * q, cols)
        mx = next(x for x in range(48, 60) if early(x)[0] + 1 / mp.mpf(Q) <= two(-128))
        print("2^%d | %.1f, %.1f, %.1f | %.1f, %.1f | %s | %d columns, %s, %d, %d, iota 2^%.1f, sigma_0 %.2f: %s" % (
            e, L2(f), L2(phi_q(q, nc, 12, 7)), max(L2(phi_q(q, nc, T - 1, 33 - T)) for T in range(2, 33)), L2(144 * q) - B * (d + 1), L2(144 * q) - 5 * cols, "; ".join(out), cols, c[0], c[1], c[2], c[3], c[4], kb(session_x(142, cols, True, mx))))
    print("   the early test with the anchor: rows | log2 error | bound in units of 2^140: " + "; ".join("%d | %.1f | %d" % (m, L2(early(m)[0]), early(m)[1]) for m in (48, 56, 60, 64)))
    print("   with no change of constants at q = 2^20: a run 2^%.1f, a hashed call of Check 2^%.1f, a tossed group 2^%.1f" % (L2(phi_q(2 ** 20) * (early(48)[0] + 1 / mp.mpf(Q))), L2(9 * phi_q(2 ** 20) * mp.mpf(P) ** -5), L2(phi_q(2 ** 20) * mp.mpf(P) ** -3)))
    r = dict(engine.ROWS["late 256"], m=56, b1=early(56)[1] * 2 ** 140, lanes=6)
    keep = [x for x in lp.figures("late 256", r) if x[0].startswith(("sigma_0", "log2 (iota", "log2 of a claim", "log2 share", "honest"))]
    check("the other conditions of a session hold at 56 rows and six lanes: " + ", ".join("%s %s" % (x[0], mp.nstr(x[1], 5)) for x in keep[:2]), all(x[3] for x in keep))
    for l in (4, 6):
        a = next(a for a in range(1, 200) if irreducible([-a, -1] + [0] * (l - 2), Q))
        print("   X^%d - X - %d is irreducible modulo Q" % (l, a))
    fitted = lambda no: dict(zip(("m", "t", "lanes"), fit(phi_q(2 ** 20, 31, by[no].t - 1, {17: 9, 13: 7}[by[no].t]), True)))
    print("   other rows at q = 2^20, tossed rows; samples: " + "; ".join("%d: %s; %s" % (no, kb(session_lp(no, True, anchor=True, **fitted(no))), kb(session_x(no, 20, True))) for no in (141, 143, 147, 203)))
    print("2. Terms of many links")
    ql = 180 * 2 ** 20
    print("   terms of the transfers at 180 q set-ups and 540 q calls, q = 2^20: MLWE %.1f bits of 75.9; a hash call 2^%.1f; 2^%.1f with no call" % (9 + L2(ql), L2(ql) - 248.9, L2(ql * (two(-125) + two(-212) + 4.5 * two(-128)))))
    m, t_, l = fit(phi_q(2 ** 20, 32), True)
    print("   q = 2^20 at d = 9: eps_col 2^%.1f, %d rows, %d tests, %d lanes, %s kB; long tags m L 2^-109: 2^%.1f, and 2^%.1f at q = 2^30; n_L eps_one on rows 2^%.1f" % (
        L2(144 * 2 ** 20) - 110, m, t_, l, kb(session_lp(142, True, m=m, t=t_, lanes=l, d=9, anchor=True)), L2(9 * 31 * 2 ** 20) - 109, L2(9 * 31 * 2 ** 30) - 109, L2(144 * 2 ** 20 * theta(31) / Q)))
    print("   for 2^-99 a pair at q = 2^20: d = 10, %s kB" % kb(session_lp(142, True, d=10, anchor=True, **dict(zip(("m", "t", "lanes"), fit(phi_q(2 ** 20, 33), True))))))
    for e in (10, 20, 30):
        ch, diff = leaves(31 * 2 ** e, 20 if e < 25 else 22)[:2]
        miss = sum(20 * 39 * 256 * mp.erfc(two(diff - 1) / mp.sqrt(2 * (n * width(ch) ** 2 + width((1, 0)) ** 2))) for n in (64, 32))
        print("   q = 2^%d: a difference of an honest link passes its bits with 2^%.1f; the early test errs with 2^%.2f" % (e, L2(miss), L2(early({10: 52, 20: 56, 30: 60}[e])[0])))
    print("   finite draws of a link on samples: 44 trees, 9,984 entries, 42 normals and one rounding each: 2^%.1f" % (L2(44 * 9984 * 43) - 400))
    print("3. Lost marks F on one link | rows: log2 bound at 31 columns, log2 phi | k, d, rows of G, tests, lanes, kB (tossed), MB of rows in the set-up | samples: the count of the base, the bound, the play | columns for 2^-99, kB")
    for F in (0, 1, 2, 4, 8, 16, 32, 64, 128):
        d = next(d for d in range(8, 200) if L2(comb(F + d + 1, d + 1)) - B * (d + 1) <= -99)
        opts = []
        for k in range(max(12, d + 1), max(12, d + 1) + 8):
            m, t, l = fit(phi_f(F, 2 * k - 1 + d), True, False)
            opts.append((session_lp(142, True, m=m, t=t, lanes=l, k=k, d=d), k, m, t, l))
        s, k, m, t, l = min(opts)
        wide_ = L2(phi_f(F, 2 * k - 1 + d))
        r = dict(engine.ROWS["late 256"], m=m, b1=early(m, False)[1] * 2 ** 140, lanes=6, k=k, d=d)
        bad += not all(x[3] for x in lp.figures("late 256", r) if x[0].startswith(("dimension", "the sum over", "sigma_0", "log2 (iota", "log2 of a claim", "log2 share", "honest")))
        bad += not setup.conditions(setup.Form(degree=256, rank=32, bits=132, k=k, d=d, **setup.LATE))["holds"]
        row = "%d | %.1f, %.1f | phi %.1f at %d, %d, %d (%d), %d, %d, %s, %.1f" % (F, min(0, L2(comb(F + 9, 9)) - 99), L2(phi_f(F, 31)), wide_, k, d, m, early(m, False)[1], t, l, kb(s), 24 * (up(8192, k) + 3) * (2 * k - 1 + d) * 16.5 / 1e6)
        if F <= 8:
            n = next((n for n in range(20, 90) if lost_x(n, F, 3) <= -99), None)
            j = n and next(j for j in (1, 2, 3) if lost_x(n, F, j) <= -99)
            row += " | %.1f, %.1f (%.1f on two joined digits), %.0f | " % (L2(comb(40961 + F, F)) - 100, lost_x(20, F), lost_x(20, F, 2), -5 * (20 - F)) + ("%d columns, %d joined, %s" % (n, j, kb(session_x(142, n))) if n else "none over a field of degree 5")
        print(row)
    for F in (256, 512):
        d = next(d for d in range(6, 200) if L2(comb(F + d + 1, d + 1)) - 13 * (d + 1) <= -99)
        s, k, m, t, l = min((session_lp(142, True, m=m, t=t, lanes=l, k=k, d=d), k, m, t, l) for k in range(d + 1, d + 6) for m, t, l in [fit(phi_f(F, 2 * k - 1 + d, b=13), True, False)])
        print("   digits of 13 bits, F = %d: k, d = %d, %d, %d rows, %d tests, %d lanes, %s kB, %.1f times the leaves" % (F, k, d, m, t, l, kb(s), 4 * (2 * k - 1 + d) / 31))
    for F in (2, 16, 64, 128):
        d = next(d for d in range(8, 200) if L2(comb(F + d + 1, d + 1)) - B * (d + 1) <= -99)
        s, k, m, t, l = min((session_lp(142, True, m=m, t=t, lanes=l, k=k, d=d), k, m, t, l) for k in range(max(12, d + 1), max(12, d + 1) + 8) for m, t, l in [fit(phi_f(F, 2 * k - 1 + d, m=9 * 2 ** 10), True, False)])
        print("   at the cap of 2^10 set-ups, F = %d: k, d = %d, %d, %d rows, %d tests, %d lanes, %s kB" % (F, k, d, m, t, l, kb(s)))
    print("   the early test with no anchor: " + "; ".join("%d rows 2^%.2f" % (m, L2(early(m, False)[0])) for m in (48, 49, 50, 56, 63)) + "; on samples at F = 1 and q = 2^20: 2^%.1f" % (L2(144 * 2 ** 20) + lost_x(20, 1)))
    print("   samples at 20 columns, the bound and a scan of all columns: " + "; ".join("F = %d: %.1f, %.1f" % (F, lost_x(20, F), L2(sum(comb(20, i) * (mp.mpf(31) / 32) ** i * two(-5 * (20 - i)) for i in range(F + 1)))) for F in (1, 2, 4, 8)))
    form = setup.Form(degree=256, rank=32, bits=132, **setup.LATE)
    fits = lambda n: max(N for N in range(2, 33) if all(x[3] for x in xr.figures(dict(smp.C, columns=n, bar=5 * n, parties=N)) if x[0].startswith(("sigma_0", "log2 iota_K"))))
    for n in (22, 24):
        more = {x[0]: x[1] for x in xr.figures(dict(smp.C, columns=n, bar=5 * n, parties=25))}
        print("   at %d columns and N = 25: a false mark at the caps 2^%.2f, a tossed column test 2^%.1f" % (n, more["the same for a session at the caps, 691 values and 992 pairs"], L2(mp.mpf(comb(n * 2047, 2)) / 63 * mp.mpf(Q) ** -2)))
        print("   samples at %d columns: the set-up sends %.1f MB more, the store holds %.0f MB in place of %.0f, the hints fit up to N = %d, the errors of a proof sum to 2^%.1f" % (
            n, (smp.total(form, smp.Keys(columns=n))[0] - smp.total(form)[0]) / 1e6, smp.store(form, smp.Keys(columns=n)) / 1e6, smp.store(form) / 1e6, fits(n), L2(mp.mpf(comb(n * 2047, 2)) / 63 * mp.mpf(P) ** -5 + two(-195.8))))
    print("   at F = 256: d = %d, and phi = 2^%.0f passes the 2^68 that two covers of Check bear" % (17, L2(phi_f(256, 2 * 18 - 1 + 17))))
    print("   the factor of the column test with 64 points left: 2^%.1f; five lanes modulo P 2^%.1f; with the test of shortness 2^%.1f" % (
        L2(mp.mpf(comb(20 * 2047, 2)) / 63), L2(mp.mpf(comb(20 * 2047, 2)) / 63 * mp.mpf(P) ** -5), L2(mp.mpf(comb(20 * 2047, 2)) / 63 * mp.mpf(P) ** -5 + two(-195.8))))
    print("   the wider leaves at q = 2^20 add %.1f MB to the set-up on samples" % (24 * 40 * 39 * 256 * (leaves(31 * 2 ** 20)[1] - 14) / 8e6))
    for q, F, d in ((2 ** 20, 1, 9), (2 ** 20, 4, 10), (3652, 31, 12), (3652, 7, 10)):
        s, k, m, t, l = min((session_lp(142, True, m=m, t=t, lanes=l, k=k, d=d, anchor=True), k, m, t, l) for k in range(max(12, d + 1), max(12, d + 1) + 6) for m, t, l in [fit(phi_qf(q, F, 2 * k - 1 + d), True)])
        print("   q = %d links and F = %d lost marks on each: log2 phi %.1f, eps_col 2^%.1f, k, d = %d, %d, %d rows (%d, 2^%.2f), %d tests, %d lanes, %s kB" % (
            q, F, L2(phi_qf(q, F, 2 * k - 1 + d)), L2(144 * q * comb(F + d + 1, d + 1)) - B * (d + 1), k, d, m, early(m)[1], L2(early(m)[0]), t, l, kb(s)))
    print("   at N = 32, q = 2^20 and F = 4 the worst T gives phi = 2^%.1f; the least factor of a pair on these lines is %.2f; a turn toward 24 partners sends %.2f; %.2f MB" % (max(L2(phi_qf(2 ** 20, 4, 35, T - 1, 33 - T)) for T in range(2, 33)), min((1 + (F + 1) / (two(B) - F)) ** 31 * (1 - 1 / (two(B) / (2 * F + 1) - 1)) for F in (1, 4, 7, 31)), 24 * TURN[0] / 1e6, 24 * TURN[1] / 1e6))
    print("   an honest link on samples fails with 2^%.1f; its events of Lemma M1 2^%.1f, at 25 columns 2^%.1f; on rows 2^%.1f" % (L2(8194 * 20) - 64.7, L2(comb(40, 2) * mp.mpf(P) ** -4 + two(-244)), L2(comb(50, 2) * mp.mpf(P) ** -4 + two(-239)), L2(theta(31) / Q)))
    print("4. Rationing by a clock: one start a partner each ten minutes for ten years is 2^%.1f; one failure a day for ten years is %d, for a month 30" % (L2(10 * 365.25 * 144), 10 * 365.25))
    print("   to read a pair: rows %d sessions and %d lives in the mean; samples 20 lives by steps (about %d sessions) or 110 by halves (220 sessions); a stored key of 32 bytes %d calls and %d failures" % (9 * 2049 // 2, 9 * 2047 // 2 + 1, 20 * 1024, 32 * 257 // 2, 32 * 255 // 2))
    print("FAILED" if bad else "all checks hold")
    sys.exit(int(bad > 0))
