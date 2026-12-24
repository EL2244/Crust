#!/usr/bin/env python3
"""Numbers in proofs/glaze-quantum.md: counts at the caps, small constants of the proof, and the terms in quantum queries.
Run: python3 glaze_quantum_terms.py   (from code/calc/variants; needs mpmath; a few seconds)
"""
from math import ceil, comb, floor, log2, pi

import mpmath as mp

mp.mp.prec = 200
two, rt = (lambda e: mp.mpf(2) ** e), mp.sqrt
lg = lambda x: float(mp.log(x, 2))
above = lambda x: ceil(10 * x - 1e-6) / 10
below = lambda x: floor(10 * x + 1e-6) / 10
P = 240 * 8380417 * 2 ** 13 + 1
D0 = two(-512)
QA, RUNS = 2 ** 72, 2 ** 64
failed = []


def check(ok, text):
    print("   %s: %s" % ("ok" if ok else "FAIL", text))
    if not ok:
        failed.append(text)


# T, N, signers, attempts in a block: specs/glaze.md Tables 1 and 3, specs/glaze-centred.md Table 1
ROWS = [(5, 7, 5, 8), (6, 9, 6, 12), (7, 10, 7, 18), (8, 12, 8, 28), (9, 13, 9, 41), (11, 15, 11, 90), (13, 19, 13, 249), (14, 20, 14, 375),
        (8, 8, 8, 12), (12, 12, 12, 35), (16, 16, 16, 100), (20, 20, 20, 296),
        (5, 5, 5, 3), (8, 8, 8, 4), (17, 17, 17, 13), (5, 7, 5, 3), (5, 7, 6, 3), (5, 7, 7, 3), (13, 19, 13, 18), (13, 19, 19, 8), (17, 25, 17, 47),
        (17, 25, 25, 12), (13, 19, 13, 59), (17, 25, 17, 228), (5, 7, 5, 7), (5, 7, 6, 6), (5, 7, 7, 5), (13, 19, 13, 222), (13, 19, 19, 39),
        (17, 25, 18, 372), (17, 25, 25, 95),
        (5, 7, 5, 6), (6, 9, 6, 8), (7, 10, 7, 12), (8, 12, 8, 17), (9, 13, 9, 24), (11, 15, 11, 44), (13, 19, 13, 95), (13, 19, 14, 48),
        (13, 19, 16, 31), (13, 19, 19, 24), (14, 20, 14, 136), (17, 25, 17, 388), (17, 25, 18, 154), (17, 25, 19, 100), (17, 25, 21, 68),
        (17, 25, 25, 50), (8, 8, 8, 8), (12, 12, 12, 20), (16, 16, 16, 48), (17, 17, 17, 58), (20, 20, 20, 106), (13, 19, 13, 28),
        (17, 25, 17, 76), (17, 17, 17, 20), (13, 19, 13, 12), (17, 25, 17, 25), (17, 25, 25, 9), (17, 17, 17, 9)]

# bits of a digest and of a salt; combinations, points, positions, polynomials of the test, d0, degree of a check (code/glaze/proof/src/params.rs)
SETS = {192: (384, 192, 5, 6, 27, 20, 82, 189), 228: (512, 256, 6, 7, 32, 22, 90, 198)}


def errors(level, drop=0):
    """The degree test, the combinations, the points, the positions with the work, the positions of the own proof; the size of a witness."""
    _, _, rho, lp, q, eta, d0, deg = SETS[level]
    q, d0 = q - drop, d0 - drop
    f = mp.mpf
    return (f(comb(8192, d0 + 2)) / f(P) ** eta, f(P) ** -rho, f(comb(deg, lp)) / comb(P - 2 ** 20, lp),
            f(comb(d0, q)) / comb(8192, q) / 4096, f(1) / comb(8192, q) / 4096, 1 + 14 * (d0 + 2))


def search(q, d, n, eps):
    return (rt(n * eps) + 2 * rt(d * q * eps)) ** 2


def beside(q, d, n, eps, size, delta):
    a = mp.pi * (rt(eps) + rt((2 * size + 2) * (q + n) * delta)) * rt(d * q) + 2 * rt(2) * n * rt(3 * (q + n) * delta)
    return (a + rt(3 * n * eps + 2 * a * rt(2 * n * eps))) ** 2


def terms(q, d, row=(7, 10, 7), level=228, handed=None, n=two(96), runs=two(64), ell=two(87), deals=1, rate=mp.mpf("1.03"), guess=1, drop=0, short=-331):
    """The terms of Theorem 1, or of Corollary 2 with handed = 1 or 2 for the form of the own keys, with all advantages and all terms that
    read no query set to zero. The last bracket keeps its factor, under 0.49 bit, and the order 5,975. row is T, N and the largest signer set."""
    t, parties, signers = row[:3]
    s, u, m, k, out = q + n, d * q * two(-256), parties - t + 1, signers - 1, {}
    delta, salt = two(-SETS[level][0]), two(-SETS[level][1])
    e0, e1, e2, e3, _, size = errors(level, drop)
    pairs = max(1, comb(m, 2))
    if handed:
        deals, rate = 0, 1
    more = 1 if handed == 2 else 0
    out["col"] = 4 * (2 * rt(2 * d * q) + rt(n)) ** 2 * s * delta
    out["cap"] = search(q, d, n, two(max(-306, short)))   # the larger share: a long work, or a short stream
    out["x32"] = 2 * rt(u) * (32 * rt(deals) + rt(pairs) + rt(m) + 1 + more)
    out["salt"] = 2 * rt(d * q * salt)
    out["x64"] = 2 * rt(5 * d * q * runs * D0)
    out["sr"] = 2 * mp.pi * rt(6 * k * s * D0) * (2 * k * rt(d * q) + k * n)
    out["new"] = rt(12 * s * runs * D0)
    out["id"] = (rt(runs ** 2 * (two(-257) + 2 * D0) + 4 * s * runs * D0 + two(-990)) + 4 * rt(s * runs * D0) + out["sr"]) ** 2
    out["second"] = search(q, d, n, delta)
    out["ext"] = 8 * s * rt(ell * delta)
    out["bind"] = min((mp.pi * rt(2 * d * q) + 2 * rt(2) * n) ** 2, 2 * (4 * q + rt(5 * n)) ** 2) * (s + ell) * delta
    out["deg"] = beside(q, d, n, e0, size, delta)
    out["luck"] = search(q, d, n, e1) + search(q, d, n, e2) + search(q, d, n, e3)
    small = (n * two(-256) * (256 * deals + pairs + m + 2 + more) + n * salt + n * n * two(-510) + out["second"] + out["new"] ** 2 + out["id"]
             + (2 ** 14 * deals ** 2 + (64 * deals + 1) * parties ** 4 + 2 * runs ** 2) * two(-256))
    inner = (rt(out["bind"] + out["deg"] + out["luck"] + two(0.49) * out["ext"] ** (2 - 2 / mp.mpf(5975))) + out["ext"]) ** 2
    roots = out["x32"] + out["salt"] + out["x64"] + out["sr"] + out["new"]
    out["all"] = guess * (out["col"] + out["cap"] + (two(-300) if handed else 0) + (rt(small + rate * inner) + roots) ** 2) + (search(q, d, n, two(-306)) if guess > 1 else 0)
    return out


def sealed(q, d, inner, calls=two(72), signers=20, digest=384):
    """Theorem 11 of proofs/resets-lift-glaze.md around a bound for the counted game, with one seed for each input."""
    c = signers * calls
    e = c / (two(256) - c) + calls ** 2 * two(-257) + 4 * (2 * rt(2 * d * q) + rt(2 * calls)) ** 2 * (q + 2 * calls) * two(-digest)
    return (rt(inner + e) + 2 * rt(d * q * two(-256)) + 2 * rt(d * q / (two(256) - c))) ** 2


def void(d, f):
    lo, hi = float(d), 256.0
    if f(two(lo), two(d)) >= 1:
        return None
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(two(mid), two(d)) < 1 else (lo, mid)
    return lo


def show(x):
    return "%.1f" % above(lg(x)) if x < 1 else "void"


def show_void(v):
    return "2^%.1f" % below(v) if v else "all Q"


if __name__ == "__main__":
    print("1. The errors of the argument, log2: degree test, combinations, points, positions, own positions; entries of a witness")
    for level, want in ((192, (-207.0, -219.5, -218.1, -198.2, -269.8)), (228, (-242.6, -263.4, -254.0, -229.2, -310.2))):
        e = errors(level)
        check(tuple(above(lg(x)) for x in e[:5]) == want and e[4] < e[3], "%d bits: %s; %d" % (level, " ".join("%.2f" % lg(x) for x in e[:5]), e[5]))

    print("2. Counts at Q_a = 2^72 and Q_run = 2^64, over the %d rows" % len(ROWS))
    marks = max((t - 1) * (4 * (QA + QA / kb) + 2 ** 14 * QA / kb) + s * RUNS for t, n, s, kb in ROWS)
    calls = max(min(s, n - t + 1) * (QA / kb * (2 ** 15 + 2 ** 20 + 64 + (s - 1) * (32 * 14 + 48)) + QA * (s + 140)) for t, n, s, kb in ROWS) + RUNS * 2 ** 17
    # a run may also pass Pool1 with no toss after it: under 2^16 attempts, 2^14 + 8 calls for each block and four for each attempt
    calls += RUNS * max(2 ** 16 // kb * (2 ** 14 + 8) + 4 * 2 ** 16 for t, n, s, kb in ROWS)
    heavy = max(32 * (t - 1) * (2 ** 14 + 34) for t, n, s, kb in ROWS)
    check(marks <= 2 ** 87 and calls <= 2 ** 94 and heavy <= 2 ** 24,
          "marks 2^%.1f; honest calls on blocks, attempts and runs 2^%.1f; marks in 32 heavy draws 2^%.1f" % (log2(marks), log2(calls), log2(heavy)))
    check(max(s for t, n, s, kb in ROWS) == 25 and max(n - t + 1 for t, n, s, kb in ROWS) == 9, "at most 25 signers and m = 9")

    print("3. Small constants")
    top, low = 7.07 * 129 ** 0.5, 257 ** 0.5 / 2
    a_low, a_top = 63 - 28 - log2(top) - 0.001, 63 - 28 - log2(low) + 0.001
    side = (8 * (2 ** 27 + 1) * 2 ** 20 / 2 ** a_low + 16) * 2.0 ** -28 + 2 * 2.0 ** -16
    mass = 33 + 1 + 127 * log2(side ** 2 / (2 * pi) * (1 + 2.0 ** -35))
    check((72 * 0.6931472) ** 0.5 < 7.069 and a_low > 28.6 and a_top < 33 and side < 2 ** -6.5 and 34 - 127 * 15.6 < -1900 and 2.0 ** -13 / (2 * pi) * 1.001 < 2 ** -15.6 and 50.01 - 28.6 - 28 < -6.55,
          "rotation: |a| between 2^%.2f and 2^%.2f, side 2^%.2f, mass 2^%.0f" % (a_low, a_top, log2(side), mass))
    work = 2 ** 20 * log2(1 - 2.0 ** -12)
    check(work + 63 < -306, "2^20 tries of the work fail with 2^%.1f, from one of 2^63 starts with 2^%.1f" % (work, work + 63))
    five = 272 + 5 * 256 - 4 * 512 - log2(120)
    check(five < -502 and 2.0 ** -502 + 2.0 ** -800 < 2.0 ** -500 and 4 * 2.0 ** -700 < 2.0 ** -690, "five preimages of one digest under one name: 2^%.1f" % five)
    check((6 ** 0.5 + 1) ** 2 < 12 and 72 + 4 - 671 * log2(P) < -1900, "masses of new names: (sqrt 6 + 1)^2 = %.2f" % ((6 ** 0.5 + 1) ** 2))
    back = (256 + 64 - 1900) / 2
    fresh = (256 + 72 + log2(81) - 5000) / 2
    check(back + 3 < -700 and fresh + 2 < -2300 and (256 - 880) / 2 + 1 < -300 and 272 + 512 - 4096 < -2000,
          "roots at s = 2^256: the fresh start 2^%.0f, inputs of a pick 2^%.0f, the name of a handed key 2^%.0f" % (back, fresh, (256 - 880) / 2))
    share = (1 + 1 + 1 + 9 + 25 + 1 + 4 + 2 * 256) / 2 / 2 ** 14 + (5 + 1) / 2 ** 7 + 1
    check(share < 4, "terms in n^2 2^-512 at n >= 2^7 Q_run: %.2f of 4" % share)
    lam = 4 * log2(P) + 10
    check(round(lam) == 186 and round(lam - 64) == 122, "a fresh start on the link and the shifts alone: %.1f bits, void from s = 2^%.1f at 2^64 runs" % (lam, lam - 64))

    print("4. Controls on the rules: figures of Table 4 in proofs/quantum-lift.md and of Table 2 in proofs/pingo-quantum.md")
    c = (lg(search(two(128), two(64), 0, two(-256))), lg(4 * (2 * rt(2 * two(192)) + rt(two(104))) ** 2 * two(128) * D0))
    check([round(v) for v in c] == [-62, -187], "a search on 32 bytes %.1f, collisions %.1f" % c)
    weak = terms(two(128), two(64), drop=1)["all"] / terms(two(128), two(64))["all"]
    check(weak > 50, "control: one position fewer raises the sum by 2^%.1f" % lg(weak))
    check(lg(search(two(128), two(64), 0, RUNS * two(-256))) > 0, "control: a free search for one of 2^64 pool ids of 32 bytes is void at D = 2^64")

    print("5. log2 of each term at 7 of 10, n = 2^96 (squares of the terms beside a root)")
    ROOTS = ("x32", "salt", "x64", "sr", "new", "ext")
    for level, q in ((228, 128), (192, 96), (192, 128)):
        for d in (32, 64, 96):
            out = terms(two(q), two(d), level=level)
            print("   %d bits, Q = 2^%d, D = 2^%d: " % (level, q, d) + ", ".join("%s %.1f" % (k, lg(v ** 2 if k in ROOTS else v)) for k, v in out.items()))

    print("6. D | 228 bits: all at Q = 2^128; void from | 192 bits: all at Q = 2^96, 2^128; void from | search among 2^225 challenges at Q = 2^128")
    for d in (32, 64, 96):
        wide, low = (lambda q, dd: terms(q, dd)["all"]), (lambda q, dd: terms(q, dd, level=192)["all"])
        print("   2^%d | %s; %s | %s, %s; %s | %d" % (d, show(wide(two(128), two(d))), show_void(void(d, wide)), show(low(two(96), two(d))),
                                                    show(low(two(128), two(d))), show_void(void(d, low)), d + 128 - 225))
    print("   192 bits, D = 2^64: void from DQ = 2^%.2f" % (64 + void(64, lambda q, dd: terms(q, dd, level=192)["all"])))
    print("   in units of DQ 2^-228 at D = 2^64, 228 bits: all %.2f, the three challenges %.2f" % tuple(float(terms(two(128), two(64))[k] / two(-36)) for k in ("all", "luck")))
    spread = [lg(terms(two(128), two(64), row=r)["all"]) for r in ROWS]
    spread192 = [lg(terms(two(96), two(64), row=r, level=192)["all"]) for r in ROWS]
    check(max(spread) - min(spread) < 0.05 and max(spread192) - min(spread192) < 0.05, "over all rows at D = 2^64: %.2f to %.2f at 228 bits, %.2f to %.2f at 192" % (min(spread), max(spread), min(spread192), max(spread192)))
    print("   228 bits, D = 2^64, n = 2^94, 2^104, 2^112:", [show(terms(two(128), two(64), n=two(e))["all"]) for e in (94, 104, 112)],
          "; 192 bits at Q = 2^96:", [show(terms(two(96), two(64), n=two(e), level=192)["all"]) for e in (94, 104, 112)])
    moved = max(lg(terms(two(q), two(64), row=r, level=v, n=two(112))["all"] / terms(two(q), two(64), level=v)["all"]) for v, q in ((228, 128), (192, 96)) for r in ROWS)
    check(moved < 0.1, "n = 2^112 on the worst row moves a sum by %.2f bit" % moved)
    least = max(lg(terms(two(q), two(d), level=v, short=-256)["all"] / terms(two(q), two(d), level=v)["all"]) for v, q in ((228, 128), (192, 96), (192, 128)) for d in (32, 64, 96))
    check(least < 0.001, "streams at the least lengths of FIPS 204 move a sum by under 2^%d bit" % ceil(log2(least)))
    print("   228 bits, D = 2^64, n_d = 1, 2^10, 2^20:", [show(terms(two(128), two(64), deals=2 ** e)["all"]) for e in (0, 10, 20)])
    print("   a handed key, both forms, D = 2^64:", [show(terms(two(128), two(64), handed=h)["all"]) for h in (1, 2)])

    print("7. The sealed form and the guess, 228 bits, Q = 2^128: D | sealed with digests of 48 bytes, of 64; void from | guess at 7 of 10, 8 of 8, 17 of 25")
    for d in (32, 64, 96):
        seal = [lambda q, dd, b=b: sealed(q, dd, terms(q, dd)["all"], digest=b) for b in (384, 512)]
        g = [show(terms(two(128), two(d), row=r, guess=comb(r[1], r[0] - 1))["all"]) for r in ((7, 10, 7), (8, 8, 8), (17, 25, 17))]
        print("   2^%d | %s, %s; %s, %s | %s" % (d, *(show(f(two(128), two(d))) for f in seal), *(show_void(void(d, f)) for f in seal), ", ".join(g)))
    print("all checks hold" if not failed else "a check failed")
