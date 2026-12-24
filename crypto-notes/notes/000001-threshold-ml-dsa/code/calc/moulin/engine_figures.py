#!/usr/bin/env python3
"""Figures of the proof of the unaided Moulin preprocessing engine (proofs/moulin-unaided-engine.md).

Run: python3 engine_figures.py           prints each figure and whether its condition holds
     python3 engine_figures.py --plant   changes one constant at a time; each change must fail a condition
It needs mpmath. Logarithms are base 2 unless said. Exact integers are used where they suffice.
"""
import sys
from math import comb
import mpmath as mp

mp.mp.prec = 400
L2 = lambda x: mp.log(mp.mpf(x), 2)
q = 8380417


def constants(**over):
    c = dict(P=240 * q * 2**13 + 1, p=[2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103], n=16384,
             Ups=29 * 2**54, Theta=2**40, bkey=27 * 2**38, pb=[17 * 2**127, 5 * 2**39, 3 * 2**42],
             bz=4600, bK=27 * 2**45, bL=19 * 2**151, hL=9 * 2**152, mL=15 * 2**134, hK=3 * 2**47,
             mK=17 * 2**15, radix=45, digits=8, rows=176, pairs=192, norm=5, parties=128, cap=4050)
    c.update(over)
    return c


def is_prime(x):
    """Miller-Rabin with the first twelve primes as bases, which is exact below 3.18 * 10^23."""
    if x < 2:
        return False
    d, s = x - 1, 0
    while d % 2 == 0:
        d, s = d // 2, s + 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        y = pow(a, d, x)
        if y in (1, x - 1) or a % x == 0:
            continue
        for _ in range(s - 1):
            y = y * y % x
            if y == x - 1:
                break
        else:
            return False
    return True


def weights(m):
    a = [1, 6]
    while len(a) < m:
        a.append(7 * a[-1] - a[-2])
    return a[:m]


def width(ws, s=mp.mpf(13.2)):
    return s * mp.sqrt(sum(mp.mpf(w) ** 2 for w in ws))


def chain(m, last=None):
    ws = weights(m)
    return ws + ([last * ws[-1]] if last else [])


def sm(s):
    return 2 * mp.nsum(lambda j: mp.e ** (-2 * mp.pi**2 * s**2 * j**2), [1, mp.inf])


def figures(c):
    out = []
    def hold(name, value, bound, less=True):
        ok = value < bound if less else value > bound
        out.append((name, value, bound, ok))
    P, p, n = c["P"], c["p"], c["n"]
    Q1, Q2, Q3 = p[0] * p[1] * p[2] * p[3], p[0] * p[1] * p[2], p[1] * p[2]
    # Lemma 2: primes and rings.
    hold("primes that are not prime", sum(1 for x in [P] + p if not is_prime(x)), 1)
    hold("primes that are not 17 mod 32", sum(1 for x in p if x % 32 != 17), 1)
    rt = pow(7, (P - 1) // (2 * n), P)
    hold("rt^n + 1 mod P (zero)", (pow(rt, n, P) + 1) % P, 1)
    hold("log2 128^64 - log2 p_2^16", 64 * L2(128) - 16 * L2(p[2]), 0)
    bdi = 22 * 11586
    hold("22 n / sqrt 2 against beta_di", 22 * n / mp.sqrt(2), bdi)
    hold("log2 P against 45^8", L2(P), 8 * L2(c["radix"]))
    out.append(("room of P < 45^8, bits", 8 * L2(c["radix"]) - L2(P), 0, True))
    # Lemma 4.
    bker = 256 * c["bz"]
    hold("log2 (Theta + 1) 128 beta_ker", L2((c["Theta"] + 1) * 128 * bker), min(67.2, L2(Q3)))
    hold("128 beta_ker against Theta", 128 * bker, c["Theta"])
    hold("66 b_z against beta_ker", 66 * c["bz"], bker)
    # Lengths.
    ln = [128 * mp.sqrt(x) / 5 for x in c["pb"]]
    for i, (v, b) in enumerate(zip(ln, [70.23, 25.34, 26.48])):
        hold("log2 len_%d" % (i + 1), L2(v), b)
    for i, Q in enumerate([Q1, Q2, Q3]):
        hold("4 len_%d against Q_%d" % (i + 1, i + 1), 4 * ln[i], Q)
    # Lemma 6.
    wnz = width(chain(16, 3))
    hold("width of nz over P (must exceed 7.66)", wnz / P, 7.66, less=False)
    s2ph = (mp.mpf("7.66111") * P) ** 2 + mp.mpf(p[0]) ** 2 / 12
    hold("width of nz over P under 7.66111", wnz / P, mp.mpf("7.66111"))
    bph = mp.sqrt(mp.mpf("1.01596") * 176 * n * s2ph)
    bpl = mp.sqrt(mp.mpf("1.085069") * 4 * n * mp.mpf("4.2") ** 2)
    tail = lambda k, d: mp.e ** (-k * (d - mp.log(1 + d)) / 2)
    hold("log2 chance of a long phase list", L2(tail(176 * n, mp.mpf("0.01596")) + 8 * mp.mpf("0.096") ** 2048), -262)
    hold("log2 chance of a long pl_2", L2(tail(4 * n, mp.mpf("0.085069"))), -161.93)
    od = mp.mpf(5) / 2 * bdi * bph**2
    hold("log2 bound on od", L2(od), 137.39)
    hold("od against m_L", od, c["mL"])
    s = mp.mpf("4.2"); u = mp.mpf("0.77")
    tos = 2 * n * (1 + mp.mpf(2) ** -86) * (1 - u**2) ** -128 * mp.e ** (-u * c["mK"] / (64 * s**2))
    u2 = mp.mpf("0.6")
    ton = 2 * n * (1 - u2**2) ** -512 * mp.e ** (-u2 * c["mK"] / (32 * s**2))
    hold("log2 tail of ch os", L2(tos), -367.1)
    hold("log2 tail of ch on", L2(ton), -509)
    hold("log2 (tails of Lemma 6)", L2(mp.mpf(2) ** -161.9 + mp.mpf(2) ** -367), -161.8)
    # Lemma 12.
    hold("log2 64 len_2 + 256 b_z", L2(64 * ln[1] + 256 * c["bz"]), min(31.34, L2(Q2 / 2)))
    hold("log2 4051 len_3 + 128 48", L2((c["cap"] + 1) * ln[2] + 128 * 48), min(38.46, L2(c["Theta"] / 2)))
    hold("log2 Theta (len_2 + 128 48 + 1/2)", L2(c["Theta"] * (ln[1] + 128 * 48 + mp.mpf(1) / 2)), min(65.34, L2(Q3 / 2)))
    lr = [ln[0] + bph, ln[1] + bpl]
    hold("lr_1 against Q_1 / 2", lr[0], mp.mpf(Q1) / 2)
    hold("lr_2 against Q_2 / 2", lr[1], mp.mpf(Q2) / 2)
    x = 64 * (128 * c["bkey"] + ln[1] ** 2) + 256 * c["bK"]
    y = 64 * (128 * c["bkey"] + ln[1] ** 2 / 2) + 256 * c["bK"]
    hold("x over 2^51", x / mp.mpf(2) ** 51, mp.mpf("186.3"))
    hold("y over 2^51", y / mp.mpf(2) ** 51, mp.mpf("160.7"))
    hold("log2 Upsilon x + y", L2(c["Ups"] * x + y), min(117.40, L2(Q2)))
    hold("Upsilon over 2^51 is 232 (difference)", abs(c["Ups"] / mp.mpf(2) ** 51 - 232), mp.mpf("0.5"))
    tt = mp.mpf(c["norm"]) / 2 * bdi * ln[0] ** 2 + mp.sqrt(c["rows"] * n) * P / 2 * ln[0]
    hold("log2 bound on tt", L2(tt), 159.73)
    hold("log2 128 b_L", L2(128 * c["bL"]), 162.25)
    hold("log2 sum, against Q_1 / 2", L2(tt + 128 * c["bL"]), min(162.49, L2(Q1 / 2)))
    ch = mp.mpf(1) / (comb(128, 32) * 2**32)
    hold("log2 chance of one challenge", L2(ch), -132.22)
    eps = ch + 3 * mp.mpf(2) ** -136.66 + 3 * mp.mpf(p[2]) ** -4 + mp.mpf(P) ** -3
    hold("log2 3 p_2^-4", L2(3 * mp.mpf(p[2]) ** -4), L2(3) - 135.99)
    hold("log2 epsilon_snd", L2(eps), -130.74)
    out.append(("room of epsilon_snd, bits", -130.74 - L2(eps), 0, True))
    two = mp.mpf(2)
    small_terms = two ** (64 - 511) + 2 * two ** (180 - 512) + two ** -93000  # at most this much a run, at the caps
    hold("log2 a run's losses (Lemma 13)", L2(eps + two ** -161.8 + small_terms), -130.71)
    hold("log2 5 Q_h 2^-512 (Lemma 11(a))", L2(5 * two ** (180 - 512)), -329)
    hold("log2 first term of Theorem C, a run", L2(two ** -130.71 + two ** -329 + two ** (64 - 512)), -130.7)
    hold("log2 2 2^25.9 2^-400 + 2^64 2^-512 (Lemma 18, one run)", L2(2 * two ** mp.mpf("25.9") * two ** -400 + two ** (64 - 512)), -373)
    # Lemma 5.
    hold("log2 e^62.5 0.54109^256", L2(mp.e ** mp.mpf("62.5") * mp.mpf("0.54109") ** 256), -136.66)
    g = lambda xx, b, M: mp.nsum(lambda j: mp.e ** (-mp.mpf("2.5") * (xx + j * M) ** 2 / b**2), [-mp.inf, mp.inf])
    bound1 = (1 + 2 * mp.nsum(lambda j: mp.e ** (-40 * j**2), [1, mp.inf]) + mp.e ** mp.mpf(-2.5) + 2 * mp.nsum(lambda j: mp.e ** (-mp.mpf(2.5) * (4 * j - 2) ** 2), [1, mp.inf])) / 2
    hold("Lemma 5, s = 1, the bound for every a and M", bound1, mp.mpf("0.5410880"))
    hold("Lemma 5, s = 1 at a = beta, M = 4 beta", (g(0, 1, 4) + g(1, 1, 4)) / 2, mp.mpf("0.5410879"))
    # Lemma 5, 1 < s <= 2: on each of 20,000 intervals bound (2 - s) S1 + (s - 1) S2 by its ends. M = 4 beta is the worst case.
    gf = lambda xx: sum(mp.e ** (-mp.mpf("2.5") * (xx + 4 * j) ** 2) for j in range(-4, 5))
    worst, steps = mp.mpf(0), 20000
    with mp.workprec(80):
        for i in range(steps):
            lo, hi = 1 + mp.mpf(i) / steps, 1 + mp.mpf(i + 1) / steps
            a = 1 / mp.sqrt(hi)
            s1 = (gf(0) + gf(a)) / 2
            s2 = (3 * gf(0) + 4 * gf(a) + gf(2 * a)) / 8
            worst = max(worst, (2 - lo) * s1 + (hi - 1) * s2)
    hold("Lemma 5, 1 < s <= 2", worst, mp.mpf("0.5410685"))
    big = 3.5 ** -0.5 * (1 + 2 * mp.nsum(lambda i: mp.e ** (-i**2 * mp.pi**2 * 2 / mp.mpf(3.5)), [1, mp.inf])) * (1 + 2 * mp.nsum(lambda j: mp.e ** (-mp.mpf(2.5) * j**2 * 16 / mp.mpf(3.5)), [1, mp.inf]))
    hold("Lemma 5, s >= 2", big, mp.mpf("0.5383333"))
    # Lemma 8: tables and chains.
    def table(fifty_square, top):
        r = [mp.e ** (-mp.mpf(25) * k * k / fifty_square) for k in range(1, top + 1)]
        m = [mp.floor(mp.mpf(2) ** 128 * x / (1 + 2 * sum(r))) for x in r]
        Z = 1 + 2 * mp.nsum(lambda k: mp.e ** (-mp.mpf(25) * k * k / fifty_square), [1, mp.inf])
        Zc = 1 + 2 * sum(r)
        return Z / Zc - 1 + mp.mpf(2) ** -127 * top * Z
    e_small, e_big = table(882, 48), table(8712, 155)
    hold("log2 excess of the small table", L2(e_small), -100.48)
    hold("log2 excess of the wide table", L2(e_big), -104.04)
    rho = (7 + mp.sqrt(45)) / 2
    hold("log2 sm(13.2 / rho)", L2(sm(mp.mpf("13.2") / rho)), -104.62)
    worst = 0
    for m, last in ((16, 3), (21, 4), (5, 3), (6, None), (45, None), (51, None), (13, 3), (15, 2), (3, None)):
        ws = chain(m, last)
        for i in range(1, len(ws)):
            worst = max(worst, mp.sqrt(sum(mp.mpf(w) ** 2 for w in ws[:i + 1]) / sum(mp.mpf(w) ** 2 for w in ws[:i])))
    hold("largest growth of a chain's norm in one step, against rho", worst, rho)
    small_table = [mp.e ** (-mp.mpf(25) * k * k / 882) for k in range(0, 49)]
    hold("largest mass of the small table", 1 / (1 + 2 * sum(small_table[1:])), mp.mpf("0.096"))
    small = 8 * n + 2 * (6144 + 5376)
    masks = 6144 + 4 * n + 2 * 5376 + 6144 + 2 * n
    chains = [(176 * n, 17), (c["pairs"] * n, 45), (256, 22), (256, 6), (256, 6), (24, 51), (2 * n, 14), (2 * n, 16), (masks, 3)]
    draws = sum(k * d for k, d in chains)
    adds = sum(k * (d - 1) for k, d in chains)
    out.append(("small values; draws in chains; additions", small, draws, adds))
    iS = small * mp.log(1 + mp.mpf(2) ** -100.48) + draws * mp.log(1 + mp.mpf(2) ** -104.04) + adds * mp.log(1 + mp.mpf(2) ** -104.62)
    hold("log2 iota_S", L2(iS), -75.791)
    # Lemma 14: hints.
    ws = dict(ym1=width(chain(21, 4)), ym2=width(chain(5, 3)), ym3=width(chain(6)), pm=width(chain(45)),
              lg=width(chain(51)), kd=width(chain(13, 3)), dr=width(chain(15, 2)), ma=width(chain(3)))
    rows = {1: [(256 * 176 * n * P**2, "ym1", "0.0324"), (2 * n * lr[0] ** 2 * P**2, "pm", "0.0035"),
                (mp.mpf("24.03") * (5 * bdi * lr[0]) ** 2 * P**2, "lg", "0.0004")],
            2: [(3 * n * lr[1] ** 2, "kd", "0.0006"), (1024 * 3 * n * lr[1] ** 2, "dr", "0.0006"), (256 * 4 * n, "ym2", "0.0026"), (1024, "ma", "0.0035")],
            3: [(256 * 45056, "ym3", "0.0004"), (1024, "ma", "0.0035")],
            4: [(1024, "ma", "0.0035")]}
    sig = {1: wnz / P, 2: mp.mpf("4.2"), 3: mp.mpf("4.2"), 4: mp.mpf("4.2")}
    size = {1: 176 * n, 2: 4 * n, 3: 45056, 4: 43520}
    nrows = {1: 256 + c["pairs"] * n + 24, 2: 6 * n + 256, 3: 256 + 45056, 4: 43520}
    s0w, sxw, lnf = [mp.mpf(x) for x in ("4.329", "3.953", "4.062", "4.076")], [mp.mpf(x) for x in ("2.155", "1.8788", "1.971", "1.982")], 0
    for gi in (1, 2, 3, 4):
        for op2, mask, pr in rows[gi]:
            hold("group %d, %s: c^2 op^2 / (width^2 - 6.25) against %s" % (gi, mask, pr), op2 / (ws[mask] ** 2 - mp.mpf("6.25")), mp.mpf(pr))
        s0 = 1 / mp.sqrt(sig[gi] ** -2 + sum(mp.mpf(pr) for _, _, pr in rows[gi]))
        sf = mp.sqrt(s0**2 - mp.mpf("3.2") ** 2)
        sx = mp.mpf("3.2") * sf / s0
        hold("group %d, sigma_0" % gi, s0, s0w[gi - 1], less=False)
        hold("group %d, sigma_x" % gi, sx, sxw[gi - 1], less=False)
        f1 = (1 + sm(mp.mpf("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(sx)))
        lnf += nrows[gi] * mp.log(1 + sm(mp.mpf("2.5"))) + size[gi] * mp.log(f1)
    hold("log2 rows of all hints", L2(sum(nrows.values())), 21.7)
    hold("log2 iota_H", L2(lnf), -83.5)
    hold("log2 iota_S + iota_H", L2(mp.mpf(2) ** -75.791 + mp.mpf(2) ** -83.5), -75.78)
    hold("factor at 2^64 runs", mp.e ** (mp.mpf(2) ** 64 * mp.mpf(2) ** -75.78), mp.mpf("1.0003"))
    # Lemma 10: finite draws. Integers: three for each value of a group and one for each row of a hint; normals: one for
    # each value and hint and one for each row; trapdoors: 32 rows of 6 pairs over degree 1,024 for each of 128 parties.
    values = sum(size.values())
    draws = 3 * values + sum(nrows.values()) + sum(size[gi] * len(rows[gi]) for gi in size) + sum(nrows.values())
    out.append(("finite draws of a target run", draws, 0, "counted"))
    hold("log2 widest mask (rows of centres)", L2(max(ws["pm"], ws["ym1"], ws["lg"])), 143)
    hold("log2 finite draws of a target run", L2(draws), 25)
    trap = 128 * 384 * 1024
    hold("log2 finite draws of one write of trapdoors", L2(trap), 25.9)
    hold("log2 (17 2^25 + 4 (2^22 + 2) 2^25.9) 2^-400, per run", L2((17 * mp.mpf(2) ** 25 + 4 * (2**22 + 2) * mp.mpf(2) ** mp.mpf(25.9)) * mp.mpf(2) ** -400), -350)
    # Lemma 3: the sum over the 2^16 ideals that contain Q_3, by the largest ratio t^2 nn / Q_3.
    for (m, r, h, bound) in ((1024, 6, bker, -21.41), (n, 1, 128 * bker, -6.165)):
        wv = (2 * h + 1) * mp.sqrt(m)
        ratios = [(2 * h + 1) ** 2 * mp.mpf(p[1]) ** (mp.mpf(1) / 8) / Q3]
        for k in range(2, 17):
            lo, hi = mp.mpf(p[2]) ** (mp.mpf(k) / 8), min(mp.mpf(p[1]) ** (mp.mpf(k) / 8), mp.sqrt(m) * h)
            if lo <= hi:
                ratios += [min((2 * h + 1) ** 2 * e, (e + wv) ** 2 / e) / Q3 for e in (lo, hi)]
        hold("Lemma 3, degree %d: log2 of the largest ratio" % m, L2(max(ratios)), bound)
        hold("Lemma 3, degree %d: log2 of 2^16 ratio^(rank degree)" % m, 16 + r * m * L2(max(ratios)), -93000)
    return out


def report(out, show=True):
    bad = [x for x in out if x[3] is False]
    if show:
        for name, v, b, ok in out:
            if isinstance(ok, bool):
                print(("pass " if ok else "FAIL ") + name, mp.nstr(v, 10), "against", mp.nstr(b, 10) if not isinstance(b, (int,)) or b < 10**12 else b)
            else:
                print("note", name, v, b, ok)
    return bad


if __name__ == "__main__":
    if "--plant" in sys.argv:
        if report(figures(constants()), show=False): sys.exit("a check fails with no plant")
        plants = dict(bz=4700, bL=20 * 2**151, pb=[18 * 2**127, 5 * 2**39, 3 * 2**42], mL=2**137, mK=2**15, radix=44,
                      bkey=28 * 2**38, Theta=2**33, cap=6000, pairs=200, p=[2**50 - 591, 2**34 - 143, 2**30 - 35, 2**46 - 1103])
        missed = 0
        for k, v in plants.items():
            bad = report(figures(constants(**{k: v})), show=False)
            print("plant", k, "->", "fails " + bad[0][0] if bad else "MISSED")
            missed += not bad
        sys.exit(1 if missed else 0)
    bad = report(figures(constants()))
    print("all conditions hold" if not bad else "%d conditions fail" % len(bad))
    sys.exit(1 if bad else 0)
