#!/usr/bin/env python3
"""Figures of the engine of unaided Moulin over modules of degree 256 (proofs/moulin-engine-modules.md).

Run: python3 engine_modules.py           prints each figure and whether its condition holds, then identities and bytes
     python3 engine_modules.py --plant   changes one constant or formula at a time; each change must fail a condition
It needs mpmath. Logarithms are base 2. Constants that the module form does not change come from engine_figures.py.
"""
import random
import sys
from math import comb

import mpmath as mp

import costs
from engine_figures import L2, constants, sm, weights, width

F = mp.mpf
D, RANK, ESCROW, COLS = 256, 64, 24, 2           # degree, rank, rank of the first escrow, columns of wk
TRI = RANK * (RANK + 1) // 2                     # entries i <= j
PACKED = RANK * (RANK + 1) + RANK * RANK         # entries of X and uk
ROWS_UC = PACKED // 3                            # elements of Uc
LISTS, PARTS = 21, 2 * 21 + 36                   # projected lists; entries of Cm


def module_constants(**over):
    c = dict(Ups=23 * 2**56, Theta2=3 * 2**33, base=7 * 2**25, bc=17 * 2**15, cut_uc=(14, 19), cut_ko=(43, 48),
             bms=27 * 2**33, bmr=11 * 2**39, blk=25 * 2**44, bfk=17 * 2**47, hlk=3 * 2**47, hfk=7 * 2**48,
             m_square=5 * 2**15, m_cross=5 * 2**14, m_noise=9 * 2**15, mL=2**132,
             pb=dict(sk=13 * 2**36, wk=5 * 2**38, block=3 * 2**42, e6=7 * 2**49),
             ym=dict(sk=(5, F(3) / 2), wk=(5, 2), block=(6, 0), e6=(6, F(3) / 2)),
             kd=(12, 1), kd2=(13, 1), drl=(14, 0), drf=(15, 0),
             prec=dict(key="0.0006", sk="0.0020", block="0.0022", wk="0.0026", e6="0.0026", answer="0.0035"))
    c.update(over)
    return c


def chain(law):
    ws = weights(law[0])
    return ws + ([int(mp.floor(law[1] * ws[-1]))] if law[1] else [])


def figures(c):
    out, e, two = [], constants(), F(2)
    def hold(name, value, bound, less=True):
        out.append((name, value, bound, value < bound if less else value > bound))
    P, p, n, bz = e["P"], e["p"], e["n"], e["bz"]
    Q1, Q2, Q3 = p[0] * p[1] * p[2] * p[3], p[0] * p[1] * p[2], p[1] * p[2]
    s, w = F("4.2"), lambda law: width(chain(law))
    hold("entries of X and uk that packing leaves over (none)", PACKED % (3 * COLS), 1)
    rt = pow(7, (P - 1) // (2 * D), P)
    hold("rt^d + 1 mod P (zero)", (pow(rt, D, P) + 1) % P, 1)
    bdi, bker = 22 * 182, 256 * bz
    hold("22 d / sqrt 2 against beta_di", 22 * D / mp.sqrt(2), bdi)
    size = dict(sk=RANK * D, wk=RANK * COLS * D, col=8 * 2 * RANK * D, row=8 * (2 * RANK + 1) * D, e6=ROWS_UC * D)
    ln = {k: 128 * mp.sqrt(v) / 5 for k, v in c["pb"].items()}
    ln1, ln3 = (128 * mp.sqrt(e["pb"][i]) / 5 for i in (0, 2))
    for k, b in (("sk", 24.53), ("wk", 24.85), ("block", 26.48), ("e6", 30.59)):
        hold("log2 len of " + k, L2(ln[k]), b)
    hold("4 len against Q_2", 4 * max(ln.values()), Q2)
    # Lemma 3M.
    for rank, h, bound in ((ESCROW, bker, -21.4), (RANK, 128 * bker, -7.4)):
        wv = (2 * h + 1) * mp.sqrt(D)
        ratios = [(2 * h + 1) ** 2 * F(p[1]) ** (F(1) / 8) / Q3]
        for k in range(2, 17):
            lo, hi = F(p[2]) ** (F(k) / 8), min(F(p[1]) ** (F(k) / 8), mp.sqrt(D) * h)
            if lo <= hi:
                ratios += [min((2 * h + 1) ** 2 * x, (x + wv) ** 2 / x) / Q3 for x in (lo, hi)]
        hold("Lemma 3M, rank %d: log2 of the largest ratio" % rank, L2(max(ratios)), bound)
        hold("Lemma 3M, rank %d: log2 of the sum" % rank, 16 + rank * D * L2(max(ratios)), -93000)
    # Lemma 4M and honest reading of Uc and Ko.
    B, T2, bc = c["base"], c["Theta2"], c["bc"]
    pack = 1 + B + B * B
    hold("128 beta_ker against the base", 128 * bker, B)
    hold("2^15 b_c against Theta_2", 2**15 * bc, T2)
    hold("log2 of the packed difference, against Q_2", L2(T2 * pack * 128 * bker + 2**15 * bc), min(117.4, L2(Q2)))
    hold("honest error of Uc against b_c", bz + 32 * 2 ** (c["cut_uc"][0] - 1) + 2 ** (c["cut_uc"][1] - 1), bc + 1)
    hold("honest Uc is read: error, digit, value", max(F(256 * bc) / T2, F(256 * bz) / B, F(2 * (T2 * pack * 128 * bz + 128 * bc)) / Q2), 1)
    hold("honest Ko is read: error, value", max(F(256 * c["bfk"]) / c["Ups"], F(256 * (c["Ups"] * c["blk"] + c["bfk"])) / Q2), 1)
    k0, k1 = c["cut_ko"]
    hold("nine widths of kd against b_ms", 9 * w(c["kd"]) + 2**20, c["bms"])
    hold("nine widths of kd' and the cut against b_mr", 9 * w(c["kd2"]) + 2 ** (k0 - 1) + 2**22, c["bmr"])
    hold("response of lk against b_lk", c["hlk"] + 9 * mp.sqrt(w(c["drl"]) ** 2 + 32 * w(c["kd"]) ** 2), c["blk"])
    hold("error of Ko against b_fk", c["hfk"] + 9 * mp.sqrt(w(c["drf"]) ** 2 + 32 * w(c["kd2"]) ** 2) + 2 ** (k1 - 1) + 32 * 2 ** (k0 - 1), c["bfk"])
    hold("honest sums miss these four bounds", 8 * TRI * D * mp.e ** F("-40.5"), F("2e-11"))
    # Lemma 6M.
    bph = mp.sqrt(F("1.01596") * 176 * n * ((F("7.66111") * P) ** 2 + F(p[0]) ** 2 / 12))
    beta = lambda k: mp.sqrt(F("1.3") * size[k] * s**2)
    tail = lambda k, d: mp.e ** (-k * (d - mp.log(1 + d)) / 2)
    long_lists = tail(176 * n, F("0.01596")) + 8 * F("0.096") ** 2048 + 17 * tail(size["sk"], F("0.3"))
    hold("log2 chance of Tail", L2(long_lists), -261)
    od = F(5) / 2 * bdi * bph**2
    hold("log2 bound on od", L2(od), 131.4)
    hold("od against m_L", od, c["mL"])
    def moment(count, power, unit, margin, u):
        return 2 * count * (1 - u**2) ** -power * mp.e ** (-u * margin / unit)
    slack = (1 + two ** F("-100.48")) ** D * (1 + sm(s / mp.sqrt(2))) ** D
    tails = (slack * moment(RANK * D, D // 128, 64 * s**2, c["m_square"], F("0.986")),
             moment((TRI - RANK) * D, D // 64, 32 * s**2, c["m_cross"], F("0.973")),
             moment(TRI * D, (2 * RANK + 1) * D // 64, 32 * s**2, c["m_noise"], F("0.418")))
    for name, t, b in zip(("squares", "other products", "noise"), tails, (-181, -166, -152)):
        hold("log2 tail of " + name, L2(t), b)
    hold("log2 sum of Lemma 6M", L2(long_lists + sum(tails)), -151.9)
    # Lemma 12M.
    hold("64 len + 256 b_z against Q_2 / 2", 64 * max(ln["sk"], ln["wk"], ln["block"]) + 256 * bz, F(Q2) / 2)
    hold("log2 noise of the first level", L2((e["cap"] + 1) * ln3 + 128 * 48), min(38.46, L2(e["Theta"] / 2)))
    hold("log2 value of the first level", L2(e["Theta"] * (ln["wk"] + 128 * 48 + F(1) / 2)), min(64.9, L2(Q3 / 2)))
    entry = max(ln["sk"], ln["block"]) + 128 * 48
    hold("log2 noise of the second level", L2(ln["e6"] + 128 * (48 + 2 ** (c["cut_uc"][0] - 1))), min(30.6, L2(F(T2) / 2)))
    hold("log2 entry of the second level", L2(entry), min(26.48, L2(F(B) / 2)))
    hold("log2 value of the second level", L2(T2 * (pack * entry + F(1) / 2)), min(116.68, L2(F(Q2) / 2)))
    x = 64 * (128 * c["bms"] + ln["sk"] ** 2) + 256 * c["blk"]
    y = 64 * (128 * c["bmr"] + ln["block"] * mp.sqrt(ln["sk"] ** 2 + ln["block"] ** 2)) + 256 * c["bfk"]
    hold("log2 x", L2(x), 57.08)
    hold("log2 y", L2(y), min(60.10, L2(c["Ups"])))
    hold("log2 Upsilon x + y", L2(c["Ups"] * x + y), min(117.61, L2(Q2)))
    tt = F(5) / 2 * bdi * ln1**2 + mp.sqrt(176 * n) * P / 2 * ln1
    hold("log2 bound on tt", L2(tt), 153.8)
    hold("log2 tt + 128 b_L", L2(tt + 128 * e["bL"]), min(162.26, L2(F(Q1) / 2)))
    eps = F(1) / (comb(128, 32) * 2**32) + LISTS * two ** F("-136.66") + 3 * F(p[2]) ** -4 + F(P) ** -3
    hold("log2 epsilon_snd", L2(eps), -130.37)
    first = eps + two ** F("-151.9") + two ** (64 - 511) + 2 * two ** (180 - 512) + two**-329
    hold("log2 first term of Theorem M, a run", L2(first), -130.36)
    # Lemma 8M.
    laws = list(c["ym"].values()) + [c["kd"], c["kd2"], c["drl"], c["drf"]]
    grow = max(mp.sqrt(F(sum(a * a for a in ws[:i + 1])) / sum(a * a for a in ws[:i])) for ws in map(chain, laws) for i in range(1, len(ws)))
    hold("largest growth of a chain's norm in one step", grow, (7 + mp.sqrt(45)) / 2)
    rest = 8 * (size["col"] + size["row"])
    g = {1: 176 * n, 2: size["sk"] + rest, 3: 45056, 4: 2 * (n + 128 * PARTS), 5: size["wk"] + size["e6"]}
    small, masks = g[2] + g[3] + g[4] + g[5], PACKED * D + g[3] + g[4] + g[5]
    count = lambda law: len(chain(law))
    chains = [(176 * n, 17), (192 * n, 45), (256, 22), (256, 6), (24, 51), (masks, 3), (16 * 256, count(c["ym"]["block"]))]
    chains += [(256, count(c["ym"][k])) for k in ("sk", "wk", "e6")] + [(TRI * D, count(c[k])) for k in ("kd", "kd2", "drl", "drf")]
    draws, adds = sum(a * b for a, b in chains), sum(a * (b - 1) for a, b in chains)
    out.append(("small values; draws in chains; additions", small, draws, adds))
    iS = small * two ** F("-100.48") + draws * two ** F("-104.04") + adds * two ** F("-104.62")
    hold("log2 iota_S", L2(iS), -75.34)
    # Lemma 14M.
    pr = {k: F(v) for k, v in c["prec"].items()}
    lr1, lrs = ln1 + bph, ln["sk"] + beta("sk")
    lrc, lrr = ln["block"] + beta("col"), ln["block"] + beta("row")
    oplk, opfk = 2 * D * lrs**2, F(D) / 2 * (lrs**2 + 8 * (lrc**2 + lrr**2))
    fits = lambda name, op2, law, prec: hold(name + ": op^2 / (width^2 - 6.25)", op2 / (w(law) ** 2 - F("6.25")), prec)
    fits("cr_lk", oplk, c["kd"], pr["key"]); fits("cr_fk", opfk, c["kd2"], pr["key"])
    fits("ch cr_lk", 1024 * oplk, c["drl"], pr["key"]); fits("ch cr_fk", 1024 * opfk, c["drf"], pr["key"])
    fits("projection of sk", 256 * size["sk"], c["ym"]["sk"], pr["sk"])
    fits("projection of a block", 256 * size["row"], c["ym"]["block"], pr["block"])
    fits("projection of wk", 256 * size["wk"], c["ym"]["wk"], pr["wk"])
    fits("projection of e6", 256 * size["e6"], c["ym"]["e6"], pr["e6"])
    fits("responses", 1024, (3, 0), pr["answer"])
    fits("cr_pi", 2 * D * lr1**2 * P**2, (45, 0), F("0.0035"))
    ratio = mp.sqrt(176 * n) * P / 2 / (5 * bdi * lr1)
    hold("log2 part of a digit at k = 0", L2(ratio), -30.8)
    hold("the 24 squares", 21 + 3 * (1 + ratio) ** 2, F("24.03"))
    fits("digits", F("24.03") * (5 * bdi * lr1) ** 2 * P**2, (51, 0), F("0.0004"))
    def factor(name, count, sigma, spent, bound):
        s0 = 1 / mp.sqrt(sigma**-2 + spent)
        sf = mp.sqrt(s0**2 - F("3.2") ** 2)
        sx = F("3.2") * sf / s0
        hold("sigma_x of " + name, sx, F(bound), less=False)
        return count * mp.log((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(sx))))
    rows = 256 * LISTS + 192 * n + 24 + 4 * TRI * D + masks
    iH = (factor("the noise", g[1], width(chain((16, 3))) / P, F("0.0363"), "2.155")
          + factor("sk", size["sk"], s, 4 * pr["key"] + pr["sk"] + pr["answer"], "1.862")
          + factor("the rest of group 2", rest, s, 2 * pr["key"] + pr["block"] + pr["answer"], "1.890")
          + factor("group 3", g[3], s, F("0.0039"), "1.971") + factor("group 4", g[4], s, pr["answer"], "1.982")
          + factor("group 5", g[5], s, max(pr["wk"], pr["e6"]) + pr["answer"], "1.912") + rows * mp.log(1 + sm(F("2.5"))))
    hold("log2 iota_H", L2(iH), -78.6)
    hold("log2 iota_S + iota_H", L2(two ** F("-75.34") + two ** F("-78.6")), -75.19)
    hold("factor at 2^64 runs", mp.e ** (two ** (64 - F("75.19"))), F("1.0005"))
    # Lemma 10M.
    finite = 3 * sum(g.values()) + 2 * rows + 3 * g[1] + 6 * size["sk"] + 4 * rest + 2 * g[3] + g[4] + 2 * g[5]
    hold("log2 finite draws of a target run", L2(finite), 26.1)
    hold("normals under one centre", max(368 * n, g[2] + TRI * D), 2**24)
    trap = 128 * RANK * COLS * 2 * ESCROW * D
    hold("log2 finite draws of one write of trapdoors", L2(trap), 27.7)
    hold("log2 sum of Lemma 10, a run", L2((17 * two ** F("26.1") + 4 * (2**22 + 2) * two ** F("27.7")) * two**-400), -348)
    hold("log2 term of Lemma 18, a run", L2(2 * two ** F("27.7") * two**-400), -371)
    hold("uses of MLWE_64", 1 + 2 * (COLS + RANK + RANK + 1), 264)
    hold("largest stream number", max(176 * n // D, 128 * RANK * COLS, ROWS_UC // COLS, 4 * 192 + 3), 2**16)
    # The main theorem and honest aborts.
    hold("log2 term of the cap on trapdoors", L2((2**22 + 1) * two ** (180 - 512) + (2**22 + 2) * 4 * two**-294), -269)
    floor = two**64 * two ** F("-130.3") + F("1.0005") * ((2**60 + 2**65 + 2 + 3 * 2**22) * F(P) ** -3 + two ** F("-138.9"))
    hold("log2 term of one key at the caps", L2(floor), -65.4)
    own = 24 * F(c["mL"]) / e["hL"] + (RANK * D * c["m_square"] + (TRI - RANK) * D * c["m_cross"]) / F(c["hlk"]) + TRI * D * c["m_noise"] / F(c["hfk"])
    hold("E3 and E4 fail at one honest party", own, F("1.9e-4"))
    var = dict(sk=s**2, wk=s**2, block=s**2, e6=s**2 + F(4) ** c["cut_uc"][0] / 12)
    miss = lambda k, m: mp.gammainc(128, c["pb"][k] / (w(c["ym"][k]) ** 2 + m * var[k] / 2) / 2, mp.inf, regularized=True)
    hold("own E2 fails on the new lists, for normal values", miss("sk", size["sk"]) + miss("wk", size["wk"]) + miss("e6", size["e6"]) + 16 * miss("block", size["row"]), F("3e-9"))
    draws_from = [P] + p + [2 * e["hL"], 2 * c["hlk"], 2 * c["hfk"]]
    hold("largest chance that a word of a uniform draw is refused", max(1 - F(m) / 2 ** (m - 1).bit_length() for m in draws_from), F("0.4375") + F("1e-9"))
    hold("the same for the new half-width of fk", 1 - F(2 * c["hfk"]) / 2 ** (2 * c["hfk"] - 1).bit_length(), F("0.125") + F("1e-9"))
    for k, bits in (("sk", 21), ("wk", 22), ("block", 23), ("e6", 27)):
        hold("a projection of %s fits %d bits" % (k, bits), mp.sqrt(c["pb"][k]), 2 ** (bits - 1))
    return out


def identities(plant=None):
    """The identities of section 2 and Lemma 15M on small exact instances (degree 8, rank 3)."""
    d, k, r = 8, 3, random.Random(5)
    e, c = constants(), module_constants()
    Q2 = e["p"][0] * e["p"][1] * e["p"][2]
    Q1 = Q2 * e["p"][3]
    def mul(x, y):
        o = [0] * d
        for i, a in enumerate(x):
            for j, b in enumerate(y):
                o[(i + j) % d] += a * b if i + j < d else -a * b
        return o
    add = lambda *xs: [sum(t) for t in zip(*xs)]
    mat = lambda a, b, f: [[[f() for _ in range(d)] for _ in range(b)] for _ in range(a)]
    mm = lambda X, Y: [[add(*[mul(X[i][l], Y[l][j]) for l in range(len(Y))]) for j in range(len(Y[0]))] for i in range(len(X))]
    lin = lambda *ts: [[add(*[[a * v for v in X[i][j]] for a, X in ts]) for j in range(len(ts[0][1][0]))] for i in range(len(ts[0][1]))]
    tr = lambda X: [list(x) for x in zip(*X)]
    zero = lambda X, Q, upper=False: all(v % Q == 0 for i, row in enumerate(X) for j, el in enumerate(row) if j >= i or not upper for v in el)
    small, one = lambda: r.randint(-9, 9), [1] + [0] * (d - 1)
    ka, u = mat(k, k + 1, lambda: r.randrange(Q2)), [[one] + [[0] * d] * k]
    own, rest = ({n: mat(a, b, small) for n, a, b in (("X", k + 1, k), ("uk", k, k), ("e0", k, k), ("e1", k, k + 1))} for _ in range(2))
    tot = {n: lin((1, own[n]), (1, rest[n])) for n in own}
    sk = lambda z: tr(z["X"][:1])
    Ups = c["Ups"]
    Ka = lin((1, mm(ka, tot["X"])), (1, tot["e0"]))
    Kb = lin((Ups, mm(sk(tot), u)), (1 if plant == "sign" else -1, mm(tot["uk"], ka)), (1, tot["e1"]))
    noise = lambda a, b: lin((1, mm(a["e1"], b["X"])), (1, mm(a["uk"], b["e0"])))
    square = lambda a, b: mm(sk(a), tr(sk(b)))
    ok = zero(lin((1, mm(Kb, tot["X"])), (1, mm(tot["uk"], Ka)), (-Ups, square(tot, tot)), (-1, noise(tot, tot))), Q2)
    kd, kd2 = mat(k, k, small), mat(k, k, small)
    lk, fk = lin((1, kd), (-1, square(own, own))), lin((1, kd2), (-1, noise(own, own)))
    Ko = lin((1, mm(Kb, own["X"])), (1, mm(own["uk"], Ka)), (Ups, lk), (1, fk))
    yk = lin((1, kd), (1, square(own, rest)), (0 if plant == "cross" else 1, square(rest, own)), (1, square(rest, rest)))
    fk2 = lin((1, kd2), (1, noise(own, rest)), (1, noise(rest, own)))
    ok &= zero(lin((1, Ko), (-Ups, yk), (-1, fk2), (-1, noise(rest, rest)), (1, mm(Kb, rest["X"])), (1, mm(rest["uk"], Ka))), Q2, True)
    a, b = mat(k, 1, lambda: r.randrange(Q1)), mat(k, 1, lambda: r.randrange(Q1))
    ct, ct2, x = mat(1, 1, lambda: r.randrange(Q1)), mat(1, 1, lambda: r.randrange(Q1)), sk(tot)
    ms = mat(k, k, small)
    ms = [[ms[min(i, j)][max(i, j)] for j in range(k)] for i in range(k)] if plant != "symmetry" else ms
    form = lambda y: mm(mm(tr(a), y), b)
    hat = lambda y: [[y[min(i, j)][max(i, j)] for j in range(k)] for i in range(k)]
    dp = lin((1, mm(ct, ct2)), (1, form(ms)))
    ds = lin((-1, mm(ct, mm(tr(b), x))), (-1, mm(ct2, mm(tr(a), x))), (-1, form(hat(lin((1, ms), (-1, mm(x, tr(x))))))))
    ok &= zero(lin((1, dp), (1, ds), (-1, mm(lin((1, ct), (-1, mm(tr(a), x))), lin((1, ct2), (-1, mm(tr(b), x)))))), Q1)
    B, T2 = c["base"], c["Theta2"]
    for _ in range(200):
        v, err = [r.randint(-B // 2 + 1, B // 2 - 1) >> 1 for _ in range(3)], r.randint(-T2 // 2 + 1, T2 // 2 - 1)
        y = (T2 * (v[0] + B * v[1] + B * B * v[2]) + err) % Q2
        y = (2 * ((y + Q2 // 2) % Q2 - Q2 // 2) + T2) // (2 * T2)
        x0 = (y + B // 2) % B - B // 2
        x1 = ((y - x0) // B + B // 2) % B - B // 2
        ok &= [x0, x1, (y - x0 - B * x1) // (B * B)] == v
    return ok


def engine(t, layout, opened, cell=114, cut=None):
    """The five messages of costs.engine, with the fields of the module form."""
    size, add, listed = costs.size, costs.add, costs.listed
    ciphertexts, pairs = costs.EXPECTED[layout][:2]
    extra, bits, mu = (t - 1).bit_length(), 40 + (15 * t).bit_length(), 128 * PARTS
    ua, ub, ca, uc, ko = ESCROW * D, RANK * COLS * D, RANK * D, ROWS_UC * D, TRI * D
    cut_field = lambda count, b: (size(count, b), size(count, b + extra))
    sums = ciphertexts * size(costs.N, cell) + size(PACKED * D, 118) + size(ub + ca + mu, 68) + size(mu, 164)
    pr = 32 * (67 + 21 + 22 + 16 * 23 + 27 + 23)
    rest = 170752 + size(ub + ca + mu, 68)
    return (add(listed(t, size(ua, 68)), (sums, sums), cut_field(uc, 104)), cut_field(ko, 75),
            (size(pairs * costs.N, bits) + pr, size(opened, 44) + (pairs * costs.N - opened) * 5.5 / t + pr + 32 * LISTS * extra),
            add(listed(t, size(ua, 68)), (rest, rest), cut_field(uc, 99), cut_field(ko, 70)),
            add(listed(t, size(ua, 14)), cut_field(ca, 14)))


def prices():
    ring, fixed = costs.engine, lambda f: costs.add(*f(17, 32, 0))[0] - 167 * costs.size(costs.N, 114) - costs.size(176 * costs.N, 48)
    print(f"fixed fields of the engine: ring {fixed(ring)} bytes, modules {fixed(engine)} bytes")
    costs.engine = engine
    wide = costs.cell(17, 25, "wide 32", costs.HASHED)
    print(f"the lopsided key at 17 of 25: batch of 32 {wide['runs'][32][0] / 1e6:.2f} MB, later {wide['one'][0] / 1e6:.2f}, first {wide['first'][0] / 1e6:.1f}")
    for t, n in ((3, 5), (17, 25), (67, 100), (128, 128)):
        r = costs.cell(t, n, "small" if t <= 40 else "large", costs.HASHED)
        print(f"{t} of {n}: batch of 32 {costs.mb(r['runs'][32])}, later {costs.mb(r['one'])}, first {costs.mb(r['first'])}, "
              f"key generation {costs.mb(r['key'])}, resharing {costs.mb(r['old'])} MB")
    costs.engine = ring
    print(f"reference string at a batch of 32: samples {167 * 64 * RANK * D * 20.5 / 1e9:.2f} GB, "
          f"ka and V' {(RANK * (RANK + 1) + ROWS_UC // COLS * RANK) * D * 14.75 / 1e6:.0f} MB")


if __name__ == "__main__":
    base = module_constants()
    if "--plant" in sys.argv:
        if any(x[3] is False for x in figures(base)) or not identities(): sys.exit("a check fails with no plant")
        plants = dict(Ups=23 * 2**55, Theta2=2**34, base=2**27, bc=2**19, bms=27 * 2**35, bfk=17 * 2**48, m_noise=2**18, mL=2**131,
                      kd=(12, 0), drf=(14, 4), cut_ko=(44, 48), pb=dict(base["pb"], block=2**45), ym=dict(base["ym"], sk=(5, 1)),
                      prec=dict(base["prec"], sk="0.0026"))
        missed = 0
        for k, v in plants.items():
            bad = [x for x in figures(module_constants(**{k: v})) if x[3] is False]
            print("plant", k, "->", "fails " + bad[0][0] if bad else "MISSED")
            missed += not bad
        for k in ("sign", "cross", "symmetry"):
            print("plant", k, "->", "MISSED" if identities(k) else "fails an identity")
            missed += identities(k)
        sys.exit(1 if missed else 0)
    rows = figures(base)
    for name, v, b, ok in rows:
        print(("pass " if ok else "FAIL ") + name, mp.nstr(F(v), 8), "against", mp.nstr(F(b), 8)) if isinstance(ok, bool) else print("note", name, v, b, ok)
    good = all(x[3] is not False for x in rows) and identities()
    print("identities hold" if identities() else "an identity fails")
    prices()
    print("all conditions hold" if good else "a condition fails")
    sys.exit(0 if good else 1)
