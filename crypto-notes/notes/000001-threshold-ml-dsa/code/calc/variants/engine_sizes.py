#!/usr/bin/env python3
"""Conditions, identities, streams and bytes of the engine over modules in rows 2 and 4 (proofs/moulin-engine-sizes.md).

Run: python3 engine_sizes.py   (about a minute, 2 GB)
Part 1 tests each condition that the proof reads, at the caps of a block and within L1. Part 2 tests the identities at unequal ranks, on small exact instances.
Part 3 lists each stream that a value reads, tests that no two values meet, and tests the orders of bytes. Part 4 counts bytes, at the attempts of block_attempts.out. Controls return the printed figures of rank 64.
Planted changes must each fail. Logarithms are base 2, and MB is 10^6 bytes sent by one party.
"""
import random
import sys
from math import comb

import mpmath as mp
import numpy as np

import _carries_count as carries
from block_layout_rows import B as block, EF, EM, Reads

costs, L2, sm, width = block.costs, EF.L2, EF.sm, EF.width
F, N, two, E, chain, VOID = mp.mpf, 16384, mp.mpf(2), EF.constants(), EM.chain, block.VOID
P, p, bz = E["P"], E["p"], E["bz"]
Q1, Q2, Q3 = p[0] * p[1] * p[2] * p[3], p[0] * p[1] * p[2], p[1] * p[2]
QC, RUN, QS, QH = 2**22 + 1, two**64, two**60, two**180
good = True


def check(name, ok):
    global good
    good &= bool(ok)
    print("ok  " if ok else "FAIL", name)


def shape(d, k1, k2, k3, g):
    """Degree, ranks at Q_1, Q_2 and Q_3, and the width of a block."""
    packed = k1 * (2 * k2 + 1)
    uc, widths = 2 * -(-packed // 6), [min(g, k1 - a) for a in range(0, k1, g)]
    lists = 5 + 2 * len(widths)
    return dict(d=d, k1=k1, k2=k2, k3=k3, tri=k1 * (k1 + 1) // 2, packed=packed, uc=uc, unused=3 * uc - packed, widths=widths, lists=lists,
                parts=2 * lists + 36, rows=-(-128 * (2 * lists + 36) // d), pieces=N // d)


THREE = EM.module_constants(u=("0.986", "0.973", "0.418"))
TWO = dict(THREE, cut_ko=(44, 50), bms=13 * 2**35, bmr=21 * 2**39, blk=9 * 2**44, bfk=11 * 2**47, hlk=2**47, hfk=2**49, m_square=11 * 2**14, m_cross=3 * 2**15,
           pb=dict(THREE["pb"], e6=7 * 2**47), ym=dict(THREE["ym"], e6=(6, 0)), kd=(12, F(5) / 2), kd2=(13, 2), drl=(14, F(3) / 2), drf=(15, 1), u=("0.951", "0.912", "0.411"))
BATCH = dict(cts=176, pairs=192, norm=F(5), ym1=block.chain(21, 4), pb1=17 * 2**127, bits1=67, normals=24)
BLOCK = dict(cts=648, pairs=728, norm=F("5.6"), ym1=block.chain(22, "3/5"), pb1=2**133, bits1=68, normals=26)
ROWS = {2: (shape(1024, 16, 16, 6, 4), dict(TWO, mL=2**136)), 3: (shape(256, 64, 64, 24, 8), dict(THREE, mL=2**134)), 4: (shape(256, 52, 38, 24, 8), dict(THREE, mL=2**134))}


def figures(s, c, L, big=48):
    """The figures of one row at the caps L, and the conditions that fail. big bounds a small value of an honest party."""
    bad, out, sg, w = [], {}, F("4.2"), lambda law: width(chain(law))
    hold = lambda name, ok: ok or bad.append(name)
    d, k1, k2, k3, tri, cts, pairs = s["d"], s["k1"], s["k2"], s["k3"], s["tri"] * s["d"], L["cts"] * N, L["pairs"] * N
    col, row = [2 * k2 * d * g for g in s["widths"]], [(2 * k2 + 1) * d * g for g in s["widths"]]
    size = dict(sk=k1 * d, wk=2 * k2 * d, block=max(row), e6=s["uc"] * d)
    ln = {k: 128 * mp.sqrt(v) / 5 for k, v in c["pb"].items()}
    ln1, ln3, bker = 128 * mp.sqrt(L["pb1"]) / 5, 128 * mp.sqrt(E["pb"][2]) / 5, 256 * bz
    # Lemmas 2M to 5.
    bdi = 22 * int(mp.ceil(d / mp.sqrt(2)))
    hold("slots", d % 128 == 0 and N % d == 0 and (pow(pow(7, (P - 1) // (2 * d), P), d, P) + 1) % P == 0)
    hold("eight fields", all(pow(x, d // 8, 2 * d) == 1 != pow(x, d // 16, 2 * d) for x in p))
    hold("blocks hold each column and row", sum(s["widths"]) == k1)
    out["kernel"] = []
    for rank, h in ((k3, bker), (k1, 128 * bker)):
        ratios = [(2 * h + 1) ** 2 * F(p[1]) ** (F(1) / 8) / Q3]
        for k in range(2, 17):
            lo, hi = F(p[2]) ** (F(k) / 8), min(F(p[1]) ** (F(k) / 8), mp.sqrt(d) * h)
            if lo <= hi:
                ratios += [min((2 * h + 1) ** 2 * x, (x + (2 * h + 1) * mp.sqrt(d)) ** 2 / x) / Q3 for x in (lo, hi)]
        out["kernel"] += [L2(max(ratios)), 16 + rank * d * L2(max(ratios))]
        hold("Lemma 3M", out["kernel"][-1] < -93000)
    B, T2, bc, Ups = c["base"], c["Theta2"], c["bc"], c["Ups"]
    pack = 1 + B + B * B
    hold("Lemma 4M", 128 * bker < B and 2**15 * bc < T2 and T2 * pack * 128 * bker + 2**15 * bc < Q2)
    hold("Lemma 5", 4 * ln1 <= Q1 and 4 * max(ln.values()) <= Q2 and 4 * ln3 <= Q3)
    # Lemma 6M.
    s2, t = (F("7.66111") * P) ** 2 + F(p[0]) ** 2 / 12, F("0.01596")
    tail = lambda k, x: mp.e ** (-k * (x - mp.log(1 + x)) / 2)
    bph, beta = mp.sqrt((1 + t) * cts * s2), lambda k: mp.sqrt(F("1.3") * k) * sg
    out["field"], out["short"] = L2(8 * F("0.096") ** (k1 * d // 8)), L2(max(tail(k, F("0.3")) for k in [size["sk"]] + col + row))
    Tail = tail(176 * N, t) + tail(648 * N, t) + two ** out["field"] + sum(tail(k, F("0.3")) for k in [size["sk"]] + col + row)
    hold("Tail", Tail < two**-261)
    od, lin = L["norm"] / 2 * bdi * bph**2, mp.sqrt(cts) * P / 2
    hold("od", od < c["mL"])
    u = [F(x) for x in c["u"]]
    moment = lambda count, power, unit, margin, u: 2 * count * (1 - u**2) ** -power * mp.e ** (-u * margin / unit)
    slack = ((1 + two ** F("-100.48")) * (1 + sm(sg / mp.sqrt(2)))) ** d
    margins = (slack * moment(k1 * d, d // 128, 64 * sg**2, c["m_square"], u[0]), moment(tri - k1 * d, d // 64, 32 * sg**2, c["m_cross"], u[1]),
               moment(tri, (2 * k2 + 1) * d // 64, 32 * sg**2, c["m_noise"], u[2]))
    out["slack"], out["margins"], tails = L2(slack - 1), [L2(x) for x in margins], Tail + sum(margins)
    hold("margins of E4", tails < two ** F("-150.7"))
    # Lemma 12M.
    room = lambda x, top: L2(F(top) / x)
    entry = max(ln["sk"], ln["block"]) + 128 * big
    x = 64 * (128 * c["bms"] + ln["sk"] ** 2) + 256 * c["blk"]
    y = 64 * (128 * c["bmr"] + ln["block"] * mp.sqrt(ln["sk"] ** 2 + ln["block"] ** 2)) + 256 * c["bfk"]
    tt = L["norm"] / 2 * bdi * ln1**2 + lin * ln1
    reading = [room((E["cap"] + 1) * ln3 + 128 * big, F(E["Theta"]) / 2), room(E["Theta"] * (ln["wk"] + 128 * big + F(1) / 2), F(Q3) / 2),
               room(ln["e6"] + 128 * (big + 2 ** (c["cut_uc"][0] - 1)), F(T2) / 2), room(entry, F(B) / 2), room(T2 * (pack * entry + F(1) / 2), F(Q2) / 2)]
    hold("step 4", 64 * max(ln["sk"], ln["wk"], ln["block"]) + 256 * bz < F(Q2) / 2)
    hold("step 5", min(reading) > 0 and 2 * k3 * d == 12288)
    hold("step 6", y < Ups and Ups * x + y < Q2)
    hold("step 7", tt + 128 * E["bL"] < F(Q1) / 2 and ln1 + bph < F(Q1) / 2)
    eps = F(1) / (comb(128, 32) * 2**32) + s["lists"] * two ** F("-136.66") + 3 * F(p[2]) ** -4 + F(P) ** -3
    out.update(od=L2(od), x=L2(x), y=L2(y), gap=L2(Ups * x + y), tt=L2(tt), lanes=L2(tt + 128 * E["bL"]), reading=min(reading), eps=L2(eps), tails=L2(tails),
               first=L2(eps + tails + two ** (64 - 511) + 2 * two ** (180 - 512) + two**-329 + two ** (64 - 512)), instance=L2(eps + tails + two**-1017 + 129 * QH * two**-512 + two**-329))
    # Lemmas 8M and 8(c)'.
    g = {2: size["sk"] + sum(col) + sum(row), 3: 2 * k3 * d + size["wk"], 4: 2 * (k1 * d + 128 * s["parts"]), 5: size["wk"] + size["e6"]}
    small, masks, nz = sum(g.values()), s["packed"] * d + g[3] + g[4] + g[5], chain((16, 3))
    chains = [(cts, nz), (pairs, chain((45, 0))), (256, L["ym1"]), (256, chain((6, 0))), (24, chain((51, 0))), (masks, chain((3, 0))), (512 * len(col), chain(c["ym"]["block"]))]
    chains += [(256, chain(c["ym"][k])) for k in ("sk", "wk", "e6")] + [(tri, chain(c[k])) for k in ("kd", "kd2", "drl", "drf")]
    for _, ws in chains:
        sums = [sum(a * a for a in ws[:i]) for i in range(1, len(ws) + 1)]
        hold("growth", all(2 * b <= 47 * a or (2 * b - 47 * a) ** 2 < 2205 * a * a for a, b in zip(sums, sums[1:])))
    draws, adds = sum(a * len(b) for a, b in chains), sum(a * (len(b) - 1) for a, b in chains)
    tables, sums = small * two ** F("-100.48") + draws * two ** F("-104.04"), adds * two ** F("-104.62")
    # Lemma 14M.
    pr = {k: F(v) for k, v in c["prec"].items()}
    lr1, lrs = ln1 + bph, ln["sk"] + beta(size["sk"])
    oplk, opfk = 2 * d * lrs**2, F(d) / 2 * (lrs**2 + sum((ln["block"] + beta(k)) ** 2 for k in col + row))
    r = L["norm"] * bdi * lr1
    hold("digit 0", 21 + 3 * (1 + lin / r) ** 2 < F("24.03"))
    hints = [("cr_lk", oplk, chain(c["kd"]), pr["key"]), ("cr_fk", opfk, chain(c["kd2"]), pr["key"]), ("ch cr_lk", 1024 * oplk, chain(c["drl"]), pr["key"]),
             ("ch cr_fk", 1024 * opfk, chain(c["drf"]), pr["key"])] + [("projection of " + k, 256 * size[k], chain(c["ym"][k]), pr[k]) for k in size]
    hints += [("projection of pl_3", 256 * g[3], chain((6, 0)), F("0.0004")), ("responses", 1024, chain((3, 0)), pr["answer"]), ("projection of noises", 256 * cts * P**2, L["ym1"], F("0.0324")),
              ("cr_pi", 2 * d * lr1**2 * P**2, chain((45, 0)), F("0.0035")), ("digits", F("24.03") * r**2 * P**2, chain((51, 0)), F("0.0004"))]
    out["prec"] = {name: op2 / (width(ws) ** 2 - F("6.25")) for name, op2, ws, _ in hints}
    for name, _, _, top in hints:
        hold("precision of " + name, out["prec"][name] < top)
    groups = [(cts, width(nz) / P, F("0.0363"), 3), (size["sk"], sg, 4 * pr["key"] + pr["sk"] + pr["answer"], 6), (g[2] - size["sk"], sg, 2 * pr["key"] + pr["block"] + pr["answer"], 4),
              (g[3], sg, F("0.0039"), 2), (g[4], sg, pr["answer"], 1), (g[5], sg, max(pr["wk"], pr["e6"]) + pr["answer"], 2)]
    rows = 256 * s["lists"] + pairs + 24 + 4 * tri + masks
    up, down = rows * mp.log(1 + sm(F("2.5"))), rows * mp.log((1 + sm(F("2.5"))) / (1 - sm(F("2.5"))))
    for count, sigma, spent, _ in groups:
        s0 = 1 / mp.sqrt(sigma**-2 + spent)
        sf = mp.sqrt(s0**2 - F("10.24"))
        sx = F("3.2") * sf / s0
        up += count * mp.log((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(sx))))
        down += count * mp.log((1 + sm(sx)) * (1 + sm(s0)) / (1 - sm(sf)))
    out.update(counts=(small, draws, adds), iS=L2(tables + sums), iH=L2(up), iota=L2(tables + sums + up), digit0=L2(lin / r), back=L2(tables + 2 * sums + 2 * max(up, down)))
    # Lemmas 10M, 10' and 18.
    finite, trap = sum((3 + n) * k for k, _, _, n in groups) + 2 * rows, 128 * 2 * k2 * 2 * k3 * d
    out.update(finite=L2(finite), trap=L2(trap), ten=L2((17 * finite + 4 * (QC + 1) * trap) * two**-400), seeds=L2(QC * QH * two**-512 + (QC + 1) * F(2 * k2) / 32 * two**-294))
    hold("Lemma 10'", max(width(ws) for _, ws in chains) < two**150 and max(cts + pairs, g[2] + tri) <= 2 ** L["normals"] and finite < 2**27 and out["ten"] < -348 and 2 * trap < two**29)
    # The chain there and back, under adaptive corruption.
    hops = 256 * (QC + 1) * (4 * k2 + 1) + 4 * k1 + 8
    ends = eps + 2 * tails + 128 * (QC + 1) * F(2 * k2) / 32 * two**-294 + 256 * small * mp.e ** (-F(100) ** 2 / (2 * sg**2)) + (small + draws + hops * ((QC + 1) * trap + finite)) * two**-400
    out.update(hops=L2(hops), ends=L2(ends + 4 * QH * two**-512 + RUN * two**-511 + two**-329))
    # Honest runs.
    k0, kf = c["cut_ko"]
    var = dict(sk=sg**2, wk=sg**2, block=sg**2, e6=sg**2 + F(4) ** c["cut_uc"][0] / 12)
    miss = lambda pb, ws, m, v: mp.gammainc(128, pb / (width(ws) ** 2 + m * v / 2) / 2, mp.inf, regularized=True)
    e2 = miss(L["pb1"], L["ym1"], cts, s2) + sum(miss(c["pb"][k], chain(c["ym"][k]), size[k], var[k]) * (2 * len(col) if k == "block" else 1) for k in size)
    out["own"] = 24 * F(c["mL"]) / E["hL"] + (k1 * d * c["m_square"] + (tri - k1 * d) * c["m_cross"]) / F(c["hlk"]) + tri * c["m_noise"] / F(c["hfk"]) + e2
    out["bits"] = [int(L2(mp.sqrt(v))) + 2 for v in (L["pb1"], c["pb"]["sk"], c["pb"]["wk"], c["pb"]["block"], c["pb"]["e6"], E["pb"][2])]
    hold("honest: own E2", e2 < F("3.1e-9") and out["bits"][0] == L["bits1"])
    hold("honest: Uc and Ko are read", bz + 32 * 2 ** (c["cut_uc"][0] - 1) + 2 ** (c["cut_uc"][1] - 1) <= bc and 256 * bc < T2 and 256 * bz < B and 2 * (T2 * pack * 128 * bz + 128 * bc) < Q2
         and 256 * c["bfk"] < Ups and 256 * (Ups * c["blk"] + c["bfk"]) < Q2 and 256 * (Ups * c["bms"] + c["bmr"]) < Q2)
    hold("honest: nine widths", 9 * w(c["kd"]) + 2**20 < c["bms"] and 9 * w(c["kd2"]) + 2 ** (k0 - 1) + 2**22 < c["bmr"] and c["hlk"] + 9 * mp.sqrt(w(c["drl"]) ** 2 + 32 * w(c["kd"]) ** 2) < c["blk"]
         and c["hfk"] + 9 * mp.sqrt(w(c["drf"]) ** 2 + 32 * w(c["kd2"]) ** 2) + 2 ** (kf - 1) + 32 * 2 ** (k0 - 1) < c["bfk"])
    hold("honest: E7 and Decode", 128 * od + 155 * sum(chain((51, 0))) + lin * bph + P < E["bL"] - E["hL"] + c["mL"] and (128 * 155 * sum(chain((45, 0))) + d * (128 * (155 * sum(nz) + p[0])) ** 2) / F(Q1) < two**-12)
    out["rest"] = L2(128 * (155 * sum(chain(c["kd2"])) + 2 ** (k0 - 1)) + 128**2 * (2 * k2 + 1) * d * 48**2)
    phase = 155 * sum(nz) + p[0] // 2
    out.update(value=L2(Ups * (128 * 155 * sum(chain(c["kd"])) + 128**2 * d * 48**2 + 1)), carry=L2(128 * (128 * 155 * sum(chain((45, 0))) + d * (128**2 + 128) * phase**2) / F(Q1) + 128**2 * two**-60))
    hold("carries: honest runs at hard sizes", out["rest"] < L2(F(Ups) / 2) and out["value"] < L2(F(Q2) / 2) and out["carry"] < -20)
    hold("the widest mask is lg", max(width(ws) for _, ws in chains) == width(chain((51, 0))))
    names = 4 * s["pieces"] * L["cts"] * k1 + 3 * k2 * (k2 + 1 + s["uc"] // 2) + 2 * k3 * k3 + k1 * (2 * k1 + 6 * s["rows"]) + 128 * 2 * k2 * k3 * 2
    out.update(names=L2(names), residues=L2(names * d))
    hold("interval masks refuse a word with 1/4 at most", max(1 - F(m) / 2 ** (m - 1).bit_length() for m in (2 * c["hlk"], 2 * c["hfk"])) <= F(1) / 4)
    return out, bad


def show(f):
    one = lambda x: mp.nstr(x, 6) if isinstance(x, mp.mpf) else str(x)
    return "; ".join(k + " " + (", ".join(map(one, v.values() if isinstance(v, dict) else v)) if isinstance(v, (list, tuple, dict)) else one(v)) for k, v in f.items())


def one_key(first, seeds, iota, core, runs=RUN, signs=QS, lanes=2):
    return L2(runs * two**first + two**seeds + mp.e ** (runs * two**iota) * (runs * two**-300 + (signs + lanes * runs + 2 + 3 * 2**22) * F(P) ** -3 + QH * two**-505 + two**core))


def part1():
    print("Part 1, conditions")
    near = lambda f, want: all(b - F("0.011") < f[k] < b for k, b in ((k, F(v)) for k, v in want.items()))
    f, bad = figures(ROWS[3][0], THREE, BATCH)
    check("control, rank 64 in batches returns the figures of engine_modules.py", not bad and f["counts"] == (5062144, 229281224, 218167984)
          and near(f, dict(od="131.39", x="57.08", y="60.10", gap="117.61", tt="153.74", eps="-130.37", iS="-75.34", iota="-75.20", finite="26.01")))
    f, bad = figures(*ROWS[3], BLOCK)
    check("control, row 3 returns its column of Table 4", not bad and f["counts"] == (5062144, 755928776, 728300464) and near(f, dict(od="133.44", tt="155.81", lanes="162.27", eps="-130.37", iota="-73.71", finite="26.98"))
          and abs(f["own"] - F("1.97e-4")) < F("1e-6"))
    three = f
    both = dict(back="-73.2", ends="-130.3", slack="-90", digit0="-31", finite="26.8", trap="26.9", value="107.2", carry="-20")
    printed = {2: dict(both, first="-130.5", iota="-73.8", seeds="-271", tails="-150.7", short="-444", od="135.43", eps="-130.52", instance="-130.52", x="56.19", y="59.89", gap="116.71", tt="157.81", lanes="162.32",
                       iS="-73.86", iH="-80.4", rest="50.7", own="2.21e-4"),
               4: dict(both, first="-130.4", iota="-73.7", seeds="-270", tails="-151.9", short="-361", od="133.44", eps="-130.408", instance="-130.408", x="57.08", y="60.10", gap="117.61", tt="155.81", lanes="162.27",
                       iS="-73.82", iH="-79.6", rest="49.8", own="1.35e-4")}
    counts, margins = {2: (1388032, 727870920, 703918768), 4: (2488832, 741407432, 715983280)}, {2: (-176, -170, F("-150.75")), 4: (-181, -166, -152)}
    for row in (2, 4):
        s, c = ROWS[row]
        print(f"row {row}: " + show({k: s[k] for k in ("tri", "packed", "uc", "unused", "widths", "lists", "parts", "rows", "pieces")}))
        for name, caps, big in (("a block", BLOCK, 48), ("within L1, on the constants of a block", dict(BLOCK, cts=176, pairs=192, norm=F(5)), 48), ("a block, honest small values up to 100", BLOCK, 100)):
            f, bad = figures(s, c, caps, big)
            check(f"  {name}: all conditions hold" + "".join(f" [{b}]" for b in bad) + (", least room of step 5 " + mp.nstr(f["reading"], 3) if big > 48 else ""),
                  not bad and all(f[k] < F(v) for k, v in printed[row].items()) and f["reading"] > F("0.32"))
        f, v = figures(s, c, BLOCK)[0], {k: F(x) for k, x in printed[row].items()}
        print("  " + show(f))
        check("  the printed counts, ratios of Lemma 3M and tails of Lemma 6M (b)", f["counts"] == counts[row] and f["kernel"][0] < F("-21.4") and f["kernel"][2] < F("-7.4") and all(a < b for a, b in zip(f["margins"], margins[row])))
        check("  no count passes that of row 3", all(a <= b for a, b in zip(f["counts"], three["counts"])) and all(f[k] <= three[k] for k in ("finite", "trap", "hops", "iH", "back", "ends", "names", "residues")))
        keys = [one_key(v["first"], v["seeds"], v["iota"], F("-127.9")), one_key(v["first"], v["seeds"], v["iota"], F("-127.9"), two**40, two**40), one_key(v["ends"], -271, v["back"], F("-127.9"), lanes=3)]
        check("  one key with all advantages zero: %s at the caps, %s at 2^40 runs and attempts, %s under adaptive corruption" % tuple(mp.nstr(x, 5) for x in keys), keys[0] < F("-65.4") and keys[1] < -89 and keys[2] < F("-65.1"))
        uses = (3, 4 + 4 * s["k1"])
        print(f"  samples {648 * s['pieces']:,} and {s['k1'] + 2 * s['rows']} at rank {s['k1']}; {s['k2']}, {s['k2'] + 1} and {s['uc'] // 2} at rank {s['k2']}; {s['k3'] + 2 * s['k2']} and {s['k3']} at rank {s['k3']}; "
              f"rows of a write {127 * 2 * s['k2']:,}, or {128 * 2 * s['k2']:,}; uses {uses}, in bits at 2^64 runs " + ", ".join(mp.nstr(64 + L2(x), 4) for x in uses + (sum(uses),)))
    cap = lambda c, n, keep: -n * (c / n * L2(c / n / keep) + (1 - c / n) * L2((1 - c / n) / (1 - keep)))
    check("an element of degree 1,024 meets its cap of 3,072 words with 2^%s" % mp.nstr(cap(F(1024), 3072, 1 - two**-26), 6), cap(F(1024), 3072, 1 - two**-26) < -50000)
    s2, c2, s4, c4 = *ROWS[2], *ROWS[4]
    plants = [("row 2, the masks of row 3", s2, dict(c2, kd=(12, 1))), ("row 2, the margins of row 3", s2, dict(c2, m_cross=5 * 2**14)), ("row 2, m_L of row 3", s2, dict(c2, mL=2**134)),
              ("row 2, b_ms of row 3", s2, dict(c2, bms=27 * 2**33)), ("row 2, the cut 46", s2, dict(c2, cut_ko=(46, 50))), ("row 2, b_fk four times", s2, dict(c2, bfk=11 * 2**49)),
              ("row 2, a last weight 12 a_12", s2, dict(c2, kd=(12, 12))), ("row 2, blocks of 16", shape(1024, 16, 16, 6, 16), c2), ("row 2, escrow of rank 7", shape(1024, 16, 16, 7, 4), c2),
              ("row 4, rank 36", shape(256, 36, 36, 24, 8), c4), ("row 4, blocks of 16", shape(256, 52, 38, 24, 16), c4),
              ("row 4, Theta_2 halved", s4, dict(c4, Theta2=3 * 2**32)), ("row 4, base 2^27", s4, dict(c4, base=2**27))]
    for name, s, c in plants:
        bad = figures(s, c, BLOCK)[1]
        check(f"plant, {name}: " + "; ".join(bad), bad)


def identities(plant=None, d=8, k1=3, k2=2):
    """Equation (1), Lemma 2M (g), item 1 of Lemma 15M and the reading of pack_3 with unused places, at ranks 3 and 2."""
    r, c = random.Random(7), THREE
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
    small, Ups = lambda: r.randint(-9, 9), c["Ups"]
    ka, u = mat(k2, k2 + 1, lambda: r.randrange(Q2)), [[[1] + [0] * (d - 1)] + [[0] * d] * k2]
    own, rest = ({n: mat(a, b, small) for n, a, b in (("X", k2 + 1, k1), ("uk", k1, k2), ("e0", k2, k1), ("e1", k1, k2 + 1))} for _ in range(2))
    tot, sk = {n: lin((1, own[n]), (1, rest[n])) for n in own}, lambda z: tr(z["X"][:1])
    Ka, Kb = lin((1, mm(ka, tot["X"])), (1, tot["e0"])), lin((Ups, mm(sk(tot), u)), (1 if plant == "sign" else -1, mm(tot["uk"], ka)), (1, tot["e1"]))
    noise, square = lambda a, b: lin((1, mm(a["e1"], b["X"])), (1, mm(a["uk"], b["e0"]))), lambda a, b: mm(sk(a), tr(sk(b)))
    ok = zero(lin((1, mm(Kb, tot["X"])), (1, mm(tot["uk"], Ka)), (-Ups, square(tot, tot)), (-1, noise(tot, tot))), Q2)
    kd, kd2 = mat(k1, k1, small), mat(k1, k1, small)
    Ko = lin((1, mm(Kb, own["X"])), (1, mm(own["uk"], Ka)), (Ups, kd), (-Ups, square(own, own)), (1, kd2), (-1, noise(own, own)))
    yk = lin((1, kd), (1, square(own, rest)), (plant != "cross", square(rest, own)), (1, square(rest, rest)))
    ok &= zero(lin((1, Ko), (-Ups, yk), (-1, kd2), (-1, noise(own, rest)), (-1, noise(rest, own)), (-1, noise(rest, rest)), (1, mm(Kb, rest["X"])), (1, mm(rest["uk"], Ka))), Q2, True)
    a, b, ct, ct2, x = mat(k1, 1, lambda: r.randrange(Q1)), mat(k1, 1, lambda: r.randrange(Q1)), mat(1, 1, lambda: r.randrange(Q1)), mat(1, 1, lambda: r.randrange(Q1)), sk(tot)
    hat, ms = lambda y: [[y[min(i, j)][max(i, j)] for j in range(k1)] for i in range(k1)], mat(k1, k1, small)
    ms, form = ms if plant == "symmetry" else hat(ms), lambda y: mm(mm(tr(a), y), b)
    ok &= zero(lin((1, mm(ct, ct2)), (1, form(ms)), (-1, mm(ct, mm(tr(b), x))), (-1, mm(ct2, mm(tr(a), x))), (-1, form(hat(lin((1, ms), (-1, mm(x, tr(x))))))),
                   (-1, mm(lin((1, ct), (-1, mm(tr(a), x))), lin((1, ct2), (-1, mm(tr(b), x)))))), Q1)
    B, T2 = c["base"], c["Theta2"]
    entries = [v for M in (tot["X"], tot["uk"]) for row in M for v in row]
    entries += [[int(plant == "unused")] * d] * (-len(entries) % 6)
    centre, read = lambda y, m: (y + m // 2) % m - m // 2, []
    for m in range(0, len(entries), 3):
        y = [(2 * centre(T2 * (v0 + B * v1 + B * B * v2) + r.randint(-T2 // 2 + 1, T2 // 2 - 1), Q2) + T2) // (2 * T2) for v0, v1, v2 in zip(*entries[m:m + 3])]
        low = [centre(v, B) for v in y]
        mid = [centre((v - w) // B, B) for v, w in zip(y, low)]
        read += [low, mid, [(v - w - B * z) // B**2 for v, w, z in zip(y, low, mid)]]
    used = k1 * (2 * k2 + 1)
    return ok and read[:used] == entries[:used] and not any(map(any, read[used:])) and len(read) > used


def streams(plant=None):
    r, is_, primes = Reads(), lambda x: plant == x, ((0, 1, 2, 3), (0, 1, 2), (1, 2))
    for row in range(5):
        name = lambda n: n + ("" if row == 0 or is_("names with no digit") else "3" if row == 4 and is_("row 4 under the digit 3") else str(row))
        if row < 2:
            for n, rows, columns, q in (("ct", 656, 1, 0), ("cm", 1, 1, 0), ("ka", 1, 1, 1), ("ca", 1, 1, 2), ("cb", 1, 1, 2), ("ae", 6, 6, 2)):
                r.matrix(name(n), 0, rows, columns, primes[q])
            for i in range(256):
                r.matrix(name("w") + " with a seed" * (i // 128), 32 * (i % 128), 32, 6, primes[2])
            continue
        s = ROWS[row][0]
        k1, k2, k3, lists = s["k1"], s["k2"], s["k3"], s["lists"]
        for n, rows, columns, q in (("ct", s["pieces"] * 648, k1, 0), ("ka", k2, k2 + 1, 1), ("ka" if is_("V' under the name ka") else "vp", s["uc"] // 2, k2, 1), ("ae", k3, k3, 2), ("ca", k1, k1, 2),
                                    ("cb", s["rows"], k1, 2), ("cm", s["rows"], k1, 0)):
            r.matrix(name(n), 0, rows, columns, primes[q])
        for i in range(256):
            r.matrix(name("w") + " with a seed" * (i // 128), (64 if is_("the stride 64 for V") else 128) * (i % 128), 2 * k2, k3, primes[2])
        for form, kind, last in ((f, k, l) for f in "uc" for k, l in (("key", 17), ("block", 11), ("move", 5))):      # each session under keys and totals of its own
            at = (row, form, kind)
            gauss = lambda n, k: r.add(at + ("draw", n), 4 * np.asarray(k)[..., None] + np.arange(4))
            flat = lambda n, k: r.add(at + ("draw", n), 4 * np.asarray(k))
            for n in "sk tk uk wk ck rk cn e2 e3 e4 e5 e6".split():
                gauss(n, [0, 1])
            by = s["pieces"] if is_("masks by the number of a cut pair") else 1
            gauss("e0", 0), gauss("e1", 0), gauss("nz", np.arange(648)), gauss("pm", np.arange(728 * by)), gauss("ym", np.arange(lists)), gauss("lane", 0), gauss("lk", [0, 2]), gauss("fk", [0, 2])
            flat("gm", 0), flat("lane-interval", 0), flat("lk", 1), flat("fk", 1), flat("hm", np.arange(728 * (form == "u")))
            r.add(at + ("toss", 1), np.arange(1, lists + 1)[:, None], np.arange(256))
            r.add(at + ("toss", 1), (13 if is_("public signs from stream 13 on") else 64) + np.arange(18 * (kind == "block")))
            for c in range(12):                                                                                     # a third number counts the lists that one stream of weights serves
                r.add(at + ("toss", 2), c, np.array(primes[c // 4])[:, None], np.arange(lists - 2 if c // 4 == 1 else 1) * (not is_("one set of weights for all lists")))
            r.add(at + ("toss", 2), 12 + np.arange(3)), r.add(at + ("toss", 3), 0), r.add(at + ("pad", "prep"), [2] + [3] * (form == "c") + list(range(4, last + 1)))
    return r.result()


def orders(s, c, plant=None):
    """The orders inside a value are one to one, the blocks part columns and rows, and cuts and numbers fit their widths."""
    k1, e = s["k1"], s["d"] // 128
    one = lambda xs, n: sorted(xs) == list(range(n))
    widths = s["widths"][:-1] if plant == "the last block is left out" else s["widths"]
    step = 2 if plant == "parts as at degree 256" else e
    places = {(m // step, step * j + m % step) for m in range(s["parts"]) for j in range(128)}
    return (one([(64 if plant == "the triangle of rank 64" else k1) * a - a * (a - 1) // 2 + b - a for a in range(k1) for b in range(a, k1)], s["tri"])
            and len(places) == 128 * s["parts"] and max(x for x, _ in places) < s["rows"] and max(y for _, y in places) < s["d"]
            and one([sum(widths[:m]) + j for m, g in enumerate(widths) for j in range(g)], k1)
            and Q2 + 2 ** (c["cut_ko"][1] - 1) < 2**118 and max(648 * s["pieces"], 128 * 127 + 2 * s["k2"], s["uc"] // 2) <= 2**16)


def engine(s, c, bits, carry):
    """The five messages of costs.engine, with the fields of a row."""
    def fields(t, layout, opened, cell=114):
        size, add, listed, d = costs.size, costs.add, costs.listed, s["d"]
        cts, pairs = costs.EXPECTED[layout][:2]
        extra, mu, ua, ub, ca, uc, ko = (t - 1).bit_length(), 128 * s["parts"], s["k3"] * d, 2 * s["k2"] * d, s["k1"] * d, s["uc"] * d, s["tri"] * d
        wide = lambda count, b: (size(count, b), size(count, b + extra))
        both = lambda x: (x, x)
        pr = 32 * (sum(bits) + (s["lists"] - 6) * bits[3])
        return (add(listed(t, size(ua, 68)), both(cts * size(N, cell) + size(s["packed"] * d, 118) + size(ub + ca + mu, 68) + size(mu, 164)), wide(uc, 104)), wide(ko, 118 - c["cut_ko"][0]),
                add((carries.new if carry else carries.old)(t, pairs, opened), (pr, pr + 32 * s["lists"] * extra)),
                add(listed(t, size(ua, 68)), both(170752 + size(ub + ca + mu, 68)), wide(uc, 99), wide(ko, 118 - c["cut_ko"][1])), add(listed(t, size(ua, 14)), wide(ca, 14)))
    return fields


def part4():
    print("Part 4, bytes")
    ring, checks, online = costs.engine, costs.own_checks, costs.online(1)[0]
    attempts = [(t, block.tries("lines")[t], block.tries("centred")[t]) for t in (2, 17, 67)]
    opened = block.POINTS + 2 * block.LINES + (2816 + 764) * 238
    openings = 8835 + 3 * 2946 + 33792 + 2 * block.LINES + (2816 + 3315 + 128 + 426 + 320 + 2816 + 256 + 611 + 234 + 2 + 121 * (1 - VOID)) * 238
    for row in (3, 2, 4):
        (s, c), got = ROWS[row], {}
        f = figures(s, c, BLOCK)[0]
        own = float(f["own"])
        costs.own_checks = lambda t: 1 - (1 - own) ** t
        for carry in (0, 1):
            costs.engine = engine(s, c, f["bits"], carry)
            fixed = costs.add(*costs.engine(17, 32, 0))[0] - 167 * costs.size(N, 114) - (carries.new if carry else carries.old)(17, 176, 0)[0]
            whole = {t: block.session(t, 643, 725, opened, openings, 238, 67)[0] / (1 - own) ** t for t in (2, 17, 67)}
            later = lambda t, a: (whole[t] * a / 238 + online * a * (1 - VOID)) / 1e6
            cell = costs.cell(17, 25, "small", costs.HASHED)
            got[carry] = [later(t, a) for t, a, _ in attempts] + [whole[17] / 1e6, fixed / 1e6]
            got[carry] += [later(t, b) for t, _, b in attempts] + [cell[k][0] / 1e6 for k in ("key", "old", "first", "one")]
            print(f"row {row}, {'by carries' if carry else 'plain'}: fixed part {fixed / 1e6:.2f}; blocks, later signature at 2, 17 and 67 signers " + ", ".join(f"{later(t, a):.3f} ({later(t, b):.3f})" for t, a, b in attempts)
                  + f", first {whole[17] / 1e6:.1f}; at 17 of 25 key generation {cell['key'][0] / 1e6:.1f}, resharing {cell['old'][0] / 1e6:.2f}; batches, first {cell['first'][0] / 1e6:.1f}, later {cell['one'][0] / 1e6:.2f}; own checks fail {own:.3g}")
        cells = [round(got[carry][k], n) for carry, k, n in ((0, 3, 0), (0, 4, 1), (0, 8, 0), (0, 9, 0), (1, 3, 0), (1, 10, 1), (1, 11, 2))]
        check(f"{'control: ' * (row == 3)}row {row} returns the printed figures that read no played attempt",
              cells == {3: [306, 60.2, 67, 63, 272, 70.8, 6.38], 2: [262, 16.5, 21, 20, 229, 25.3, 3.97], 4: [277, 31.4, 37, 35, 243, 40.8, 4.79]}[row])
        print(f"  the vectors A of a block fill {643 * N * s['k1'] * 20.5 / 1e9:.1f} GB")
    costs.engine, costs.own_checks = ring, checks


if __name__ == "__main__":
    part1()
    print("Part 2, identities")
    check("the identities hold at ranks 3 and 2, with three unused places", identities())
    for plant in ("sign", "cross", "symmetry", "unused"):
        check(f"plant, {plant}: an identity fails", not identities(plant))
    print("Part 3, streams")
    count, clashes = streams()
    check(f"no two of {count:,} reads meet: matrices of rows 0 to 4, and sessions of rows 2 to 4 in both forms of Multiply", clashes == 0)
    for plant in ("names with no digit", "row 4 under the digit 3", "V' under the name ka", "the stride 64 for V", "masks by the number of a cut pair", "public signs from stream 13 on", "one set of weights for all lists"):
        clashes = streams(plant)[1]
        check(f"plant, {plant}: {clashes:,} clashes", clashes)
    check("the orders of bytes are one to one in rows 2, 3 and 4", all(orders(*ROWS[row]) for row in (2, 3, 4)))
    spare = lambda s: ([divmod(m, 3) for m in range(s["packed"], 3 * s["uc"])], s["rows"] * s["d"] // 128 - s["parts"], figures(s, ROWS[4 if s["d"] == 256 else 2][1], BLOCK)[0]["bits"])
    check("unused places, dropped parts and widths are those of the text", spare(ROWS[2][0]) == ([], 2, [68, 21, 22, 23, 26, 23]) and [118 - x for x in ROWS[2][1]["cut_ko"]] == [74, 68]
          and spare(ROWS[4][0]) == ([(1334, 2), (1335, 0), (1335, 1), (1335, 2)], 0, [68, 21, 22, 23, 27, 23]))
    for row, plant in ((4, "the last block is left out"), (2, "parts as at degree 256"), (4, "the triangle of rank 64")):
        check(f"plant, row {row}, {plant}: an order fails", not orders(*ROWS[row], plant))
    part4()
    sys.exit(0 if good else 1)
