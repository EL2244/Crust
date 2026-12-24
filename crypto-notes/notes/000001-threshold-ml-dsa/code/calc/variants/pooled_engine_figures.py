"""Every figure of the engine's proof (proofs/moulin-unaided-engine.md, its lemmas and Theorem C) at the constants of the pooled pick.
Run: python3 pooled_engine_figures.py   (seconds; needs mpmath). Logarithms are base 2. A bare number names a lemma of the engine's proof, and Theorem C is its theorem.
Controls: at the constants of 44 bits the same program returns the figures that the engine's proof prints,
a fixed sum of the terms in the base lemma on finite draws, at rows to 2^200, stays under 2^-428, and each planted change fails a line."""
import re
import sys
from importlib import import_module
from math import comb
from pathlib import Path
import mpmath as mp

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "moulin"))
L2, is_prime, sm, weights = (getattr(import_module("engine_figures"), k) for k in ("L2", "is_prime", "sm", "weights"))
F, n, two = mp.mpf, 16384, mp.mpf(2)
a = lambda m: weights(m)[-1]
SAME = dict(Theta=2**40, bkey=27 * 2**38, pb2=5 * 2**39, pb3=3 * 2**42, bz=4600, bK=27 * 2**45, hK=3 * 2**47, mK=17 * 2**15, cap=4050, cut=(41, 47),
            ym2=(5, 3 * a(5)), ym3=(6, 0), kd=(13, 3 * a(13)), dr=(15, 2 * a(15)), ma=(3, 0), Qh=180, Qrun=64)
OLD = dict(SAME, P=240 * 8380417 * 2**13 + 1, root=7, vb=6, p=[2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103], drop=1, T=128, rows=176, pairs=192, norm=F(5), radix=45, digits=8, lanes=3,
           nz=(16, 3 * a(16)), ym1=(21, 4 * a(21)), pm=(45, 0), lg=(51, 0), prec=("0.0324", "0.0035", "0.0004"), pb1=17 * 2**127, bits=(67, 22, 23), ko=(77, 71), e2=156,
           hL=9 * 2**152, mL=15 * 2**134, bL=19 * 2**151, Ups=29 * 2**54, bt=lambda t: 40 + (15 * t).bit_length(), keys=5, trap=128, W=22, changes=4, per=-400, row=150, sq=300,
           sig="7.66111", d="0.01596", pr=dict(od=137.39, tt=159.73, sum=162.49, upx=117.40, k0=-36, snd=-130.74, run=-130.71, thm=-130.7, iS=-75.791, iH=-83.5, iota=-75.78, thm_iota=-75.78, eta="1.0003",
                                                s0="4.329", sx="2.155", len=(70.23, 25.34, 26.48), ne=38.46, val=65.34, s4=31.34, fin=-350))
NEW = dict(SAME, P=524243 * 2**53 + 1, root=3, vb=9, p=[2**43 - 175, 2**34 - 143, 2**34 - 207, 2**51 - 495, 2**51 - 559], drop=2, T=17, rows=128, pairs=240, norm=F(13) / 2, radix=47, digits=13, lanes=2,
           nz=(26, 36 * 2**66), ym1=(31, 36 * 2**80), pm=(64, 2**175), lg=(70, 3 * 2**191), prec=("0.0344", "0.0018", "0.0002"), pb1=23 * 2**182, bits=(95, 22, 23), ko=(70, 64), e2=208,
           hL=45 * 2**202, mL=2**192, bL=91 * 2**201, Ups=5 * 2**53, bt=lambda t: 72 + (t - 1).bit_length(), keys=4, trap=127, W=64, changes=5, per=-460, row=200, sq=400,
           sig="7.6783", d="0.0189", pr=dict(od=191.93, tt=209.79, sum=211.96, upx=110.56, k0=-34, snd=-131.78, run=-131.77, thm=-131.7, iS=-75.08, iH=-83.5, iota=-75.07, thm_iota=-75.0, eta="1.0005",
                                              s0="4.328", sx="2.155", len=(95.03, 22.43, 23.56), ne=35.55, val=62.43, s4=28.43, fin=-367))
ROOM = {}
ws = lambda c: weights(c[0]) + ([c[1]] if c[1] else [])
width = lambda c: F("13.2") * mp.sqrt(sum(F(w) ** 2 for w in ws(c)))
top = lambda c: 155 * sum(ws(c))


def grows(c):
    """Exact test that each weight grows the squared norm by less than (47 + 21 sqrt 5) / 2."""
    w, s, ok = ws(c), 1, True
    for x in w[1:]:
        t = 2 * (s + x * x) - 47 * s
        ok, s = ok and (t <= 0 or t * t < 2205 * s * s), s + x * x
    return ok


def finite(row, scale, cut, rounds, prec, given=480, normals=24):
    """log2 of the cost of one finite draw: a rejection sampler on a power of two of points that cover cut deviations a side, normals on the grid 2^-scale."""
    rate = F("2.5") / (2 * (2 * cut + 1))
    sampler = 2 * mp.e ** (-F(cut) ** 2 / 2) * (1 + F(1) / cut) / F("2.5") + (1 - rate) ** rounds + rounds * two ** -prec
    normal = 2 * sampler + F(cut) ** 2 * two ** (-2 * scale)
    shift = two ** (row + normals / F(2) - scale - 1) + two ** (-given + normals / F(2)) * (2 * cut + 2)
    return L2(max(normal, sampler + F("0.51") * shift))


def figures(c):
    out, P, p, T, pr = [], c["P"], c["p"], c["T"], c["pr"]
    def hold(name, value, bound, less=True): out.append((name, F(value), F(bound), bool(value < bound if less else value > bound)))
    Q1, Q2, Q3, D = mp.fprod(p), F(p[0] * p[1] * p[2]), F(p[1] * p[2]), mp.fprod(p[:c["drop"]])
    claims, k1 = c["lanes"] * c["digits"], c["rows"] * n
    low = 128 * (18 + claims)
    # Lemmas 2 to 5.
    hold("2: numbers that are no primes of 17 mod 32, repeats, and P", sum(not is_prime(x) or x % 32 != 17 for x in p) + len(p) - len(set(p)) + (not is_prime(P)) + (P in p), 1)
    hold("2: rt^n + 1 mod P", (pow(pow(c["root"], (P - 1) // (2 * n), P), n, P) + 1) % P + (P - 1) % (2 * n), 1)
    hold("2: 128^64 against the least prime^16", 448, 16 * L2(min(p)))
    half = c["radix"] // 2
    bdi = half * c.get("emb", 11586)
    hold("2: half radix n / sqrt 2 against beta_di", half * n / mp.sqrt(2), bdi)
    hold("2: P against radix^digits", L2(P), c["digits"] * L2(c["radix"]))
    hold("2: parts of low against 128", low // 128, 129)
    hold("3, 4: changes in p1, p2, Theta, b_z; parties over 128", sum(x != y for x, y in zip((p[1], p[2], c["Theta"], c["bz"]), (2**34 - 143, 2**34 - 207, 2**40, 4600))) + (T > 128), 1)
    ln = [T * mp.sqrt(F(x)) / 5 for x in (c["pb1"], c["pb2"], c["pb3"])]
    for i, Q in enumerate((Q1, Q2, Q3)):
        hold("5: len_%d" % (i + 1), L2(ln[i]), pr["len"][i])
        hold("5: 4 len_%d against Q_%d" % (i + 1, i + 1), L2(4 * ln[i]), L2(Q))
    # Lemma 6.
    sig = width(c["nz"]) / P
    hold("6: width of nz over P", sig, F(c["sig"]))
    tail = lambda k, d: mp.e ** (-k * (d - mp.log(1 + d)) / 2)
    bph = mp.sqrt((1 + F(c["d"])) * k1 * ((F(c["sig"]) * P) ** 2 + D**2 / 12))
    bpl = mp.sqrt(F("1.085069") * 4 * n * F("4.2") ** 2)
    hold("6: a long list of phases, with 8 ideals a dropped prime", L2(tail(k1, F(c["d"])) + 8 * c["drop"] * F("0.096") ** 2048), -262)
    hold("6: a long pl_2", L2(tail(4 * n, F("0.085069"))), -161.93)
    od = c["norm"] / 2 * bdi * bph**2
    hold("6: od (beta_ph 2^%.2f)" % L2(bph), L2(od), min(pr["od"], L2(c["mL"])))
    hold("6: tail of ch os", L2(2 * n * (1 + two**-86) * (1 - F("0.77") ** 2) ** -128 * mp.e ** (-F("0.77") * c["mK"] / (64 * F("4.2") ** 2))), -367.1)
    hold("7: margins against half-widths", max(F(c["mL"]) / c["hL"], F(c["mK"]) / c["hK"]), 1)
    # Lemma 8.
    chains = [(k1, "nz"), (c["pairs"] * n, "pm"), (256, "ym1"), (256, "ym2"), (256, "ym3"), (claims, "lg"), (2 * n, "kd"), (2 * n, "dr"), (12288 + 6 * n + 2 * low, "ma")]
    hold("8: chains with a step that grows the norm by gr or more", sum(not grows(c[k]) for _, k in chains), 1)
    small, draws, adds = 8 * n + 12288 + 2 * low, sum(k * len(ws(c[x])) for k, x in chains), sum(k * (len(ws(c[x])) - 1) for k, x in chains)
    iS = small * two ** F("-100.48") + draws * two ** F("-104.04") + adds * two ** F("-104.62")
    hold("8: iota_S (%d small values, %d draws, %d additions)" % (small, draws, adds), L2(iS), pr["iS"])
    # Lemmas 11 to 13.
    hold("11: keys of draws", L2(c["keys"]) + c["Qh"] - 512, -329)
    hold("12.4: 64 len_2 + 2 T b_z", L2(64 * ln[1] + 2 * T * c["bz"]), min(pr["s4"], L2(Q2 / 2)))
    hold("12.5: ne", L2((c["cap"] + 1) * ln[2] + T * 48), min(pr["ne"], L2(c["Theta"] / 2)))
    hold("12.5: the escrowed value", L2(c["Theta"] * (ln[1] + T * 48 + F(1) / 2)), min(pr["val"], L2(Q3 / 2)))
    lr = [ln[0] + bph, ln[1] + bpl]
    hold("12.5: lr_1 against Q_1 / 2", L2(lr[0]), L2(Q1 / 2))
    hold("12.5: lr_2 against Q_2 / 2", L2(lr[1]), L2(Q2 / 2))
    x = 64 * (T * c["bkey"] + ln[1] ** 2) + 2 * T * c["bK"]
    y = x - 32 * ln[1] ** 2
    hold("12.6: y against Upsilon (over 2^51: x %.2f, y %.2f, Upsilon %.0f)" % (x / two**51, y / two**51, c["Ups"] / 2**51), L2(y), L2(c["Ups"]))
    hold("12.6: Upsilon x + y", L2(c["Ups"] * x + y), min(pr["upx"], L2(Q2)))
    k0 = mp.sqrt(k1) * P / 2
    tt = c["norm"] / 2 * bdi * ln[0] ** 2 + k0 * ln[0]
    hold("12.7: tt", L2(tt), pr["tt"])
    hold("12.7: tt + T b_L (T b_L 2^%.2f; share of Q_1 / 2 %.3f, od of m_L %.3f)" % (L2(T * c["bL"]), 2 * (tt + T * c["bL"]) / Q1, od / c["mL"]), L2(tt + T * c["bL"]), min(pr["sum"], L2(Q1 / 2)))
    eps = 1 / F(comb(128, 32) * 2**32) + 3 * two ** F("-136.66") + 3 * F(min(p)) ** -4 + F(P) ** -c["lanes"]
    hold("12: epsilon_snd", L2(eps), pr["snd"])
    hold("13: losses of a run", L2(eps + two ** F("-161.8") + two ** (c["Qrun"] - 511) + two ** (c["Qh"] - 511) + two**-93000), pr["run"])
    hold("Theorem C: first term", L2(two ** pr["run"] + two**-329 + two ** (c["Qrun"] - 512)), pr["thm"])
    # Lemma 14.
    hold("14: the part at k = 0 over r", L2(k0 / (c["norm"] * bdi * lr[0])), pr["k0"])
    hold("14: the squares of the lanes over r^2", claims - c["lanes"] + c["lanes"] * (1 + two ** pr["k0"]) ** 2, claims + F("0.03"))
    hints = {1: [(256 * k1 * F(P) ** 2, "ym1", c["prec"][0]), (2 * n * lr[0] ** 2 * F(P) ** 2, "pm", c["prec"][1]), ((claims + F("0.03")) * (c["norm"] * bdi * lr[0] * P) ** 2, "lg", c["prec"][2])],
             2: [(3 * n * lr[1] ** 2, "kd", "0.0006"), (3072 * n * lr[1] ** 2, "dr", "0.0006"), (1024 * n, "ym2", "0.0026"), (1024, "ma", "0.0035")],
             3: [(256 * 45056, "ym3", "0.0004"), (1024, "ma", "0.0035")], 4: [(1024, "ma", "0.0035")]}
    size, rows = {1: k1, 2: 4 * n, 3: 45056, 4: 2 * n + 2 * low}, {1: 256 + c["pairs"] * n + claims, 2: 6 * n + 256, 3: 45312, 4: 2 * n + 2 * low}
    least, iH = {1: (pr["s0"], pr["sx"]), 2: ("3.953", "1.8788"), 3: ("4.062", "1.971"), 4: ("4.076", "1.982")}, 0
    for g in hints:
        for op, mask, prec in hints[g]:
            hold("14: group %d under %s" % (g, mask), op / (width(c[mask]) ** 2 - F("6.25")), F(prec))
        s0 = 1 / mp.sqrt((sig if g == 1 else F("4.2")) ** -2 + sum(F(h[2]) for h in hints[g]))
        sf = mp.sqrt(max(s0**2 - F("10.24"), F("0.01")))
        sx = F("3.2") * sf / s0
        hold("14: group %d, sigma_0" % g, s0, F(least[g][0]), False)
        hold("14: group %d, sigma_x" % g, sx, F(least[g][1]), False)
        iH += rows[g] * mp.log(1 + sm(F("2.5"))) + size[g] * mp.log(abs((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(sx)))))
    hold("14: iota_H", L2(iH), pr["iH"])
    hold("Theorem C: iota_S + iota_H", L2(two ** pr["iS"] + two ** pr["iH"]), pr["iota"])
    hold("Theorem C: the factor at the cap on runs", mp.e ** (two ** (c["Qrun"] + pr["thm_iota"])), F(pr["eta"]))
    # Finite draws.
    widest = max(width(c[k]) for _, k in chains)
    hold("10: widest mask against the rows", L2(widest), c["row"])
    hold("10: its square", 2 * L2(widest), c["sq"])
    hold("10: normals on a row", L2((c["rows"] + c["pairs"]) * n), 24)
    fin = 3 * sum(size.values()) + 2 * sum(rows.values()) + sum(size[g] * len(hints[g]) for g in size)
    hold("10: draws of a target run (%d)" % fin, L2(fin), 25)
    hold("10: draws of one write", L2(c["trap"] * 384 * 1024), 25.9)
    hold("10: all games and writes, for one run", L2(17 * two**25 + c["changes"] * (two ** c["W"] + 2) * two ** F("25.9")) + c["per"], pr["fin"])
    # Caps on draws, widths on the wire, and honest sessions.
    miss = 1 - F(P) / two ** (8 * c["vb"] if c["vb"] == 9 else 44)
    hold("caps: values mod P, the worst count", max((2 * k + 1017) + (k + 1018) * L2(miss) for k in (1, 2**22)), -1000)
    hold("caps: one try of an interval, a residue or a challenge", max([1 - F(2 * h) / two ** (2 * h).bit_length() for h in (c["hL"], c["hK"])] + [1 - F(x) / two ** x.bit_length() for x in p] + [F(31) / 128]), F(7) / 16 + two**-60)
    hold("caps: bytes of a residue against a word", max((x.bit_length() + 7) // 8 for x in p), 9)
    for k, b in zip(c["cut"], c["ko"]):
        hold("wire: Q_2 / 2^%d, rounded, in %d bits" % (k, b), L2(Q2 / two**k + 1), b)
    for x2, b in zip((c["pb1"], c["pb2"], c["pb3"]), c["bits"]):
        hold("wire: a projection past E2 in %d bits" % b, L2(x2) / 2, b - 1)
    hold("wire: squared length of a false sum", 8 + 2 * (c["bits"][0] + (T - 1).bit_length()), c["e2"] + 1)
    hold("honest: T b_key and T b_K against Upsilon / 2", L2(T * max(c["bkey"], c["bK"])), L2(c["Ups"] / 2))
    hold("honest: (Upsilon + 1) T b_K against Q_2 / 2", L2((c["Ups"] + 1) * T * c["bK"]), L2(Q2 / 2))
    r = c["pb1"] / (256 * (width(c["ym1"]) ** 2 + k1 * ((sig * P) ** 2 + D**2 / 12) / 2))
    hold("honest: own E2 on the first projection", -128 * (r - 1 - mp.log(r)) / mp.log(2), -17)
    hold("honest: E7, h_L + P + 14 lg + T od + the part at k = 0", L2(c["hL"] + P + 14 * width(c["lg"]) + T * od + k0 * bph), L2(c["bL"]))
    err = sum(two**-128 + F(x) * two**-192 for x in p) * two ** c["bt"](T) if c["vb"] == 9 else F(0)
    hold("honest: error of the sum of fractions, in steps", L2(err + two**-999), -47)
    hold("honest: Decode at 2 to T parties", max(F(P) * t * (F(1) / 2 + err) / two ** c["bt"](t) + (t * (top(c["pm"]) + P) + t * t * bph**2) / Q1 for t in range(2, T + 1)), F(1) / 2)
    hold("honest: E3 and E4 end a session of 17", 1 - (1 - claims * F(c["mL"]) / c["hL"] - 2 * n * F(c["mK"]) / c["hK"]) ** 17, F("0.0103"))
    if c is NEW:
        at = lambda name: next(x for x in out if x[0].startswith(name))
        ROOM.update({"step 7": L2(Q1 / 2) - at("12.7: tt + T")[1], "od": L2(c["mL"]) - at("6: od")[1], "step 6, y": L2(c["Ups"]) - L2(y), "step 6, Q_2": L2(Q2) - at("12.6: Ups")[1],
                     "digits": at("2: P against")[2] - at("2: P against")[1], "the two iota under 2^-75": pr["thm_iota"] - at("Theorem C: iota")[1], "first term": pr["thm"] - L2(eps),
                     "honest E7": at("honest: E7")[2] - at("honest: E7")[1], "honest Decode": -1 - L2(at("honest: Decode")[1])})
        ROOM.update({"precision, group %s under %s" % (x[0][10], x[0].split()[-1]): L2(x[2] / x[1]) for x in out if " under " in x[0]})
    return out


def sweeps(size, pairs):
    v = [1 << 20] * size
    for _ in range(4096):
        s = [0] * size
        for x, y in pairs:
            s[x] += v[y]; s[y] += v[x]
        new = [max(x, -(-2 * y // 13)) for x, y in zip(v, s)]
        if new == v or max(new) >= 1 << 56:
            return new == v
        v = new
    return False


def small_checks():
    """Lemma 10 on small widths, the norm test at its edge, and the sum of fractions."""
    out = []
    with mp.workprec(80):
        def law(s, c):
            w = [mp.e ** (-(j - c) ** 2 / (2 * s * s)) for j in range(-200, 201)]
            return [x / sum(w) for x in w]
        move = max(sum(abs(x - y) for x, y in zip(law(s, c), law(s, c + d))) / 2 / d * s for s in (F(1), F(3)) for c in (F(0), F("0.25"), F("0.5")) for d in (F("0.001"), F("0.3")))
        out.append(("a shift of the centre by y moves the distribution by y / sigma times", move, F("0.51")))
        rnd = max(sum(abs(x - mp.ncdf(j + F(1) / 2, 0, s) + mp.ncdf(j - F(1) / 2, 0, s)) for j, x in zip(range(-200, 201), law(s, 0))) / 2 * s * s for s in (F(2), F(8)))
        out.append(("a rounded normal lies from the discrete one at scale^-2 times", rnd, F(1)))
    star = lambda d, sq: [(0, i) for i in range(1, d + 1)] + [(0, 0)] * sq
    edge = [(sweeps(d + 1, star(d, sq)), sq + mp.sqrt(sq * sq + d) <= F(13) / 2) for d, sq in ((42, 0), (43, 0), (29, 1), (30, 1))]
    out.append(("stars on which the norm test and the norm disagree (pass, fail, pass, fail)", sum(x != y for x, y in edge) + (sum(x for x, _ in edge) != 2), 1))
    P, p, worst, x = NEW["P"], NEW["p"], 0, 1
    Q = p[0] * p[1] * p[2] * p[3] * p[4]
    for _ in range(2000):
        x = (x * 0x9E3779B97F4A7C15F39CC0605CEDC835 + 12345) ** 2 % Q
        s = 0
        for g in p:
            y, w = x * pow(P * (Q // g), -1, g) % g, (1 << 192) // g
            s += y * (w >> 64) + (y * (w & (1 << 64) - 1) >> 64)
        worst = max(worst, ((x * pow(P, -1, Q) % Q << 128) // Q - s) % (1 << 128))
    out.append(("largest error of 2,000 sums of fractions, log2 steps at 77 bits", L2(F(worst + 1) / 2 ** 51), -47))
    return [(k, F(v), F(b), bool(v < b)) for k, v, b in out]


if __name__ == "__main__":
    show = lambda x: print("  %s %s: %s against %s" % ("pass" if x[3] else "FAIL", x[0], mp.nstr(x[1], 8), mp.nstr(x[2], 8)))
    old, new = figures(OLD), figures(NEW)
    good = all(x[3] for x in old + new)
    print("control, 44 bits: %d of %d lines hold at the figures that the engine's proof prints; among them" % (sum(x[3] for x in old), len(old)))
    [show(x) for x in old if not x[3] or x[0][:6] in ("6: od ", "8: iot", "12.7: ", "12: ep", "14: io") or x[0].startswith("10: draws")]
    print("72 bits")
    [show(x) for x in new]
    d = [("10: one draw, rows to 2^200, 32 deviations, 2^15 rounds of 1,024 bits, normals on 2^-700", finite(200, 700, 32, 2**15, 1024), F(NEW["per"])),
         ("control, the samplers of the base lemma at rows to 2^200", L2(F("1.29") * (two ** (212 - 641) + two ** (-480 + 12 + 6)) + two**-465), F(-428))]
    d = [(k, v, b, bool(v < b)) for k, v, b in d] + small_checks()
    [show(x) for x in d]
    good &= all(x[3] for x in d)
    p42 = next(x for x in range(2**42 - 15, 0, -32) if is_prime(x))
    plants = [("T", 18), ("rows", 136), ("pairs", 244), ("norm", F(7)), ("radix", 46), ("lanes", 1), ("drop", 3), ("pb1", 24 * 2**182), ("pb1", 20 * 2**182), ("mL", 15 * 2**188), ("hL", 44 * 2**202),
              ("bL", 96 * 2**201), ("Ups", 9 * 2**52), ("Ups", 7 * 2**53), ("bK", 30 * 2**45), ("pm", (64, 0)), ("lg", (70, 0)), ("lg", (70, 2**196)), ("ym1", (31, 34 * 2**80)),
              ("nz", (26, 30 * 2**66)), ("p", [p42] + NEW["p"][1:]), ("p", NEW["p"][:4] + [2**50 - 591]), ("ko", (69, 64)), ("ko", (70, 63)), ("e2", 207), ("bits", (94, 22, 23)),
              ("cap", 5000), ("W", 70), ("per", -400), ("row", 150), ("sq", 300), ("root", 2), ("bt", lambda t: 71 + (t - 1).bit_length()), ("mK", 2**15), ("d", "0.018")]
    for k, v in plants:
        bad = [x[0] for x in figures(dict(NEW, **{k: v})) if not x[3]]
        print("plant %s: %s" % (k, "fails " + bad[0].split(" (")[0] if bad else "MISSED"))
        good &= bool(bad)
    for k, v in (("T", 18), ("rows", 136)):
        print("past the caps, %s = %d: %s" % (k, v, [x[0] for x in figures(dict(NEW, **{k: v})) if x[0].startswith("12.7: tt + T")][0].split("; ")[1][:-1]))
    shares = lambda **k: [float(y) for y in re.findall(r"\d\.\d{3}", [x[0] for x in figures(dict(NEW, **k)) if x[0].startswith("12.7: tt + T")][0].split("; ")[1])]
    print("with half radix n in place of half radix n / sqrt 2: share of Q_1 / 2 %.3f, od of m_L %.3f" % tuple(shares(emb=n)))
    good &= shares(emb=n) == [1.059, 1.341]
    print("od passes m_L from %d ciphertexts on" % next(k for k in range(128, 177) if [x[1] for x in figures(dict(NEW, rows=k)) if x[0].startswith("6: od")][0] > L2(NEW["mL"])))
    print("least room in bits, against moduli, gaps, margins and precisions: " + "; ".join("%s %s" % (k, mp.nstr(v, 2)) for k, v in sorted(ROOM.items(), key=lambda x: x[1]) if v < 0.13))
    for name, args in (("2^13 rounds", (200, 700, 32, 2**13, 1024)), ("24 deviations", (200, 700, 24, 2**15, 1024)), ("normals on 2^-640", (200, 640, 32, 2**15, 1024)), ("400 bits", (200, 700, 32, 2**15, 400))):
        print("plant %s: one draw costs 2^%.1f" % (name, finite(*args)))
        good &= finite(*args) > NEW["per"]
    print("ok" if good else "FAIL")
    sys.exit(0 if good else 1)
