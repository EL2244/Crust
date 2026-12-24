"""The engine of unaided Moulin refitted to the prime of the pooled pick (specs/glaze-pooled-engine.md).
Run: python3 pooled_engine_fit.py   (seconds). Each line is a condition of proofs/moulin-unaided-engine.md that reads P, a modulus, a cap or the count of parties,
or a chance that an honest session ends early. Controls: the same program passes the engine's own constants at 44 bits, and each planted change fails a line."""
import sys
from importlib import import_module
from math import comb
from pathlib import Path
import mpmath as mp

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "moulin"))
L2, is_prime, sm, weights = (getattr(import_module("engine_figures"), name) for name in ("L2", "is_prime", "sm", "weights"))

n, F = 16384, mp.mpf
OLD = dict(P=240 * 8380417 * 2**13 + 1, root=7, p=[2**50 - 591, 2**34 - 143, 2**34 - 207, 2**46 - 1103], drop=1, parties=128, rows=176, pairs=192, norm=5, radix=45, digits=8, lanes=3,
           nz=(16, 3 * weights(16)[-1]), ym=(21, 4 * weights(21)[-1]), pm=(45, 0), lg=(51, 0), prec=("0.0324", "0.0035", "0.0004"), pb=17 * 2**127, bits=67,
           hL=9 * 2**152, mL=15 * 2**134, bL=19 * 2**151, Ups=29 * 2**54, bt=lambda t: 40 + (15 * t).bit_length(), snd=-130.74, iota=-75.78)
NEW = dict(P=524243 * 2**53 + 1, root=3, p=[2**43 - 175, 2**34 - 143, 2**34 - 207, 2**51 - 495, 2**51 - 559], drop=2, parties=17, rows=128, pairs=240, norm=F(13) / 2, radix=47, digits=13, lanes=2,
           nz=(26, 36 * 2**66), ym=(31, 36 * 2**80), pm=(64, 2**175), lg=(70, 3 * 2**191), prec=("0.0344", "0.0018", "0.0002"), pb=23 * 2**182, bits=95,
           hL=45 * 2**202, mL=2**192, bL=91 * 2**201, Ups=5 * 2**53, bt=lambda t: 72 + (t - 1).bit_length(), snd=-131.5, iota=-75.0)


def width(c):
    return F("13.2") * mp.sqrt(sum(F(w) ** 2 for w in weights(c[0])) + F(c[1]) ** 2)


def figures(c):
    out, P, p, T = [], c["P"], c["p"], c["parties"]
    hold = lambda name, value, bound: out.append((name, value, bound, value < bound))
    Q1, Q2, Q3, D = mp.fprod(p), F(p[0]) * p[1] * p[2], F(p[1]) * p[2], mp.fprod(p[:c["drop"]])
    claims, half = c["lanes"] * c["digits"], c["radix"] // 2
    hold("numbers that are not primes of 17 mod 32", sum(not is_prime(x) or x % 32 != 17 for x in p) + len(p) - len(set(p)) + (not is_prime(P)), 1)
    hold("root^n + 1 mod P", (pow(pow(c["root"], (P - 1) // (2 * n), P), n, P) + 1) % P, 1)
    hold("log2 128^64 against the least prime^16", 64 * 7, 16 * L2(min(p)))
    hold("log2 P against radix^digits", L2(P), c["digits"] * L2(c["radix"]))
    hold("parts of Cm", 6 + 12 + claims, 129)
    for k in ("nz", "ym", "pm", "lg"):
        hold("last weight of %s against the next of its chain" % k, c[k][1], weights(c[k][0] + 1)[-1] + 1)
    bdi, k1 = half * 11586, c["rows"] * n
    sig = width(c["nz"]) / P
    var = (sig * P) ** 2 + D**2 / 12
    d = mp.findroot(lambda x: k1 * (x - mp.log(1 + x)) / 2 - 265 * mp.log(2), 0.02)
    bph = mp.sqrt((1 + d) * k1 * var)
    ln1, ln2 = T * mp.sqrt(c["pb"]) / 5, T * mp.sqrt(5 * 2**39) / 5
    lr1 = ln1 + bph
    hold("log2 4 len_1 against Q_1", L2(4 * ln1), L2(Q1))
    od = c["norm"] / 2 * bdi * bph**2
    hold("log2 od against m_L", L2(od), L2(c["mL"]))
    x = 64 * (T * 27 * 2**38 + ln2**2) + 2 * T * 27 * 2**45
    y = x - 32 * ln2**2
    hold("log2 y against Upsilon", L2(y), L2(c["Ups"]))
    hold("log2 Upsilon x + y against Q_2", L2(c["Ups"] * x + y), L2(Q2))
    tt = c["norm"] / 2 * bdi * ln1**2 + mp.sqrt(k1) * P / 2 * ln1
    hold("log2 tt + T b_L against Q_1 / 2 (tt %.2f, T b_L %.2f)" % (L2(tt), L2(T * c["bL"])), L2(tt + T * c["bL"]), L2(Q1 / 2))
    hold("log2 epsilon_snd", L2(1 / F(comb(128, 32) * 2**32) + 3 * F(2) ** F("-136.66") + 3 * F(min(p)) ** -4 + F(P) ** -c["lanes"]), c["snd"])
    ops = (256 * k1, 2 * n * lr1**2, (claims + F("0.03")) * (c["norm"] * bdi * lr1) ** 2)
    for k, op, pr in zip(("ym", "pm", "lg"), ops, c["prec"]):
        hold("hint under %s against its precision" % k, op * P**2 / (width(c[k]) ** 2 - F("6.25")), F(pr))
    s0 = 1 / mp.sqrt(sig**-2 + sum(F(x) for x in c["prec"]))
    sf = mp.sqrt(s0**2 - F("3.2") ** 2)
    one = mp.log((1 + sm(F("3.2"))) * (1 + sm(sf)) / ((1 - sm(s0)) * (1 - sm(F("3.2") * sf / s0))))
    low = 128 * (18 + claims)
    # Groups 2 to 4 keep their widths and masks. Their hints fit at 128 parties, so at fewer, and only the commitment's count of parts moves.
    rest = sum(k * mp.log((1 + sm(F("3.2"))) * (1 + sm(mp.sqrt(F(a) ** 2 - F("10.24")))) / ((1 - sm(F(a))) * (1 - sm(F(b))))) for k, a, b in ((4 * n, "3.953", "1.8788"), (45056, "4.062", "1.971"), (2 * n + 2 * low, "4.076", "1.982")))
    hints = (256 + c["pairs"] * n + claims + 6 * n + 512 + 45056 + 2 * n + 2 * low) * mp.log(1 + sm(F("2.5"))) + k1 * one + rest
    count = lambda k: c[k][0] + (c[k][1] > 0)
    chains = [(k1, count("nz")), (c["pairs"] * n, count("pm")), (256, count("ym")), (256, 6), (256, 6), (claims, count("lg")), (2 * n, 14), (2 * n, 16), (12288 + 6 * n + 2 * low, 3)]
    samplers = (8 * n + 12288 + 2 * low) * F(2) ** F("-100.48") + sum(k * m * F(2) ** F("-104.04") + k * (m - 1) * F(2) ** F("-104.62") for k, m in chains)
    hold("log2 iota_S + iota_H (sigma_0 %.3f; iota_H 2^%.1f)" % (s0, L2(hints)), L2(samplers + hints), c["iota"])
    hold("log2 widest mask against the rows of Lemma 10, read at 2^200", L2(max(width(c[k]) for k in ("ym", "pm", "lg"))), 200)
    hold("log2 normals on a row of Lemma 10", L2((c["rows"] + c["pairs"]) * n), 24)
    # Honest sessions.
    mean = width(c["ym"]) ** 2 + k1 * var / 2
    r = c["pb"] / (256 * mean)
    hold("log2 chance that E2 refuses an honest party's first projection", -128 * (r - 1 - mp.log(r)) / mp.log(2), -17)
    hold("log2 sqrt(pb_1) against the bits of a projection", L2(c["pb"]) / 2, c["bits"] - 1)
    hold("E7 on honest sums: log2 h_L + P + 14 lg + T od against b_L", L2(c["hL"] + P + 14 * width(c["lg"]) + T * od), L2(c["bL"]))
    sp = T * (14 * width(c["pm"]) + P) + T * T * bph**2
    hold("Decode at 2 to T parties: worst error against 1/2", max(F(P) * t / 2 / 2 ** c["bt"](t) + sp / Q1 for t in range(2, T + 1)), F(1) / 2)
    early = 1 - (1 - claims * F(c["mL"]) / c["hL"] - 2 * n * 17 * F(2) ** 15 / (3 * F(2) ** 47)) ** min(T, 17)
    hold("E3 and E4 end an honest session at 17 parties", early, F("0.02"))
    return out, (L2(Q1), L2(Q2), L2(Q1 / D), sig, [L2(width(c[k])) for k in ("nz", "ym", "pm", "lg")])


if __name__ == "__main__":
    good = True
    for name, c in (("control, the engine at 44 bits", OLD), ("the fit at 72 bits", NEW)):
        out, (q1, q2, sent, sig, ws) = figures(c)
        print("%s: Q_1 %.3f bits, Q_2 %.3f, an upload %.3f; noise %.3f P; widths 2^%.2f, 2^%.2f, 2^%.2f, 2^%.2f" % (name, q1, q2, sent, sig, *ws))
        for line, value, bound, ok in out:
            if c is NEW or not ok:
                print("  %s %s: %s against %s" % ("pass" if ok else "FAIL", line, mp.nstr(F(value), 7), mp.nstr(F(bound), 7)))
            good &= ok
    plants = dict(parties=19, rows=144, pairs=280, norm=7, radix=46, lanes=1, pb=20 * 2**182, mL=7 * 2**189, hL=20 * 2**202, bL=104 * 2**201, Ups=4 * 2**53, pm=(64, 0), lg=(70, 0), ym=(31, 34 * 2**80), nz=(26, 24 * 2**66),
                  p=NEW["p"][:4] + [2**50 - 591], bt=lambda t: 71 + (t - 1).bit_length())
    for k, v in plants.items():
        bad = [x[0] for x in figures(dict(NEW, **{k: v}))[0] if not x[3]]
        print("plant %s: %s" % (k, "fails " + bad[0] if bad else "MISSED"))
        good &= bool(bad)
    print("ok" if good else "FAIL")
    sys.exit(0 if good else 1)
