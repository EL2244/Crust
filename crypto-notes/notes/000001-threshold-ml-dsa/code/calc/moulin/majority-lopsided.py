"""Constants of proofs/moulin-majority-lopsided.md: majority, packed and helped Moulin on the lopsided key.

Run, from code/calc/moulin: python3 majority-lopsided.py
Parts 1 to 4 test each numeric condition of the proof and print pass or FAIL. Part 5 alters one constant at a time and
names the conditions that fail. Part 6 counts bytes. Logarithms are to base 2. Thin margins are computed with 90 digits.
"""
import copy
import sys
from decimal import Decimal as D
from math import comb, e, erfc, exp, log2, sqrt

import _majority_model as model
import proof_bounds as pb
from _moulin import SETS, dither_width, test_rate
from proof_bounds import CELL, J, OMEGA, P, U, VAR, q

BASE = dict(g=(4, 20), lift=(245760, 49152), cap0=205062, cap1=2441406250, capc=1250, lo=1101273326709, hi=11154463868027,
            d1=(20, 715 * 2**44), d2=(19, 925 * 2**41), top=(15, 3), wide=13, rows=21)
LP, LQ = log2(P), log2(q)


def conditions(c, out=print):
    ok = True

    def chk(name, cond, val):
        nonlocal ok
        ok &= bool(cond)
        out(("  pass " if cond else "  FAIL ") + name + ": " + val)

    (g1, g2), (r1, r2), th = c["g"], c["top"], 1 - D(1) / P
    out("1. The parameter set")
    chk("lifts", all(2 * g * q * l + 1 == P for g, l in zip(c["g"], c["lift"])) and g2 % g1 == 0, f"g2/g1 = {g2 / g1:.0f}")
    chk("dithers are those of the set small", (c["d1"], c["d2"]) == SETS["small"]["dither"], f"{c['d1'][0] + 1} and {c['d2'][0] + 1} draws")
    tmax, tcap = D(c["lo"] - 4 * J) / U, D(OMEGA - c["hi"]) / U
    B = min(tmax / 9, tcap / D("16.8"))
    shift = 4 * g1 * g1 * (49 * c["cap0"] + 2 * (D(c["capc"]) * c["cap1"]).sqrt())
    chk("shift", shift <= th * th * B * B * VAR, f"needs {(shift / VAR).sqrt() / th:.10f}, B = {B:.10f}")
    chk("range of the rejection theorem", B <= D("0.06273"), f"B = {B:.5f}")
    chk("scale of theta", tcap + B * B < D("1.07") and B * B < tmax, f"theta_cap = {tcap:.5f}, theta_max = {tmax:.5f}")
    _, _, cE = pb.noise(pb.TH)
    geo, f = 1 / (1 - (-1 / D(U)).exp()), lambda j: (-D(j) / U).exp()
    pinf, pmax = cE * f(c["lo"]) * geo, cE * (f(c["lo"]) - f(c["hi"])) * geo
    chk("public chance", pmax < D("0.666") and pmax * (9 * B).exp() < D("0.979") and pinf < D("0.686"),
        f"p0 <= {pmax:.4f}, p0 e^9B <= {pmax * (9 * B).exp():.4f}, p_inf = {pinf:.4f}; hidden verdict {-log2(1 - pmax):.3f} bits")
    chk("window", c["lo"] - tcap * U + P > OMEGA + 4 * J and c["hi"] - c["lo"] >= 3 * CELL, f"{(c['hi'] - c['lo']) / CELL:.1f} cells")
    sr = []
    for (m, last), g in zip((c["d1"], c["d2"]), c["g"]):
        rest = (pb.chain(pb.weights(m) + [last], 13.2)[0] / P) ** 2 - VAR / (640 * g * g)
        sr.append(sqrt(rest) if rest > 0 else 1e-9)
    dual = pb.dual_mean(*sr)
    chk("smoothing", dual < -441, f"sigma_r = {sr[0]:.0f}, {sr[1]:.0f}; mean of the dual sum 2^{dual:.0f}")

    out("2. The range of keys")
    most = 1280 * r1 * r1 + (g2 // g1) ** 2 * 1536 * r2 * r2
    chk("first sum of the key test", most < P, f"at most {most:,}")
    chk("second sum, once the first bit is 1", 127 * c["cap0"] ** 2 < 2 * P, f"{63.5 * c['cap0'] ** 2 / P:.3f} P; with no first bit {63.5 * most**2 / P:.2f} P")
    m = 1280 * r1 // 2 + 1
    chk("public vector", 1280 * r1 * (q - 1) // 2 + r2 < m * q and (2**20 + m) * q < P, f"m = {m:,}, P/q = {P // q:,}")
    chk("a row of Tie wraps at most once", 2 * 128 * r1 * 1280 < P, f"{128 * r1 * 1280:,}")
    pre = 1280 * log2(2 * r1 + 1) + 1536 * log2((2 * r2 + 1) / q)
    chk("no preimage of a uniform t", pre < -24000, f"2^{pre:.0f}")
    sW, vg = pb.chain(pb.weights(c["wide"]), 13.2)[0], (256**2 - 1) / 12

    def rate(a):
        phi = a * (a - 1) / (2 * sW * sW)
        return (phi * c["cap0"] * (1 + 21 * (vg + 320) / (1 - 2 * phi * vg * c["cap0"])) + 2.0**-90) / (a * (a - 1))

    worst = max(rate(a) for a in (2, 2**4, 2**8, 2**12, 2**16))
    chk("rate of the conversion", 0 < worst < 2**-40.1, f"2^{log2(abs(worst)):.3f}")
    top = 2.0**32 / (2 * sW * sW) * 21 * 128**2 * 1280 * c["cap0"]
    hoeff = 1 + 12 * LP - 180 - 2 * top * log2(e)
    chk("weights concentrate", hoeff > 301, f"values up to e^{top:.1f}, exponent 2^{hoeff:.0f}, union over 2^{512 + 1280 * log2(2 * r1 + 1):.0f}")
    tie, union = 1 + 12 * LP - 2 * (7 * c["rows"] + 1), 512 + (1280 + 2 * c["rows"]) * LQ
    chk("Tie", 7 * c["rows"] >= 147 and tie > 231.5 and union < 2**15, f"2^-{7 * c['rows']} on fresh weights; exponent 2^{tie:.1f}, union over 2^{union:.0f}")

    out("3. Counts of key generation")
    signs = 5 * 1280 + 4 * 1536
    sources, masks, kept = signs + 30984, 6151 - 5632, 10147 - 5632
    products = sources + 44305 - 30984 - 2 * 5632
    k1, k2 = model.folds(products)
    opened = [sources, 4352 + 128 + 132, 1 + 126, 60, 30, 12, 6, 6, 2, 84, 40, 20, 8, 2]
    chk("counts", (signs, sources, masks, kept, products) == (12544, 43528, 519, 4515, 45585) and sum(opened) == sources + masks + 4482 + 8,
        f"signs {signs:,}, sources {sources:,}, masks {masks}, outputs {kept:,}, M = {products:,}, folds {k1} and {k2}, for the check {16 * (2 + k1 + k2):,}")
    degree = sources + masks + 16 * (2 + k1 + k2) + kept + 2944 + 88 + sum(opened) + 2 * (k1 + k2)
    chk("degrees of the check", degree < 2**17, f"{degree:,} over P^8, with helped Moulin's values")
    squares = max([32 * 62716] + [k * model.packed_sizes(k, 32)[4] for k in {model.per(256, model.per(256, x)) for x in range(2, 65)}])
    chk("a batch has the squares and chains of majority-findings.py", squares == 2125260 and (c["d1"], c["d2"]) == SETS["small"]["dither"] and squares / P + 2.0**-73 < 2**-22.88,
        f"{squares:,} squares, 2^{log2(squares / P + 2.0**-73):.4f}")

    out("4. The bound")
    small = (8450 * 2.0**64 + 2816 * 2.0**69 + 1301) * 2.0**-400
    chk("terms inside 2^-254", small < 2.0**-300 and (259 + 64 - 6100) / 2 < -2800, f"samplers 2^{log2(small):.1f}, reprogramming 2^{(259 + 64 - 6100) / 2:.0f}")
    a, smp = 2**16, exp(2.0**64 * 2**-76.4 + 2.0**64 * 2**-89.29)
    outer = smp * exp((a - 1) * 2**-40.1)
    factor, add = outer * 1.036 * 2 ** (254 / a), outer * (2.0**-135 + 2.0**-200) ** (1 - 1 / a)
    chk("factor and added term", factor < 1.04 and add + factor * 2.0 ** (-254 * 511 / 512) < 2**-134.9, f"{factor:.4f}, 2^{log2(add):.3f}; samplers {smp:.5f}")
    out("       1.04 Y^(511/512) + 2^-134.9 at Y = 2^-64, 2^-100, 2^-128, 2^-160: "
        + ", ".join(f"2^{log2(1.04 * 2.0 ** (-y * 511 / 512) + 2**-134.9):.2f}" for y in (64, 100, 128, 160)))
    run = 2.0 ** (22.1 - 8 * LP) + 2.0**-338 + 2.0**-349 + 2.0**-690
    chk("a run, at a fixed corrupt set", run < 2.0**-329, f"2^{log2(run):.2f}")
    macs = 32 * (129 * 2.0 ** (-8 * LQ) + 2.0 ** (-4 * LP))
    chk("four rounds, a batch of 32", macs < 2.0**-169, f"2^{log2(macs):.2f}")
    return ok


good = conditions(BASE)
print("5. Altered constants")
for name, key, value in (("cap0", "cap0", 205200), ("cap1", "cap1", 2450000000), ("window low", "lo", BASE["lo"] - 10**8),
                         ("window high", "hi", BASE["hi"] + 10**9), ("scale", "g", (5, 20)), ("dither", "d2", (19, 700 * 2**41)),
                         ("range", "top", (1600, 3)), ("wide masks", "wide", 12), ("rows of Tie", "rows", 20)):
    c, lines = copy.deepcopy(BASE), []
    c[key] = value
    seen = not conditions(c, lines.append)
    good &= seen
    print(("  seen   " if seen else "  MISSED ") + name + ": " + "; ".join(l[7:].split(":")[0] for l in lines if l.startswith("  FAIL")))

print("6. Rates, bytes and the smaller check")
off = 12 * (25 - 16) * 49 * 1280 * 77.5 / U
spread = 12 * (25 - 16) * 2 * sqrt(49 * 48 / 255 * 127 * 1280) * 77.5 / U
print(f"  a lopsided key under the scales (5, 20): the exponent is off by {off:.2e} = 2^{log2(off):.1f}, with a deviation of 2^{log2(spread):.1f} over challenges")
fits = lambda name: (1 - erfc((2**19 - 196.5) / sqrt(VAR / (2 * SETS[name]["g"][0]) ** 2 + 2 * dither_width(name)[0] ** 2) / sqrt(2))) ** 1280
p = model.STANDARD * test_rate("wide 32") * fits("wide 32") / (test_rate("small") * fits("small"))
print(f"  the test accepts {test_rate('wide 32'):.4f} against {test_rate('small'):.4f}; an attempt signs with {p:.3f} against {model.STANDARD:.3f}, void attempts counted")
p = round(p, 3)
for t, n in ((3, 5), (17, 25), (86, 128)):
    f = (t - 1) // 2
    later = lambda pack, x: model.later(model.Run(t, n, f, n, 32, pack=pack).sent[0], model.six_rounds(f, t, 1), x) / 1e3
    print(f"  majority, {t} of {n}: later {later(False, p):,.0f} kB (standard {later(False, model.STANDARD):,.0f}), packed {later(True, p):,.0f} ({later(True, model.STANDARD):,.0f});"
          f" key generation {model.key_generation(f, n, False) / 1e3:,.0f} kB ({model.key_generation(f, n) / 1e3:,.0f})")
sets = lambda m, f: sum(comb(m, j) for j in range(f + 1))
for t, n, f in ((2, 3, 1), (3, 5, 2), (5, 9, 4), (9, 25, 8), (13, 25, 12), (34, 100, 33)):
    cell = lambda run, x: ((run.sent[0] / 32 + model.four_rounds(t, 1)) / x / 1e3, max(run.sent) / (32 * x) / 1e3)
    full = model.Run(t, n, f, n, 32, helped=True)
    model.E = 4
    half = model.Run(t, n, f, n, 32, helped=True)
    model.E = 8
    check, tags = log2(sets(n, f)) + 22.1 - 4 * LP, log2(sets(n, f) * 2.0**-162 + 2.0**-174)
    print(f"  helped, {t} of {n}, f = {f}: signer, helper {cell(full, p)[0]:,.0f}, {cell(full, p)[1]:,.0f} kB (standard {cell(full, model.STANDARD)[0]:,.0f}, {cell(full, model.STANDARD)[1]:,.0f});"
          f" half the degree and no layer save {100 * (1 - cell(half, p)[1] / cell(full, p)[1]):.1f}%;"
          f" its check 2^{check:.1f} and tag test 2^{tags:.1f} a run under adaptive corruption")
print(f"  half the degree, fixed corrupt set: 2^{22.1 - 4 * LP:.1f} a run, 2^{64 + 22.1 - 4 * LP:.1f} at 2^64 runs")
sys.exit(0 if good else 1)
