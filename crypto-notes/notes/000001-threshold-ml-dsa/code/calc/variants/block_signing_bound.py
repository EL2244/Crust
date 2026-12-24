"""Conditions and figures of Theorem A' (the signing layer on lines) in proofs/block-sessions.md, section 5.

Run: python3 block_signing_bound.py
It tests each parameter set against the premises of the rejection theorem on lines (lean/MoulinTracked/Statement/Rejection.lean) and the lemmas of
proofs/moulin-signing.md. As a control the same code returns the figures that this file prints for blocks of four. Then it alters one
constant at a time and names the checks that fail. Logarithms are to base 2.
"""
import copy
import importlib
import os
import sys
from decimal import Decimal as D, ROUND_CEILING, ROUND_HALF_EVEN
from math import exp, log2, sqrt

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "moulin"))
pb = importlib.import_module("proof_bounds")

q, P, J, OMEGA, CELL = pb.q, pb.P, pb.J, pb.OMEGA, pb.CELL
CAP0, CAP1, CAPC = 181888, 3184000000, 1250
TH18 = [35171180431874, 35157988778625, 35131605498088, 35078839144703, 34973308099424, 34762259299995, 34340268004762,
        33497135030854, 31817640115096, 28512002006738, 22302893581649, 14593915081228, 2585452528077]
TH35 = [35169901046125, 35155430008313, 35126487966962, 35068604158426, 34952838734651, 34721325432219, 34258439147933,
        33333787853718, 31493414357675, 27882808206866, 21184173587000, 12685793914977, 1985080093353]
V18, V35 = 477308375200, 435109509120
# rows of the rejection theorem: B_0, cap on coordinates, order, kappa_0..2, attempts, printed factor and exponent of the added term
ROWS = {"a": (D("0.0546"), 7841, 1680, (197, 54), (395, 65), (59, 188), 60, "1.040", 130),
        "b": (D("0.0546"), 7841, 672, (45, 55), (275, 67), (29, 192), 64, "1.216", 131),
        "c": (D("0.0627"), 9409, 1424, (305, 54), (459, 65), (119, 187), 60, "1.071", 128),
        "d": (D("0.0627"), 9409, 480, (217, 57), (185, 67), (57, 192), 64, "1.339", 130),
        "e": (D("0.0573"), 7841, 464, (391, 57), (111, 65), (29, 185), 60, "1.037", 128)}
SETS = {
    "first": dict(var=V18, G=165, g=(4, 16), B="0.041594", lo=1080660820728, hi=11192940545858, d=((20, 715 * 2**44), (19, 1091 * 2**41)), th=TH18, row="a", pmax="0.674", cert=(9182, 1193)),
    "second": dict(var=V18, G=165, g=(5, 20), B="0.051993", lo=1348691429588, hi=10692616742653, d=((20, 715 * 2**44), (19, 925 * 2**41)), th=TH18, row="a", pmax="0.608", cert=(9182, 1193)),
    "third": dict(var=V18, G=165, g=(6, 24), B="0.062391", lo=1616696263796, hi=10192341052131, d=((20, 658 * 2**44), (19, 754 * 2**41)), th=TH18, row="c", pmax="0.547", cert=(9716, 1050)),
    "35 directions": dict(var=V35, G=24, g=(5, 20), B="0.054455", lo=1288059903825, hi=10805795590743, d=((20, 506 * 2**45), (19, 505 * 2**43)), th=TH35, row="e", pmax="0.600", cert=(7127, 1391)),
}
RUNS = [[(8, 80), (12, 2), (11, 8), (12, 1), (7, 2)], [(8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)], [(8, 60), (7, 2), (4, 3), (10, 26), (4, 2)]]
BASE = dict(sets=SETS, runs=RUNS, own=(40, 22), lines=670400, attempts=238, blocks=52, open_rows=5)
near = lambda x: int(x.to_integral_value(ROUND_HALF_EVEN))
ceil = lambda x: int(x.to_integral_value(ROUND_CEILING))


def thresholds(var):
    u = D(6 * var)
    w = (-D(2**42) / u).exp()
    return [near(2**46 / (1 + (D(2**i * J) / u).exp())) for i in range(11)] + [near(2**46 * (w + w * w) / (1 + w + w * w)), near(2**46 * w * w / (1 + w + w * w))]


def figures(r, B=None):
    """All figures of one parameter set. With no B it takes the largest that the window allows, as the layer's own file does."""
    U, th = 6 * r["var"], 1 - D(1) / P
    pb.U = U
    err, h4, cE = pb.noise(r["th"])
    tmax, tcap = D(r["lo"] - 4 * J) / U, D(OMEGA - r["hi"]) / U
    B = D(B) if B else min(tmax / 9, tcap / D("16.8"))
    geo, f = 1 / (1 - (-1 / D(U)).exp()), lambda j: (-D(j) / U).exp()
    tab, sr, se, ln, tau, top, last = pb.table_excess(13.2), [], [], 0, 1e9, 0, True
    for (m, a), g in zip(r["d"], r["g"]):
        ws = pb.weights(m) + [a]
        w, l, t = pb.chain(ws, 13.2)
        rest = (w / P) ** 2 - float(th * th) * r["var"] / (4 * r["G"] * g * g)
        se.append(w / P); sr.append(sqrt(max(rest, 1e-9)))
        ln, tau, top = max(ln, l + len(ws) * tab), min(tau, t), max(top, 155 * sum(ws))
        last &= len(ws) <= 21 and a <= pb.weights(m + 1)[-1]
    return dict(U=U, B=B, tmax=tmax, tcap=tcap, err=err + h4 + 1.07 / P, cE=cE * U, pinf=cE * f(r["lo"]) * geo, pmax=cE * (f(r["lo"]) - f(r["hi"])) * geo,
                need=(4 * r["g"][0] ** 2 * (49 * CAP0 + 2 * (D(CAPC) * CAP1).sqrt()) / r["var"]).sqrt() / th, flat=2 * max(r["g"]) * 196 / th,
                se=se, sr=sr, ln=ln, tau=tau, top=top, last=last, dual=pb.dual_mean(*sr))


def caps(C, order, e, alpha=2**14, late=1.0):
    """Factor, power and added term of the theorem at the caps, for the map C x^(1 - 1/order) + e."""
    Qs, Qc, p = 2.0**60, 2.0**22 + 1, 1 - 1 / order
    F, k = exp(Qc * (alpha - 1) * 2**-43.5 + Qc * 2**-88.5), exp(Qs * 2**-87.4)
    floor = 2.0**-200 + k * (C * (2.0**(360 - 513) + late * (1 + 2**-178) * 2.0**-254) ** p + e)
    return F * (k * C * late ** p) ** (1 - 1 / alpha), p * (1 - 1 / alpha), log2(F * floor ** (1 - 1 / alpha))


def general(row, n, Q):
    _, _, a, k0, k1, k2, *_ = ROWS[row]
    up = lambda k: (1 + D(k[0]) / 2 ** k[1]).ln()
    return ((n * up(k0) + Q * up(k1)) / a).exp(), n * D(k2[0]) / 2 ** k2[1]


def run(c, out=print):
    ok = True

    def chk(name, cond, val):
        nonlocal ok
        ok &= bool(cond)
        out(("pass " if cond else "FAIL ") + name + ": " + val)

    sq = {sum(w * w * n for w, n in r) for r in c["runs"]}
    even = all(sum(w * n for w, n in r) % 2 == 0 and sum(n for _, n in r) == 93 for r in c["runs"]) and all(e % 2 == 0 for e in c["own"])
    var = c["lines"] * (c["own"][0] ** 2 + 4) * (c["own"][1] ** 2 + max(sq))
    chk("profile", len(sq) == 1 and even and var == 16 * V18 and 2816 * c["attempts"] <= c["lines"], f"squared weights {sorted(sq)}, variance {var / 16:.0f}, both sums even")
    for name, r in c["sets"].items():
        x, (B0, flat, *_), (g1, g2) = figures(r, r["B"]), ROWS[r["row"]], r["g"]
        B = x["B"]
        chk(name + ", lifts", (P - 1) % (2 * g1 * q) == 0 and (P - 1) % (2 * g2 * q) == 0 and g2 == 4 * g1, f"scales {r['g']}")
        chk(name + ", shift", B - D("0.000001") < x["need"] <= B <= B0, f"needs {x['need']:.7f}, B = {B}, B_0 = {B0}")
        chk(name + ", flat", x["flat"] <= flat, f"{2 * g2 * 196} against {flat}")
        rule = (ceil(54 * B * r["var"]) + 4 * J, OMEGA - ceil(D("100.8") * B * r["var"]))
        chk(name + ", window", 9 * B <= x["tmax"] and D("16.8") * B <= x["tcap"] and rule == (r["lo"], r["hi"]), f"theta_max = {x['tmax']:.6f}, theta_cap = {x['tcap']:.6f}, by the rule")
        chk(name + ", scale", x["tcap"] + B * B < D("1.07") and B * B < x["tmax"] <= x["tcap"], f"{x['tcap'] + B * B:.4f} against 1.07")
        chk(name + ", noise", r["th"] == thresholds(r["var"]) and x["err"] < 2**-41, f"{x['err']:.3g} against {2**-41:.3g}; U c_E = {x['cE']:.5f}")
        room = x["pmax"] * (9 * B).exp()
        chk(name + ", public chance", x["pmax"] < D(r["pmax"]) <= D("0.738") and room <= D("0.989") and x["pinf"] + D(2) ** -40 <= D("0.738"),
            f"p_max <= {x['pmax']:.5f}, room {room:.4f}, p_inf = {x['pinf']:.4f}, late game {-log2(1 - float(r['pmax'])):.3f} bits")
        chk(name + ", no wrap", r["lo"] - (OMEGA - r["hi"]) + P > OMEGA + 4 * J and OMEGA < P and r["hi"] - r["lo"] >= 3 * CELL, f"{(r['hi'] - r['lo']) / CELL:.1f} cells")
        chk(name + ", samplers", x["last"] and x["ln"] < 2**-98.9 and x["tau"] > 1.9258 and x["top"] < 2**18 * P, f"2^{log2(x['ln']):.2f}, inner width {x['tau']:.5f}, size 2^{log2(x['top'] / P):.2f} P")
        chk(name + ", smoothing", x["dual"] < -442 and min(x["sr"]) > 1000 and all(a > b for a, b in zip(x["sr"], r["cert"])),
            f"dithers {x['se'][0]:.0f}, {x['se'][1]:.0f}; rests {x['sr'][0]:.1f}, {x['sr'][1]:.1f}; mean of dual 2^{x['dual']:.1f}; 2^{pb.dual_mean(*r['cert']):.1f} at {r['cert']}")
    pair = 1 + 20 + 2 * log2(512 / q)
    chk("fresh points", 13 + 768 * pair < -5360 and 13 + 128 * c["open_rows"] * pair < -4465 and c["open_rows"] <= 5, f"plain 2^{13 + 768 * pair:.1f}, centred 2^{13 + 128 * c['open_rows'] * pair:.1f}")
    chk("blocks", c["attempts"] * 2 ** c["blocks"] <= 2**60 and c["attempts"] * 2 ** (c["blocks"] + 4) <= 2**64, f"2^{c['blocks']} blocks hold 2^{log2(c['attempts']) + c['blocks']:.2f} attempts")
    for row, (_, _, a, _, _, _, t, C, e) in ROWS.items():
        m = 240 if row == "e" else c["attempts"]
        f, add = general(row, D(2**t // m), D(2**t))
        chk(f"row {row}, numbers from the general form", f <= D(C) and add <= D(2) ** -e, f"order {a}, 2^{t} attempts: factor {f:.5f}, term 2^{log2(add):.3f}")
        if row != "e":
            k, p, fl = caps(float(C), a, 2.0**-e)
            out(f"      at the caps: {k:.4f} Core^{p:.6f} + 2^{fl:.3f}; 2^-128 becomes 2^{log2(k) - 128 * p:.3f} beside the term, 2^{log2(k * 2 ** (-128 * p) + 2**fl):.3f} with it")
    for row, want in (("a", (1.05, 0.9993, -129.9)), ("b", (1.23, 0.9984, -130.9)), ("c", (1.08, 0.9992, -127.9)), ("d", (1.35, 0.9978, -129.9))):
        k, p, fl = caps(float(ROWS[row][7]), ROWS[row][2], 2.0 ** -ROWS[row][8])
        chk(f"row {row}, printed form", k <= want[0] and p >= want[1] and fl <= want[2], f"{want[0]} Core^{want[1]} + 2^{want[2]}")
    for row, at, part in (("a", -127.5, 0.3), ("c", -126.8, 0.9)):
        k, p, fl = caps(float(ROWS[row][7]), ROWS[row][2], 2.0 ** -ROWS[row][8])
        whole = log2(k * 2 ** (-128 * p) + 2**fl)
        term = whole - log2(k) + 128 * p
        chk(f"row {row}, a core of 2^-128", at - 0.1 < whole <= at and round(term, 1) == part, f"2^{whole:.3f} against 2^{at}, with {term:.2f} bit from the added term")
    return ok


def control():
    """The figures of proofs/moulin-signing.md, from the same functions."""
    ok = True
    for name, B, pm, dual in (("small", "0.0522628", 0.607, -744), ("large", "0.0627158", 0.546, -455)):
        r = pb.BASE[name]
        x = figures(dict(var=pb.VAR, G=160, g=r["g"], lo=r["lo"], hi=r["hi"], d=(r["d1"], r["d2"]), th=pb.TH))
        good = f"{x['B']:.7f}" == B and pm - 0.001 < x["pmax"] < pm and dual - 1 < x["dual"] < dual and 2.5e-13 < x["err"] < 2.6e-13 and pb.TH == thresholds(pb.VAR)
        ok &= good
        print(("pass " if good else "FAIL ") + f"control, {name} set of blocks of four: B = {x['B']:.7f}, p_max <= {x['pmax']:.4f}, dual 2^{x['dual']:.1f}, error {x['err']:.3g}")
    k, p, fl = caps(1.0022, 512, 2.0**-139)
    good = 1.007 < k <= 1.008 and 0.99798 <= p < 0.99799 and -139 < fl <= -138.9
    print(("pass " if good else "FAIL ") + f"control, Theorem A at the caps: {k:.4f} Core^{p:.6f} + 2^{fl:.3f}")
    return ok and good


def plants():
    S = lambda c, n: c["sets"][n]
    edits = [("scales 5, 16", lambda c: S(c, "first").update(g=(5, 16))), ("scale 17", lambda c: S(c, "first").update(g=(4, 17))),
             ("the dither 1,810 at scale 16", lambda c: S(c, "first").update(d=S(c, "second")["d"])),
             ("a last weight above the chain", lambda c: S(c, "first").update(d=((20, 715 * 2**44), (18, 1091 * 2**41)))),
             ("the third set under the first row", lambda c: S(c, "third").update(row="a")),
             ("the window of blocks of four", lambda c: S(c, "second").update(lo=pb.BASE["small"]["lo"], hi=pb.BASE["small"]["hi"])),
             ("the window of the first set at the second", lambda c: S(c, "second").update(lo=S(c, "first")["lo"], hi=S(c, "first")["hi"])),
             ("the thresholds of blocks of four", lambda c: S(c, "second").update(th=pb.TH)),
             ("the noise ratio 24 at 18 directions", lambda c: S(c, "third").update(G=24)),
             ("a smaller B", lambda c: S(c, "third").update(B="0.062390")),
             ("an odd weight", lambda c: c.update(runs=[[(8, 80), (12, 2), (11, 8), (12, 1), (7, 1), (6, 1)]] + c["runs"][1:])),
             ("offsets that read two rows", lambda c: c.update(open_rows=4)), ("2^53 blocks", lambda c: c.update(blocks=53))]
    seen = 0
    for name, f in edits:
        c, lines = copy.deepcopy(BASE), []
        f(c)
        ok = run(c, lines.append)
        seen += not ok
        print(("seen   " if not ok else "MISSED ") + name + ": " + "; ".join(l[5:].split(":")[0] for l in lines if l.startswith("FAIL")))
    return seen == len(edits)


if __name__ == "__main__":
    good = [control(), run(BASE), plants()]
    sys.exit(0 if all(good) else 1)
