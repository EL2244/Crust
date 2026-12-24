#!/usr/bin/env python3
"""The conditions (R1) to (R7) of proofs/glaze-centred.md, section 4, on the 28 centred rows and on row 122.
Run: python3 glaze_centred_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; some minutes on four cores)

The rows are read from specs/glaze-centred.md. The programs are those behind Glaze's own tables, loaded from glaze_z.py,
glaze_argument.py, glaze_samplers.py, glaze_layout.py, glaze_key.py and rime/sampler.py. Two counts change with the third width, as
Lemma N4 says: Gamma takes three truncations of cot(pi/512) units, and w takes a third term. Controls must fail for the
budget, the ratio of a heavy draw, the density, the total past 11 nats, eta_2, the sampler, (R6) and (R7).
"""
import ast
import contextlib
import importlib.util
import io
import math
import os
import re
import sys
from fractions import Fraction
from multiprocessing import Pool

import mpmath
import numpy as np

import _glaze_rows as gr

HERE = os.path.dirname(os.path.abspath(__file__))
LN2, lg = math.log(2), math.log2


def load(name, upto=None, edits=()):
    """The names of a script: all up to a mark, or with no mark its imports, functions and plain assignments."""
    text = open(os.path.join(HERE, name)).read()
    for old, new in edits:
        assert text.count(old) == 1, old
        text = text.replace(old, new)
    env = {"__name__": name, "__file__": os.path.join(HERE, name)}
    nodes = ast.parse(text[:text.index(upto)] if upto else text).body
    kept = (ast.Import, ast.ImportFrom, ast.FunctionDef, ast.ClassDef, ast.Assign)
    with contextlib.redirect_stdout(io.StringIO()):
        for node in nodes:
            if upto or isinstance(node, kept):
                try:
                    exec(compile(ast.Module([node], []), name, "exec"), env)
                except NameError:  # a value that only a skipped loop makes; a later use would fail aloud
                    assert not upto
    return env


def rows():
    out, key = {}, None
    for line in open(os.path.join(HERE, "..", "..", "..", "specs", "glaze-centred.md")):
        c = [x.strip() for x in line.split("|")[1:-1]]
        if len(c) >= 11 and c[0].isdigit() and " of " in c[2]:
            key = re.findall(r"[\d.]+", c[1]) or key
            t, n = map(int, c[2].split(" of "))
            v = [int(x.replace(",", "")) for x in c[3:]]
            s, bits, d1, d2, d0, b, level, chain = (v[0], 11, *v[1:7]) if int(c[0]) < 100 else (*v[:4], v[3], *v[4:7])
            fmt, widths = gr.F65 if key[0] == "65" else gr.F87, tuple(round(1000 * float(x)) for x in key[1:])
            out[int(c[0])] = gr.Row(fmt, widths, t, n, s, d1, d2, b, level, chain, bits), d0
    return out


ALL = rows()
assert len(ALL) == 50 and [ALL[n][0] for n in range(101, 123) if ALL[n][0].bits == 10] == gr.table_3()
assert all(r in gr.TABLE_3B for n, (r, _) in ALL.items() if n > 100 and r.bits == 11 and n != 122)
MINE = {n: x for n, x in ALL.items() if n < 100 or n == 122}
third = lambda r, d0: Fraction(12 * d0 ** 2 - r.signers * ((gr.Q - 1) >> r.bits) ** 2, 12 * r.signers) - 256
spec = importlib.util.spec_from_file_location("rime_sampler", os.path.join(HERE, "..", "rime", "sampler.py"))
rime = importlib.util.module_from_spec(spec)
sys.modules["rime_sampler"] = rime
spec.loader.exec_module(rime)
Z, A, L = load("glaze_z.py"), load("glaze_argument.py", 'print("\\n5. Table 3b'), load("glaze_layout.py")
MARK, COT = "worst = 0\nfor row in ROWS:", 1 / math.tan(math.pi / 512)
count = lambda g, w: load("glaze_samplers.py", MARK, (("db = 2.0 ** -87 /", "db = %r * 2.0 ** -96 /" % g), ("s1 * 32 * (", "s1 * %d * (" % w)))
S = {2: count(512, 32), 3: count(3 * COT, 48), "coarse": count(768, 48)}


def divergence(job):
    return float(rime.divergence(job[0].numerator, job[0].denominator, job[1])[0])


def test(r):
    """The figures of (R2) and (R3), and the budget at a level that is lower by 0.05."""
    b, lam, t, hs = r.big_b, r.level / 1000, r.signers, list(r.honest)
    lm = Z["log_mgf_real"](Z["GRID"], b)
    parts = [Z["budget"](r, lam, h, lm) for h in hs]
    z, cheaters = max(sum(x[:3]) for x in parts), t - hs[0]
    sd, v = Z["HIGH"][-1] * Z["BETA"] * b * 2.0 ** -15, hs[0] * (b * b + Z["R1"] ** 2)
    shift = 2 * 0.01 ** 2 / v
    return dict(z=z, lower=sum(Z["budget"](r, lam - 0.05, hs[0], lm)[:3]), wrap=max(x[3] for x in parts), deep=max(x[4] for x in parts),
                density=Z["posterior"](b), rounding=cheaters - 0.01 ** 2 / (2 * cheaters * sd * sd) / LN2,
                f1=(2 * math.sqrt(280 * LN2 * shift) + shift) / LN2, f3=-Z["third_part"](b, lam, r.chain, t),
                curve=Z["least_curvature"](math.sqrt(v)),
                clear=lam + Z["W"] - Z["P"] * Z["UNIT"] < -11 and 11 + r.chain * LN2 < lam + Z["P"] * Z["UNIT"])


def relation(r):
    m0, s, b = r.derived
    s, tau, h, p = s / 2 ** 64, r.fmt.tau, A["H"], A["P"]
    top, rest = h(A["K0_DIG"]) + (tau - 1) * h(A["p"]["kd"]), tau * h(A["p"]["kd"])
    slack = A["fail"](b / s, s, m0, A["wide"] * A["UNIT"])
    return dict(pad=(tau * top ** 2 + (256 - tau) * rest ** 2 + (2 * h(6)) ** 2 + 2 ** 32 + 6 * h(6)) / p,
                cut=(b * A["OP"] * A["NORM"] + 9 ** 6 * h(8) + h(6)) / p, score=m0 * A["HIGH"][-1] * (b * A["OP"] * A["NORM"] + h(6)) / 9 ** 6 / p,
                slack=slack, whole=float(mpmath.log(mpmath.mpf(2) ** slack + A["entry"] + A["norm"], 2)))


def program(job):
    text = io.StringIO()
    with contextlib.redirect_stdout(text):
        L["program"](*job)
    x = [int(v) for v in re.findall(r"\d+", text.getvalue())]
    return x[5] == x[6] and x[7] == x[8]


if __name__ == "__main__":
    widths = sorted({v for r, d0 in MINE.values() for v in (*r.draw_variances, third(r, d0))})
    chains = [(r.chain, L["far_of"](r.level / 10)) for r in (ALL[1][0], ALL[12][0])]
    far_row = gr.Row(gr.F65, gr.WIDE, 17, 25, 17, 135000, 25500, 1700, 6500, 24, 11)
    small_row = gr.Row(gr.F87, gr.NARROW, 5, 5, 5, 105000, 18500, 388, 856, 9, 11)
    with Pool(4) as pool:
        runs = pool.map_async(program, chains, 1)
        tests = pool.map_async(test, [r for r, _ in MINE.values()] + [small_row, far_row], 1)
        d = dict(zip(widths + ["control"], pool.map(divergence, [(v, 0) for v in widths] + [(widths[0], 2 ** 70)], 1)))
        runs, tests = runs.get(), tests.get()
    print("row | m0; b | Qa(Z-1) | log2 total past 11 | sigma_1; sigma_2; sigma_0,0 | omega^2 | log2 of eta_2 | n_0 | slack's part | loss, bits")
    side, ok, top = [], True, {}
    for (no, (r, d0)), x in zip(MINE.items(), tests):
        (v1, v2), v0, (n1, n2) = r.draw_variances, third(r, d0), r.sizes
        s1, s2, s0, omega, env = math.sqrt(v1), math.sqrt(v2), math.sqrt(v0), math.sqrt(r.omega2), S[3 if no < 100 else 2]
        n0 = n1 * d[v1] + (n2 - 256) * d[v2] + 256 * d[v0] + (2 if no < 100 else 1) * 2.0 ** -118.1
        for e in S.values():
            e["info"][r], e["n0"][r] = (s1, s2, omega, r.b / 10000), n0
        _, e1, e2, _, _, attempt, seen = env["price"](r, True)
        each, h, y = env["asked_price"]([r]), r.honest[-1], relation(r)
        asked = h * 2.0 ** 72 * max(each, 2.0 ** -80.8) + math.comb(h, 2) * 2.0 ** 72 * n1 * 2.0 ** -105.1 + 2.0 ** -73.9
        grid = 0.02 if r.widths == gr.NARROW and r.n > r.t else 0
        loss = x["z"] / LN2 + Z["bits_ripple"] + 2.0 ** 64 * 3 * h * 2.0 ** -77 / LN2 + asked / LN2 + 192 / 2 ** 14 + grid
        lattice = s1 / s2 * math.sqrt((math.log(2 * (n1 + n2)) + 176 * LN2) / math.pi)
        c2, p2 = L["layout"](2 * L["SLOTS"], r.chain)
        holds = (r.b <= 1570 and r.derived[2] < 2 ** 16 and y["cut"] <= 0.97 and max(y["pad"], y["score"]) <= 0.14 and y["pad"] <= 0.04,
                 x["z"] <= 0.28 < x["lower"] and x["curve"] > 0 and x["density"] <= 2.4 and max(x["f1"], x["f3"]) <= 12,
                 x["wrap"] <= (-192 if no == 12 else -212) and x["rounding"] <= -350 and x["deep"] <= -240 and x["clear"],
                 s2 <= s0 <= s1 <= 6.2 * s2 and lattice < env["width3"] and omega * s1 >= math.sqrt(32) * r.fmt.smooth - 1e-6,
                 e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.4 and asked <= (0.021 if r.n == 25 else 0.016),
                 y["whole"] <= -165, c2 <= L["CAPS"][0] and len(p2) <= L["CAPS"][1] and max(L["row_sums"](c2, p2)) <= L["CAPS"][2])
        ok = ok and all(holds) and loss < 0.46
        print("%d | %d; %d | %.3f | %.0f | %.0f; %.0f; %.0f | %.3f | %.2f | %.2f | %.0f | %.3f"
              % (no, r.derived[0], r.derived[2], math.ceil(1000 * x["z"]) / 1000, math.ceil(x["wrap"]), s1, s2, s0, r.omega2, lg(e2), lg(n0), math.ceil(y["slack"]), loss))
        side.append("%d | %s | %.3f | %.2f, %.2f | %.0f | %.2f | %.2f | %.2f | %.4f | %.4f, %.4f, %.4f | %.1f | %d, %d | %.2f"
                    % (no, "".join("+" if v else "-" for v in holds), x["density"], x["f1"], x["f3"], x["rounding"], s1 / s2, lg(e1), lg(each), asked,
                       y["pad"], y["cut"], y["score"], y["whole"], c2, len(p2), x["lower"]))
    print("row | (R1) to (R7) | density | log2 of the ratios for f_1 and f_3 | log2 rounding | sigma_1/sigma_2 | log2 eta_1 | price of an attempt at the"
          " bounds of Table 9 | Lambda_s | pad, cut, m0 r n1 over P | log2 honest failure | two layouts | control, level less 0.05")
    print("\n".join(side))
    print("the engine's program at chains 11 and 23 gives E and the MACs on all pairs (K, J), and its redraws keep every opening:", runs)
    one, x, y = ALL[1][0], tests[-1], relation(far_row)
    coarse, (c27, p27) = S["coarse"]["errors"](one)[2], L["layout"](2 * L["SLOTS"], 27)
    print("three truncations cost %.1f units against 512; control, 256 units each: eta_2 = 2^%.2f on row 1" % (3 * COT, lg(coarse)))
    print("control, B = 0.170 at 17 of 25: total past 11 2^%.0f, honest failure 2^%.0f; a spoiled sampler 2^%.1f; chain 27: %d pairs against %d"
          % (x["wrap"], y["whole"], lg(d["control"]), len(p27), L["CAPS"][1]))
    key = load("glaze_key.py")
    pieces = [key["sampler"]([(Fraction(1), 17)], name, True)[1] for name in ("87 (1, 1)", "87 (1, 0.663)")]
    print("the 17 pieces of a key at 17 of 17 on ML-DSA-87 cost 2^%.1f or 2^%.1f, against the 2^-73.9 of Lemma 11" % tuple(pieces))
    ok = ok and max(pieces) <= -88
    print("the terms K < -40 have mass at most 2^%.0f; control, 5 of 5 on ML-DSA-87: the ratio for f_1 is 2^%.1f and the density %.3f"
          % (math.ceil(max(t["deep"] for t in tests[:-2])), tests[-2]["f1"], tests[-2]["density"]))
    seen = tests[-2]["f1"] > 12 and tests[-2]["density"] > 2.4 and coarse > 2.0 ** -44 and x["wrap"] > -192 and y["whole"] > -165 and d["control"] > 2.0 ** -92 and len(p27) > L["CAPS"][1]
    print("all conditions and controls hold" if ok and seen and all(runs) else "A CONDITION OR A CONTROL FAILS")
