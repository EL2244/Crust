"""The conditions (R1) to (R7) of proofs/glaze-centred.md and the key check on the eight rows of proofs/glaze-block-keys.md, Table 4.

Run: python3 block_keys_rows.py   (about four minutes on four cores)
The programs are those of glaze_centred_rows.py. The chance that a key fails its check is a union bound with every rest at the largest variance, by
splitting, and on plain rows again by the importance sampling of glaze_key_check.py. The error of the centre is read twice: with the division by the
scale of a rest made last, and as a control for the crate's programs at the scale 2^18 lcm. Other controls: a level lower by 0.05 breaks the budget,
a B lower by 3% lifts the union bound on a failed key over 0.2, and first deviations lower by 1% miss the least omega sigma_1.
The choice of omega meets the smoothing bound, so no row tests it.
"""
from math import comb, log2, pi
from multiprocessing import Pool

import glaze_centred_rows as G
from _block_keys import KEYS
from _block_keys_model import *

LN2, DRAWS = log(2), 2.0 ** -71.5


def rests(line):
    """The largest variances of a rest on the two parts, and the number of rests of this size."""
    r, key = line.row, KEYS[line.row.t, line.row.n]
    if r.signers == r.t:
        return [max(v for v, _ in key.kinds(x / 1000)) for x in r.widths], sum(c for _, c in key.kinds(1))
    return [max(key.all_sign(x / 1000)[1]) for x in r.widths], r.n


def check(line):
    var, count = rests(line)
    chance, error = Check(line, var).fails(np.array([0.97 ** 2, 1]) * line.row.big_b ** 2, 1e-4 / count, 6)
    again = [count * x for x in kc.weighed(line.row, var[1])] if not line.dev0 else None
    return count * chance, count * error[1], again


if __name__ == "__main__":
    widths = sorted({v for line in ROWS for v in variances(line)[0]})
    with Pool(4) as pool:
        checks, tests = pool.map_async(check, ROWS, 1), pool.map_async(G.test, [x.row for x in ROWS], 1)
        d = dict(zip(widths, pool.map(G.divergence, [(v, 0) for v in widths], 1)))
        checks, tests = checks.get(), tests.get()
    print("row | T of N, signers | variance of a rest; rests | m0; b | Qa(Z-1); at a level lower by 0.05 | log2 total past 11 | sigma_1; sigma_2; third | omega^2"
          " | log2 eta_1; eta_2; control, at the full scale | n_0 | log2 honest failure | Lambda_s | loss, bits | (R1) to (R7)")
    ok, side = True, []
    for no, (line, x, (fails, error, again)) in enumerate(zip(ROWS, tests, checks), start=1):
        r, (v, shape), (var, count) = line.row, variances(line), rests(line)
        s, omega, env, (n1, n2) = [sqrt(y) for y in v], sqrt(r.omega2), G.S[len(v)], r.sizes
        n0 = sum(256 * k * d[y] for k, y in zip(shape, v)) + (len(v) - 1) * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s[0], s[1], omega, r.b / 10000), n0
        (_, e1, e2, *_), full = env["errors"](r, scale=1), env["errors"](r, scale=2 ** 18 * gr.lcm(*range(1, r.m + 1)))[2]
        each, h, y = env["asked_price"]([r]), r.honest[-1], G.relation(r)
        asked = h * 2.0 ** 72 * max(each, 2.0 ** -80.8) + comb(h, 2) * 2.0 ** 72 * n1 * 2.0 ** -105.1 + DRAWS
        loss = (x["z"] + 2.0 ** 64 * 3 * h * 2.0 ** -77 + asked + 2.0 ** -14) / LN2 + G.Z["bits_ripple"] + 192 / 2 ** 14
        lattice = s[0] / s[1] * sqrt((log(2 * (n1 + n2)) + 176 * LN2) / pi)
        c2, p2 = G.L["layout"](2 * G.L["SLOTS"], r.chain)
        holds = (r.b <= 1570 and r.derived[2] < 2 ** 16 and y["cut"] <= 0.97 and y["score"] <= 0.14 and y["pad"] <= 0.04,
                 x["z"] <= 0.25 < 0.28 < x["lower"] and x["curve"] > 0 and x["density"] <= 2.36 and x["f1"] <= 8 and x["f3"] <= 12,
                 x["wrap"] <= -212 and x["rounding"] <= -419 and x["deep"] <= -240 and x["clear"],
                 s[1] <= s[-1] <= s[0] <= 5.59 * s[1] and lattice < env["width3"],
                 e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 < full and n0 <= 2.0 ** -81.4 and each <= 2.0 ** -80.8 and asked <= (0.021 if r.n == 25 else 0.016),
                 y["whole"] <= -185, c2 <= G.L["CAPS"][0] and len(p2) <= G.L["CAPS"][1] and max(G.L["row_sums"](c2, p2)) <= G.L["CAPS"][2])
        agree = again is None or abs(again[0] - fails[1]) < 3 * hypot(again[1], error)
        ok = ok and all(holds) and loss + 0.002 < 0.46 and fails[1] + 3 * error <= 0.02 and fails[0] > 0.2 and agree
        print("%d | %d of %d, %d | %.3f; %s | %d; %d | %.3f; %.2f | %.0f | %s | %.3f | %.1f; %.1f; %.1f | %.1f | %.1f | %.4f | %.3f | %s"
              % (no, r.t, r.n, r.signers, var[1], f"{count:,}", r.derived[0], r.derived[2], ceil(1000 * x["z"]) / 1000, x["lower"], ceil(x["wrap"]),
                 "; ".join("%.0f" % z for z in s), r.omega2, log2(e1), log2(e2), log2(full), log2(n0), y["whole"], asked, loss, "".join("+" if z else "-" for z in holds)))
        side.append("%d | %.4f +- %.4f | %s | %.1f | %.3f | %.2f, %.2f | %.0f | %.2f; %.0f | %.2f | %.4f, %.4f, %.4f | %d, %d"
                    % (no, fails[1], error, "%.4f +- %.4f" % tuple(again) if again else "not run", min(fails[0], 99), x["density"], x["f1"], x["f3"], x["rounding"],
                       s[0] / s[1], omega * s[0], log2(each), y["pad"], y["cut"], y["score"], c2, len(p2)))
    print("row | union bound on a failed key, by splitting | by importance sampling | control, at 0.97 B | density | log2 of the ratios for f_1 and f_3"
          " | log2 rounding | sigma_1/sigma_2; omega sigma_1 | log2 price of an attempt | pad, cut, m0 r n1 over P | two layouts")
    print("\n".join(side))
    least, lower = (min(sqrt(r.omega2 * r.draw_variances[0]) for r in (x.row._replace(dev1=x.row.dev1 * k // 100) for x in ROWS[:4])) for k in (100, 99))
    smooth = sqrt(32) * ROWS[0].row.fmt.smooth
    ok = ok and 6070 <= least < 6071 and lower < 6070 and round(smooth) == 5323
    print("least omega sigma_1 on rows 1 to 4: %.1f, against the %.1f that smoothing asks; control, at first deviations lower by 1%%: %.1f" % (least, smooth, lower))
    print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
