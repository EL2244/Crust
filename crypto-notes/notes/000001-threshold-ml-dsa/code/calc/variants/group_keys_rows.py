"""The conditions (R1) to (R7) of proofs/glaze-centred.md and the key check on the rows of proofs/glaze-group-keys.md, Table 4.

Run: python3 group_keys_rows.py   (about eight minutes on four cores)
The programs are those of glaze_centred_rows.py, with the error of the centre read at the scale D = lcm(1, ..., m) of a rest. The chance that a key fails
its check is a union bound over its rests, by splitting. Controls: a level lower by 0.05 breaks the budget, a B lower by 3% lifts the union bound over 0.1,
and the scale 2^18 D breaks the bound on the centre.
"""
from math import comb, log2, pi
from multiprocessing import Pool

import glaze_centred_rows as G
from _group_keys import KEYS
from _group_keys_rows import *

LN2 = log(2)


def rests(entry):
    r = entry.line.row
    return KEYS[r.t, r.n, entry.h].variance(r.signers), r.signers * (entry.listed or comb(r.n, r.signers))


def check(entry):
    var, count = rests(entry)
    chance, error = Check(entry.line, [var, var]).fails(np.array([0.97 ** 2, 1]) * entry.line.row.big_b ** 2, 1e-4 / count, 6)
    return count * chance, count * error[1]


def top(line):
    """log2 of the largest entry of a scaled rest that can pass the key check, as in Lemma N6 (c)."""
    return log2(sqrt(max(variances(line)[0])) * line.row.scale * line.row.big_b / sqrt(line.row.fmt.tau))


if __name__ == "__main__":
    widths = sorted({v for x in ROWS for v in variances(x.line)[0]})
    with Pool(4) as pool:
        checks, tests = pool.map_async(check, ROWS, 1), pool.map_async(G.test, [x.line.row for x in ROWS], 1)
        d = dict(zip(widths, pool.map(G.divergence, [(v, 0) for v in widths], 1)))
        checks, tests = checks.get(), tests.get()
    print("row | format, T of N, h, signers | variance of a rest; rests | m0; b; block | Qa(Z-1); at a level lower by 0.05 | log2 total past 11 | sigma_1; sigma_2; third"
          " | omega^2 | log2 eta_1; eta_2; control | n_0 | log2 honest failure | Lambda_s | loss, bits | (R1) to (R7)")
    ok, side = True, []
    for no, (entry, x, (fails, error)) in enumerate(zip(ROWS, tests, checks), start=1):
        line = entry.line
        r, (v, shape), (var, count) = line.row, variances(line), rests(entry)
        s, omega, env, (n1, n2) = [sqrt(y) for y in v], sqrt(r.omega2), G.S[len(v)], r.sizes
        n0 = sum(256 * k * d[y] for k, y in zip(shape, v)) + (len(v) - 1) * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s[0], s[1], omega, r.b / 10000), n0
        (_, e1, e2, *_), full = env["errors"](r, scale=r.scale), env["errors"](r, scale=2 ** 18 * r.scale)[2]
        each, h, y = env["asked_price"]([r]), r.honest[-1], G.relation(r)
        each += (env["shifts"](0, max(e2, 2.0 ** -44))[1] - env["shifts"](0, 2.0 ** -44)[1]) / (1 - env["AGAIN"][r.fmt.name])      # the row's own eta_2, where it passes 2^-44
        asked = h * 2.0 ** 72 * max(each, 2.0 ** -80.8) + comb(h, 2) * 2.0 ** 72 * n1 * 2.0 ** -105.1 + 2.0 ** (-71.5 if r.n < 30 else -67.5)
        loss = (x["z"] + 2.0 ** 64 * 3 * h * 2.0 ** -77 + asked + 2.0 ** -14) / LN2 + G.Z["bits_ripple"] + 192 / 2 ** 14
        lattice = s[0] / s[1] * sqrt((log(2 * (n1 + n2)) + 176 * LN2) / pi)
        c2, p2 = G.L["layout"](2 * G.L["SLOTS"], r.chain)
        rest = e1 <= 2.0 ** -65 and 2.0 ** -44 < full and n0 <= 2.0 ** -81.4 and asked <= {19: 0.016, 25: 0.021, 34: 0.063}[r.n]
        holds = (r.b <= 1570 and r.derived[2] < 2 ** 16 and y["cut"] <= 0.97 and y["score"] <= 0.14 and y["pad"] <= 0.04,
                 x["z"] <= 0.25 < 0.28 < x["lower"] and x["curve"] > 0 and x["density"] <= 2.4 and max(x["f1"], x["f3"]) <= 12,
                 x["wrap"] <= -212 and x["rounding"] <= -350 and x["deep"] <= -240 and x["clear"],
                 s[1] <= s[-1] <= s[0] <= 5.59 * s[1] and lattice < env["width3"],
                 e2 <= 2.0 ** -44 and each <= 2.0 ** -80.8 and rest,
                 y["whole"] <= -165, c2 <= G.L["CAPS"][0] and len(p2) <= G.L["CAPS"][1] and max(G.L["row_sums"](c2, p2)) <= G.L["CAPS"][2])
        ok = ok and (all(holds) or r.n > 30 and rest and all(holds[:4] + holds[5:])) and loss + 0.002 < (0.45 if r.n < 30 else 0.51) and (r.n > 30 or r.omega2 <= 0.081 and top(line) < 20.2) and fails[1] + 3 * error <= 0.02 and fails[0] > 0.1
        print("%d | %s, %d of %d, %d, %d | %.3f; %s | %d; %d; %d | %.3f; %.2f | %.0f | %s | %.3f | %.1f; %.1f; %.1f | %.1f | %.1f | %.4f | %.3f | %s"
              % (no, r.fmt.name, r.t, r.n, entry.h, r.signers, var, f"{count:,}", r.derived[0], r.derived[2], price(line)[4], ceil(1000 * x["z"]) / 1000, x["lower"],
                 ceil(x["wrap"]), "; ".join("%.0f" % z for z in s), r.omega2, log2(e1), log2(e2), log2(full), log2(n0), y["whole"], asked, loss,
                 "".join("+" if z else "-" for z in holds)))
        side.append("%d | %.4f +- %.4f | %.1f | %.3f | %.2f, %.2f | %.0f | %.2f; %.0f | %.2f | %.4f, %.4f, %.4f | %d, %d | %.1f"
                    % (no, fails[1], error, min(fails[0], 99), x["density"], x["f1"], x["f3"], x["rounding"], s[0] / s[1], omega * s[0], log2(each), y["pad"],
                       y["cut"], y["score"], c2, len(p2), top(line)))
    print("row | union bound on a failed key | control, at 0.97 B | density | log2 of the ratios for f_1 and f_3 | log2 rounding | sigma_1/sigma_2; omega sigma_1"
          " | log2 price of an attempt | pad, cut, m0 r n1 over P | two layouts | log2 of a passing entry")
    print("\n".join(side))
    print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
