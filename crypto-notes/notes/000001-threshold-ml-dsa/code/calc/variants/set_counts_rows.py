"""The budget, the conditions (R1) to (R7) of proofs/glaze-centred.md, the key check and the prices on the rows of proofs/glaze-set-counts.md.

Run: python3 set_counts_rows.py   (about four minutes on two cores)
The programs are those of group_keys_rows.py. In the early form (A in the printed tables, B being the late form) the budget for Z is read at the attempts of one pool for each set. Controls: two lives of all
counts break the budget of the key, a level lower by 0.05 breaks that of Z, and a B lower by 3% lifts the union bound over 0.1.
The draws of the keys are counted as in parts 2 and 5 of group_keys_key.py, with the least-variance weights on large sets. Whole pools take the count of
_glaze_joined.py, which is tested on the pools of benchmarks/rows/glaze-engine.jsonl, and the bytes outside the pool are those of the model. Controls: a spoiled sampler,
and a chain that is one longer.
"""
import json
from math import log2, pi
from multiprocessing import Pool
from pathlib import Path

import _glaze_joined as joined
import glaze_centred_rows as G
import group_keys_key as gk
from _set_counts_rows import *

LN2 = log(2)
ENGINE = [json.loads(x) for x in (Path(__file__).resolve().parent / "../../../benchmarks/rows/glaze-engine.jsonl").read_text().splitlines()]
LINKS, SPREAD = 0.024, 0.214  # kB for each attempt: the links, which the engine's rows leave out, and what price() adds for the part that is sent once
noise = lambda k: k.m ** 2 * gk.W * 4 ** gk.GRID
steps = lambda k, r: [(noise(k),) * 2] + [tuple(k.steps(z, w / 1000) for w in r.widths) for z in k.alpha]
ahead = lambda signers, attempts, chain: joined.pool(signers, attempts, chain, 128, "mac")[0] / 1e3


def draws(k, r, bits):
    """log2 of the price of exact draws on the m noises and the inner copies, the count of these copies, and the bits that a string of Sample has left."""
    l, n = r.fmt.l, r.fmt.k
    counts = [k.m] + [sum(len(windows(y, k.h)) for y in combinations(range(k.m), z)) for z in k.alpha]
    cost = sum(c * (256 * l * 2.0 ** bits[a] + 256 * n * 2.0 ** bits[b] + 2.0 ** -118.1) for c, (a, b) in zip(counts, steps(k, r)))
    fair = lambda v: sum(G.rime.ladder(v, 1))
    left = min(1088 * l - 192 * (l + n) - 177 - 4 * l * fair(a) - 4 * n * fair(b) for a, b in steps(k, r))  # l blocks of 136 bytes, on 4 (l + k) lanes
    return log2(cost), sum(counts[1:]), left


def widest(k, r, size):
    """log2 of the largest weighted sum in a rest, in units of 2^-29 / (D kappa-bar), for all values that Sample can return."""
    unit = 2 ** gk.BITS * lcm(*range(1, k.m + 1)) * lcm(*k.kappa.values())
    w = {p: x * unit for p, x in k.weights(size).items()}
    assert all(x.denominator == 1 for x in w.values())
    return log2(sum(c * abs(w[p]) * gk.most(k.steps(p[0], max(r.widths) / 1000)) for p, c, _ in k.terms(size)[1]))


def whole(e, made):
    """MB that a party sends for a pool of whole blocks, and for each signature if the set makes only this many: on a full pool, and on one that is sized for them with a
    quarter to spare."""
    r, block = e.line.row, price(e.line)[4]
    full, signed = POOL // block, calls(e)[1]
    later = price(e.line)[0] - full * block / signed * (SENT(r.chain) + SPREAD)
    pools = [ahead(r.t, blocks * block, r.chain) for blocks in (full, ceil(1.25 * made * full / signed))]
    return [y / 1e3 for x in pools for y in (x, x / made + later)]


def job(no):
    e = ROWS[no]
    r, var = e.line.row, e.key.variance(e.key.t)
    G.Z["QA"], count = attempts(e), r.t * comb(r.n, r.t)
    chance, error = Check(e.line, [var, var]).fails(np.array([0.97 ** 2, 1]) * r.big_b ** 2, 1e-4 / count, 3)
    return G.test(r), count * chance, count * error[1]


if __name__ == "__main__":
    widths = sorted({v for x in ROWS for v in variances(x.line)[0]})
    with Pool(2) as pool:
        jobs, d = pool.map(job, range(len(ROWS)), 1), dict(zip(widths, pool.map(G.divergence, [(v, 0) for v in widths], 1)))
        base = KEYS[17, 25, 3], ROWS[5].line.row  # the base's key on triples, at the widths for ML-DSA-87
        wanted = sorted({v for k, r in [(x.key, x.line.row) for x in ROWS] + [base] for y in steps(k, r) for v in y})
        bits = dict(zip(wanted, pool.map(gk.divergence, wanted, 1)))
    print("row | format, T of N, h, form | variance of a rest | sum of w | copies + releases, first part; second | two lives | block | Qa(Z-1); level less 0.05 | log2 total past 11"
          " | omega^2 | log2 eta_1; eta_2 | n_0 | log2 honest failure | loss, bits | (R1) to (R7) | a key fails; at 0.97 B")
    ok, side, most = True, [], [-99] * 4
    for no, (e, (x, fails, error)) in enumerate(zip(ROWS, jobs), start=1):
        r, (v, shape) = e.line.row, variances(e.line)
        s, omega, env, (n1, n2) = [sqrt(y) for y in v], sqrt(r.omega2), G.S[len(v)], r.sizes
        n0 = sum(256 * k * d[y] for k, y in zip(shape, v)) + (len(v) - 1) * 2.0 ** -118.1
        env["info"][r], env["n0"][r] = (s[0], s[1], omega, r.b / 10000), n0
        (_, e1, e2, *_), each, h, y = env["errors"](r, scale=r.scale), env["asked_price"]([r]), r.honest[-1], G.relation(r)
        asked = h * 2.0 ** 72 * max(each, 2.0 ** -80.8) + comb(h, 2) * 2.0 ** 72 * n1 * 2.0 ** -105.1 + 2.0 ** -71.5
        loss = (x["z"] + 2.0 ** 64 * 3 * h * 2.0 ** -77 + asked + 2.0 ** -14) / LN2 + G.Z["bits_ripple"] + 192 / 2 ** 14
        c2, p2 = G.L["layout"](2 * G.L["SLOTS"], r.chain)
        holds = (r.b <= 1570 and r.derived[2] < 2 ** 16 and y["cut"] <= 0.97 and y["score"] <= 0.14 and y["pad"] <= 0.04,
                 x["z"] <= 0.25 < 0.28 < x["lower"] and x["curve"] > 0 and x["density"] <= 2.4 and max(x["f1"], x["f3"]) <= 12,
                 x["wrap"] <= -212 and x["rounding"] <= -350 and x["deep"] <= -240 and x["clear"],
                 s[1] <= s[-1] <= s[0] <= 6.2 * s[1] and s[0] / s[1] * sqrt((log(2 * (n1 + n2)) + 176 * LN2) / pi) < env["width3"],
                 e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44 and n0 <= 2.0 ** -81.4 and each <= 2.0 ** -80.8 and asked <= 0.021,
                 y["whole"] <= -165, c2 <= G.L["CAPS"][0] and len(p2) <= G.L["CAPS"][1] and max(G.L["row_sums"](c2, p2)) <= G.L["CAPS"][2])
        one, two = budget(e), max(map(sum, budget(e, 2)))
        ok = ok and all(holds) and max(map(sum, one)) <= 1 < two and r.omega2 <= 1 - ETA and loss + 0.002 < 0.45 and fails[1] + 3 * error <= 0.02 and fails[0] > 0.1
        entry = log2(s[0] * r.scale * r.big_b / sqrt(r.fmt.tau))
        ok = ok and (no > 10 or r.omega2 <= 0.058 and r.derived[0] >= 4 and entry < 20.3)
        most = [max(a, b) for a, b in zip(most, (float(r.omega2), -r.derived[0], entry, loss - x["z"] / LN2) if no <= 10 else most)]
        print("%d | %s, %d of %d, %d, %s | %.3f | %.1f | %s | %.3f | %d | %.3f; %.2f | %.0f | %.3f | %.1f; %.1f | %.1f | %.1f | %.3f | %s | %.4f +- %.4f; %.1f"
              % (no, r.fmt.name, r.t, r.n, e.key.h, e.form, e.key.variance(r.t), e.key.leak()[0], "; ".join("%.4f + %.4f" % z for z in one), two, price(e.line)[4],
                 ceil(1000 * x["z"]) / 1000, x["lower"], ceil(x["wrap"]), r.omega2, log2(e1), log2(e2), log2(n0), y["whole"], loss, "".join("+" if z else "-" for z in holds),
                 fails[1], error, min(fails[0], 99)))
        n, signed = calls(e)
        side.append("%d | %.0f; %.0f | %.1f | %.0f; %.0f | %.1f | %.1f | %.3f | %.2f, %.2f | %s" % (no, *price(e.line)[:3], n, signed, (e.ledger / r.fmt.tau - n) / sqrt(n), log2(signed * comb(r.n, r.t)),
                                                                                     x["density"], x["f1"], x["f3"], " ".join("%.2f" % z for z in e.key.leak()[1])))
    print("row | kB sent; received | attempts | calls; signatures of a pool | room of the ledger over the mean, in roots of the calls | log2 signatures on all sets | density"
          " | log2 of the ratios for f_1 and f_3 | t p(t)")
    print("\n".join(side))
    other, heavy = most[3] + 0.28 / LN2 + 0.002, 40 * log2(0.56 * exp(1) / 40)
    ok = ok and other < 0.53 and 0.28 / LN2 < 0.41 and heavy < -188
    print("Lemma N6 on rows 1 to 10: omega^2 at most %.3f, m0 at least %d, a passing entry under 2^%.2f; the loss at Qa(Z-1) = 0.28 is %.3f bit, rows for large sets add"
          " %.3f, and 40 heavy draws have chance 2^%.1f" % (most[0], -most[1], most[2], other, 0.28 / LN2, heavy))
    print("row | inner copies | least and largest variance of a copy, in squared steps | log2 of the price of exact draws | bits left in a string | log2 of the largest weighted sum:"
          " T sign; large sets | MB sent for a full pool; for each of only 50 signatures | the same on a pool that is sized for 50")
    for no, e in enumerate(ROWS, start=1):
        k, r = e.key, e.line.row
        (cost, inner, left), v = draws(k, r, bits), [x for y in steps(k, r)[1:] for x in y]
        sums = widest(k, r, r.t), max(widest(k, r, s) for s in range(r.n - len(k.alpha) + 1, r.n + 1))
        ok = ok and cost < -71.5 and inner == k.counts()[3] and left >= 0 and min(v) > 4 and max(sums) < 63
        print("%d | %d | %.3g, %.3g | %.1f | %d | %.1f; %.1f | %.1f; %.2f | %.1f; %.2f" % (no, inner, min(v), max(v), cost, left, *sums, *whole(e, 50)))
    k, r = ROWS[9].key, ROWS[9].line.row
    spoilt = draws(k, r, {**bits, noise(k): gk.gt.divergence((noise(k), 1, 2 ** 56))[0]})[0]
    pools = [(*map(x["setting"].get, ("t", "attempts", "chain")), x["value"] / 1e3 + LINKS * x["setting"]["attempts"]) for x in ENGINE if x["what"] == "bytes-pool"]
    near, far = ([100 * (ahead(t, a, c + more) / y - 1) for t, a, c, y in pools] for more in (0, 1))
    ok = ok and abs(draws(*base, bits)[0] + 72.0) < 0.05 and spoilt > -71.5 and max(map(abs, near)) < 0.1 < min(far)
    print("check, the base's key on triples at 17 of 25: price 2^%.1f, %d inner copies, sums under 2^%.1f (its Table 3 has 2^-72.0, 1,758 and 2^52); control, row 10 with 2^-48 of mass moved"
          " in the sampler of the noises: 2^%.1f" % (*draws(*base, bits)[:2], widest(*base, 17), spoilt))
    print("check, the count misses %d measured pools by %.2f%% at most; control, with a chain that is one longer: by %.1f%% or more" % (len(pools), max(map(abs, near)), min(far)))
    print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
