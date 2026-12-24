#!/usr/bin/env python3
"""The conditions that proofs/glaze-grid-nonce.md reads, row by row: those of the joined form at the figures of these rows, the leaf condition
of the key check, the price of the programs, and the loss for lists of rows on one key. Each part has a control that must fail.
Run: python3 glaze_grid_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about ten minutes on two cores)
"""
from multiprocessing import Pool

import glaze_joined_rows as joined
from _glaze_grid import *
from glaze_joined_prices import full

check, centred, A0 = joined.check, joined.centred, 2 ** 14


def job(n):
    r = GRID[n]
    return joined.figures(r), r.rests * tail(r, CELLS[n], least=2e-4 / r.rests)[0], centred.divergence((r.variances[0], 0))


def window(r, cells):
    """Points on each side of a centre, log2 of the mass beyond them over all leaves, and ln M' of the simulator."""
    dev, d = np.sqrt(np.array([float(r.variances[1])] * (r.fmt.k - 1) + [float(r.variances[2])]) + 256), (Q - 1) / np.array(cells)
    cut = 256 * (2 * d / dev * stats.norm.pdf(12) + 2 * stats.norm.sf(12)).sum()
    return int(np.ceil(12 * dev / d).max()), log2(cut), 256 * float(cap((dev / d) ** 2).sum())


if __name__ == "__main__":
    print("1. The tree and the caps")
    rng = np.random.default_rng(5)
    lam = rng.uniform(0.05, 1, 8)
    angle = np.pi * (2 * np.arange(8) + 1) / 16
    cov = np.array([[(lam * np.cos((i - j) * angle)).mean() for j in range(16)] for i in range(16)])
    order = [int(format(i, "04b")[::-1], 2) for i in range(16)]
    pivots = np.diag(np.linalg.cholesky(cov[np.ix_(order, order)])) ** 2
    mine = np.sort(np.repeat(leaves(lam), 2))
    check(np.allclose(np.sort(pivots), mine) and not np.allclose(np.sort(np.diag(np.linalg.cholesky(cov)) ** 2), mine),
          "at degree 16 the leaves are the pivots of the covariance in bit-reversed order; control, in the plain order they are not")
    points = lambda n, d, q: np.array([i % n * d + i // n * q for i in range(-6 * n, 7 * n)])
    weight = lambda p, d, v: max(d * stats.norm.pdf(p - c, scale=sqrt(v)).sum() for c in np.linspace(0, 61, 2000))
    v = (0.5 * 12) ** 2
    check(weight(points(5, 12, 61), 12, v) <= exp(cap(v / 144)) < weight(points(5, 12, 59), 12, v), "five points of step 12 modulo 61 keep the weights under 1 + theta; control, modulo 59 a shorter gap passes it")
    low = min(n for c in CELLS.values() for n in c[:-1])
    fresh = lambda k, n: 14 + 10 * log2(512 * k + 1) + 256 * (k - 1) * log2(1 / 16 + 1 / n)
    check(fresh(6, low) < -4900 < fresh(6, 256) and fresh(8, low) < -6900 and all((Q - 1) % n == 0 for c in CELLS.values() for n in c),
          "each count divides q - 1; at %d points or more a given string is an input with chance 2^%.0f and 2^%.0f; control, 256 points give 2^%.0f" % (low, fresh(6, low), fresh(8, low), fresh(6, 256)))
    rate = (1 - 1 / Q) ** 2048
    chi = lambda m, x: (m / 2 * log(x / m) + (m - x) / 2) / LN2
    check(512 * log2(1 - rate / 2) < -511 and 256 * log2(1 - rate / TRIES) < -216 and chi(2048, 3600) < -280 < chi(2048, 3000),
          "512 tries of the simulator fail at 2^%.1f, 256 tries of a signer at 2^%.1f; a residual passes the norm 60 at 2^%.0f (control, 54.8: 2^%.0f)"
          % (512 * log2(1 - rate / 2), 256 * log2(1 - rate / TRIES), chi(2048, 3600), chi(2048, 3000)))
    delta = lambda c, v, e: 60 * 2.0 ** c + (1800 + 1024) * 2.0 ** v + 2 * 2048 * 2.0 ** e
    most = exp(CAP) / TRIES
    tree = lambda d: A0 * d * d / 2 * (most + most * most / (1 - most)) * 1.001 + 2.0 ** -92 + 2.0 ** -111
    check(delta(-59, -64, -65) <= 2.0 ** -51 and tree(2.0 ** -51) <= 2.0 ** -85.9 and tree(2.0 ** -41) > 2.0 ** -70,
          "centres within 2^-59, variances within 2^-64 and weights within 2^-65 give delta = 2^%.2f; at 2^-51 the tree costs 2^%.2f per try; control, at 2^-41 2^%.1f"
          % (log2(delta(-59, -64, -65)), log2(tree(2.0 ** -51)), log2(tree(2.0 ** -41))))

    with Pool(2) as workers:
        found = dict(zip(GRID, workers.map(job, GRID, 1)))
    env, eps = centred.S[3], 2.0 ** -40.5
    best = sqrt(192 * LN2 / (0.51 * 2.0 ** 64 * eps * eps))
    print("2. row | m_0; b | margin | Q_a (Z - 1); at a level less 0.05 | a key fails the first two conditions | log2 honest failure | omega^2 | log2 eps[2]; event B | tails; deep; rounding | ratios for f_1, f_2; f_3 | density")
    for n, r in GRID.items():
        x, tau = found[n][0], 3 if r.comb == 128 else 8
        check(x["z"] <= 0.274 < min(x["lower"], x["short"]) and x["key"][0] <= (0.005 if r.signers > r.t else 0.015) + 3 * x["key"][1] + 0.001 < x["tighter"] and x["failure"][1] <= -165
              and x["ripple"][0] <= -40.5 and x["ripple"][1] < -195 and x["wrap"] <= -190 and x["deep"] <= -240 and x["rounding"] <= -200 and x["curve"] < -30
              and max(x["shift"], -x["third"]) <= 12.4 and 1.004 * x["density"] * 1.05 <= tau and r.derived[2] <= 45200,
              "%d | %d; %d | %.5f | %.3f; %.2f | %.4f | %.1f | %.5f | %.2f; %.0f | %.0f; %.0f; %.0f | %.1f; %.1f | %.2f" % (n + 30, r.derived[0], r.derived[2], row_margin(r), x["z"], x["lower"], x["key"][0],
              x["failure"][1], math.floor(1e5 * r.omega2) / 1e5, *x["ripple"], x["wrap"], x["deep"], x["rounding"], x["shift"], -x["third"], x["density"]))
    print("3. row | counts | sum of caps: mean; quantile 0.999 | union bound on a failed leaf condition | points each side | log2 mass cut | ln M' | log2 of the releases whose Fisher information holds one polynomial of the key, with no levelling")
    for n, r in GRID.items():
        v, side = plain(r, 4000), window(r, CELLS[n])
        s, d = third(v, CELLS[n]), (Q - 1) / np.array(CELLS[n], float)[:, None]
        info = r.fmt.tau * (np.expm1(cap(v / d ** 2)) ** 2 * (2 * np.pi / d) ** 2 / 2).mean((0, 2)).max()
        check(found[n][1] <= 0.002 and side[1] <= -92 and side[2] <= CAP, "%d | %s | %.2f; %.2f | %s | %d | %.1f | %.3f | %.0f" % (n + 30, " ".join(map(str, CELLS[n])), s.mean(), np.quantile(s, 0.999),
              "%.4f" % found[n][1] if found[n][1] > 2e-4 else "under 0.0002", *side, -log2(info * (r.widths[1] / 1000) ** 2)))
    r, coarse = GRID[203], (992, 992, 992, 992, 1056, 1364, 1408, 528)
    s = third(plain(r, 40000, 7), CELLS[203])
    edge = float(np.quantile(s, 1 - 2e-3))
    again, worse = tail(r, CELLS[203], edge)[0], r.rests * tail(r, coarse)[0]
    check(1e-3 < again < 4e-3 and worse > 0.1, "controls on row 233: splitting gives %.4f where plain sampling has 0.0020; three coarser rows break the bound on a failed leaf condition" % again)
    print("4. row | sigma_1; sigma_2; sigma_0,0 | log2 eta_1; eta_2; the latent over omega | n_0 on the first part; price of an attempt | log2 scale; word; entry; lack | Lambda'_s | loss, bits")
    def charge(z, tau, h, k, c1, each, key):
        """Lambda'_s and the loss in bits at these constants."""
        lz = h * QA / k * joined.TRIALS * (2.0 ** joined.TEST["clip"] / (joined.BIG - joined.TEST["kept"]) + 2.0 ** -87.3)
        asked = h * QA * each + comb(h, 2) * QA * c1 * 2.0 ** -105.1 + 2.0 ** -73.9 + lz
        return asked, z / LN2 + 2 * 192 / best + 2.0 ** -13 * tau * h / LN2 + asked / LN2 + 192 / A0 + log2(1.0003) + key
    constants, keys = {}, {}
    for n, r in GRID.items():
        (m0, s, b), h, c1 = r.derived, r.honest[-1], r.sizes[0]
        s1, s2, s0 = (sqrt(x) for x in r.variances)
        omega, n0 = sqrt(r.omega2), c1 * found[n][2] + 2.0 ** -118.1
        env["info"][r] = s1, s2, omega, r.big_b
        dg, e1, e2, _, _ = env["errors"](r)
        spot = r.scale * s1 * r.big_b * sqrt(sqrt(127) / r.fmt.spread) * 2.0 ** -89 * HIGH[-1]
        e1, e2 = e1 + r.wide * HIGH[-1] * dg + 4 * 2.0 ** -80, e2 * (1 + r.wide) + spot
        each = 1.001 * TRIES * (n0 + c1 * env["d_round"] + env["shifts"](0, 2.0 ** -44.5)[1] + env["D_CONV"] + tree(2.0 ** -51)) + env["d_dither"] + env["shifts"](2.0 ** -65, 0)[0] + 257 * env["P_CUT"]
        key = 0 if r.fmt == F65 or r.n == r.t else 2 ** -7.5 / LN2 + 192 / A0 if n < 220 else 0.213 / LN2 + 192 / 1024
        constants[n] = found[n][0]["z"], 3 if r.comb == 128 else 8, h, r.k, c1, each, key
        keys.setdefault((r.fmt.k, r.t, r.n, r.widths), []).append(n)
        asked, loss = charge(*constants[n])
        wide = 1 / r.fmt.tau + sqrt(254) / r.fmt.spread
        word, entry = log2(b * sqrt(wide / (1 - omega ** 2))) + 108, log2(s1 * r.scale * r.big_b / sqrt(r.fmt.tau))
        lack = log2(s / 2 ** 64 * sqrt(1 + r.wide) * 2 ** 9 * ((765 * 2.0 ** -64 + 1.67 * 2.0 ** -48 * r.big_b ** 2 * wide) / (1 - omega ** 2) + 4 * 2.0 ** -64) + 2.0 ** -30.7 + 2.0 ** -31)
        check(s2 <= s0 <= s1 and omega * s1 >= sqrt(32) * r.fmt.smooth - 1e-6 and omega * s2 >= 1200 - 1e-6 and e1 <= 2.0 ** -65 and e2 <= 2.0 ** -44.5 and dg * sqrt(1 + r.wide) / omega <= 2.0 ** -60
              and (m0 * HIGH[-1] * 1024 * r.n1 + r.m1 * (HIGH[-1] * 1024) ** 2) / P < 0.11 and found[n][0]["wrap"] <= -225 and word < 123 and entry < 21 and lack < -24 and loss < (0.49 if n < 220 else 0.96) and fits(4 * up(full(r, r.k), 4), r.chain, r.comb, "inside"),
              "%d | %.0f; %.0f; %.0f | %.1f; %.2f; %.1f | %.2f; %.2f | %.1f; %.1f; %.1f; %.1f | %.4f | %.3f" % (n + 30, s1, s2, s0, log2(e1), log2(e2), log2(dg * sqrt(1 + r.wide) / omega),
              log2(n0), log2(each), log2(s / 2 ** 64 * sqrt(1 + r.wide)), word, entry, lack, asked, loss))
    print("5. rows on one key, as one list | loss, bits, with each constant at the worst listed row")
    worst = {tuple(rows): charge(*((min if i == 3 else max)(x) for i, x in enumerate(zip(*map(constants.get, rows)))))[1] for rows in keys.values() if len(rows) > 1}
    for rows, loss in worst.items():
        check(loss < (0.491 if rows == (213, 214) else 0.49 if rows[0] < 220 else 0.96), "%s | %.3f" % (" and ".join(str(n + 30) for n in rows), loss))
    check(worst[213, 214] > 0.49, "control: the list of rows 243 and 244 passes the 0.49 bit of single rows, at %.4f" % worst[213, 214])
    print("all conditions and controls hold" if not joined.failed else "A CONDITION OR A CONTROL FAILS")
