#!/usr/bin/env python3
"""Rows, checks and prices of Glaze on a ramp (ideas/test-hidden/glaze-ramp.md).

Run: python3 glaze_ramp_rows.py   (about six minutes on four cores)

The deviations, B, level, chain, block and m_0 of the rows are inputs, and part 1 tests that they suffice. B must let 98% of keys pass the check on all rests, by the caps of
pingo_cap.py and with 0.7% on B^2 for the rounding of kappa. Q_a (Z - 1) and the tails come from the functions of glaze_z.py. The format pass is simulated by
glaze_format.py on 40 synthetic keys with 50 attempts each, under the shift by the key less its rests. Messages have the lengths of Table 2 of specs/glaze.md, but a
proof counts 55.5 kB with its leaf, as in Glaze's cost model, which leaves out 2.6 kB of the reply (that table at d = 14). The pool on Shamir shares is the count of
_capped_joint_glaze.py on majority Moulin's message formats, and the pool on ring-LWE takes the lines of _glaze_costs.py. Rounds count from the message on, with spare commitments ready.
Further rows (a centred row, the family of holder sets, larger f) take the widths that move the fewest bytes in both directions by a rough level, B from the rule above,
and the least level and chain that meet the budget, so they are tighter than the rows of part 1. A centred row reads the measured pass of _centred.py. The others are chosen on the curve of
_capped_joint_glaze.py and priced at a simulated pass. From f = 10 on the key is recentred as Glaze's (1% on the variance of a rest, noise of ten key widths).
Controls: at the blocks, calls and pool of a stored run of Glaze's crate the lengths of messages return its bytes, and miss them with a proof of 70 kB; the count of
the engine returns a batch of majority Moulin in both directions, and misses it at another degree; each level lowered by 0.05 breaks the budget.
"""
import json
import re
from math import ceil, comb, exp, expm1, isqrt, log, log2, pi, sqrt
from multiprocessing import Pool

from scipy.optimize import brentq
from scipy.special import ndtr

import _capped_joint_glaze as C
import _centred
import glaze_format as F
from _glaze_costs import pool as attempt
from _glaze_ramp import *
from _pingo import cap, rest

Z = head("glaze_z.py", "c_sup, gap, rho = comb_constants()")
C_SUP, GAP = Z["comb_constants"]()[:2]
PROOF, REPLY, POOL, ROOM, BUDGET, KEYS, TRIES = 55.5, 2.6, 10000, 1.007, 0.28, 40, 50
ok = []


def check(text, holds):
    ok.append(bool(holds))
    print("ok   " if holds else "FAIL ", text, sep="")


def need(t, n, e, dev1, dev2):
    """The least B, the load on the first part and the cap."""
    v1, v2 = variances(t, dev1, dev2)
    one, two = 1280 * RHO[0] ** 2 / v1, 1536 * RHO[1] ** 2 / v2
    top = cap(one / (one + two), 0.02 / (n * comb(n - 1, t - 1)))
    squared = TAU * e * top * (one + two)
    return sqrt(max(squared * ROOM / (1 - max(1200 ** 2 / v2, 32 * 1183 ** 2 / v1)), squared + 0.016 ** 2)), one / (one + two), top


def lost(t, h, b, level, chain):
    """Q_a (Z - 1) beside h honest signers, its part from small totals, and log2 of the chance that the total leaves +-11 nats."""
    small, wrap, _ = Z["far_tails"](b, level, chain, t, h, Z["log_mgf_real"](Z["GRID"], b))
    lean = exp(Z["log_mx"](np.array([1 + 0j]), b, t, h, Z["MARGIN"], Z["LOW"], Z["HIGH"], Z["BETA"])[0].real)
    return Z["QA"] * (Z["e_delta"](b, level, t, h)[0] + exp(small) + C_SUP * exp(-level) * lean * h * Z["outside"](b)), Z["QA"] * exp(small), wrap


least = lambda t, h, b, chain=40: brentq(lambda x: log(lost(t, h, b, x, chain)[0] / BUDGET), 7 * b * sqrt(t), 12 * b * sqrt(t), xtol=1e-4)


shortest = lambda t, f, b, level: next(m for m in range(6, 40) if lost(t, t - f, b, level, m)[1] <= 0.01)
worst = lambda r: max(lost(r.t, h, r.b, r.level, r.chain)[0] for h in range(r.t - r.f, r.t + 1))


def fitted(t, n, f, dev1, dev2, b):
    """A row at these widths: B rounded up, then the least chain and level on the grid that meet the budget, and a block of one mean pass."""
    b = ceil(b * 1e4) / 1e4
    level = ceil(100 * least(t, t - f, b)) / 100
    chain = shortest(t, f, b, level)
    level += 0.01 * (lost(t, t - f, b, level, chain)[0] > BUDGET)
    return Row(t, n, f, dev1, dev2, b, level, chain, max(1, round(exp(level) / -expm1(-WINDOW))), ceil(70.2 * b))


def one_key(job):
    r, width, seed = job
    r0, r1 = isqrt(r.dev2 ** 2 + TAU * 2 ** 26 // 12) * 24 // 10 * 65536 // Q // 16, r.dev2 * 24 // 10
    return F.one_key(seed, r.t, float(r.dev1), sqrt(r.dev2 ** 2 - r.t * CELL), r0, float(r1), RHO[0] * width, RHO[1] * width, TRIES, True, r.t)[4]


def price(r, passes, engine="shares", readers=None, proof=PROOF, pool=POOL, blocks=None):
    """Attempts, attempts prepared, rounds, kB sent, kB received and kB sent after the message, for a later signature. engine: a name, or kB for an attempt."""
    p, readers = exp(-r.level) * -expm1(-WINDOW), r.f if readers is None else readers
    calls = 1 / passes
    blocks = blocks or calls / (1 - (1 - p) ** r.block)
    up, down = (x / pool / 1e3 for x in C.pool(r.f, r.t, r.chain, pool)[:2]) if engine == "shares" else attempt(r.chain, r.t) if engine == "ring" else engine
    late = blocks * (0.032 + 0.006 * r.block) + calls * (proof + 3.68)
    listed = 0.0275 * r.t * (readers < r.t - 1)  # the list of scores and shares of links, by rule V2
    return (calls / p, blocks * r.block, 2 * blocks + 2 * calls, blocks * (0.064 + r.block * (1.92 + up)) + late,
            blocks * (0.106 + 0.096 * r.t + r.block * (1.92 + down)) + calls * (0.07 + 0.006 * r.t + listed + readers * proof), late)


def widths(t, n, f, e, shift, engine):
    """The widths that move the fewest bytes, on the curve of the hint pass and at a rough level."""
    found = []
    for dev1 in range(95000, 140001, 2500):
        for dev2 in range(20000, 27001, 250):
            b = need(t, n, e, dev1, dev2)[0]
            passes = C.p_hint(sqrt(dev2 ** 2 + TAU * (shift * RHO[1]) ** 2)) * _centred.inside(sqrt(dev1 ** 2 + TAU * (shift * RHO[0]) ** 2)) ** 1280
            found.append((rough(t, n, f, b, passes, engine), dev1, dev2, b))
    return min(found)[1:]


def rough(t, n, f, b, passes, engine):
    level = 9.2 * b * sqrt(t) + t * b * b / 2 + 0.04
    return sum(price(Row(t, n, f, 0, 0, b, level, round(7 + 2.7 * level), max(1, round(exp(level))), 0), passes, engine)[3:5])


def centred(r):
    top = lambda load: cap(load, 0.02 / (r.n * comb(r.n - 1, r.t - 1)))
    rows = _centred.pads(r.t, key(r.t, r.n, r.f)["e"], RHO, top, CELL, ROOM, 0, least=0.016)
    best = sorted(rows, key=lambda x: rough(r.t, r.n, r.f, x[0], x[1], "shares"))[:3]
    return min(((fitted(r.t, r.n, r.f, dev[0], dev[1], b), passes, dev[2]) for b, passes, *dev in best), key=lambda x: sum(price(*x[:2])[3:5]))


def further(f, e):
    """The row at 17 of 25 for rests of variance e, by default those of groups of every size on a recentred key; the variance; the width of the key less its rests."""
    shift = sqrt(30000 * 968439 / 2 ** 20) / 7.04 if e else 10  # on the family the whole key: 30,000 pieces of specs/rime-wider.md, section 3
    engine, e = "shares" if e else "ring", e or 1.01 * rest(17, 17, 25, f, range(1, 9))
    return fitted(17, 25, f, *widths(17, 25, f, e, shift, engine)), e, sqrt(shift ** 2 + 17 * e)


def digits(r, m0, rng, count=20000):
    """Where three digits end, in deviations of a small coefficient of kappa; the mean count of coefficients past them over all rests; the rise of B^2 by rounding."""
    (v1, v2), scale = variances(r.t, r.dev1, r.dev2), 9 ** 6 * 6 / (m0 * log(2))
    gamma = key(r.t, r.n, r.f)["e"] * 256 * (RHO[0] ** 2 / v1 * rng.gamma(5, 1, (count, 128)) + RHO[1] ** 2 / v2 * rng.gamma(6, 1, (count, 128)))
    target = scale * np.sqrt(gamma / (1 - max(1200 ** 2 / v2, 32 * 1183 ** 2 / v1)))
    cos = np.cos(pi * np.outer(2 * np.arange(128) + 1, np.arange(1, 128)) / 256)
    small = target @ cos / 128
    values = 2 * np.rint(small) @ cos.T
    values += np.ceil((target - values).max(1, keepdims=True)) + 1
    tested = lambda x: TAU * (x * x).mean(1) + 44.76 * (x * x).std(1)
    z = 364.5 / small.std()
    return z, r.n * comb(r.n - 1, r.t - 1) * 254 * ndtr(-z), (tested(values) / tested(target)).mean() - 1, r.b * scale


def main():
    largest, family = map(float, re.search(r"largest ([\d.]+), and equal rests fail as often at ([\d.]+)", (Path(__file__).parent / "rime_wider_costs.out").read_text()).groups())
    shift = lambda r: sqrt(parts(r.t, r.n, r.f, 0)[0, 0])
    with Pool() as workers:
        steered = workers.map_async(centred, ROWS, 1)
        more = dict(zip(("family", "largest", 10, 12, 14, 15), workers.starmap(further, [(8, family), (8, largest), (10, 0), (12, 0), (14, 0), (15, 0)], 1)))
        jobs = [(r, shift(r)) for r in ROWS] + [(x[0], x[2]) for x in more.values()]
        steered = steered.get()
        seen = np.array(workers.map(one_key, [(r, w, 1000 * i + s) for i, (r, w) in enumerate(jobs) for s in range(KEYS)], 1)).reshape(-1, KEYS)
    passes = {r: (x.mean(), x.std(ddof=1) / sqrt(KEYS)) for (r, _), x in zip(jobs, seen)}

    print("0. Controls")
    stored = map(json.loads, (Path(__file__).parent / "../../../benchmarks/rows/glaze.jsonl").read_text().splitlines())
    run = {x["what"]: x["value"] for x in stored if x["setting"].get("t") == 7 and x["setting"].get("pool") == 16380}
    glaze = Row(7, 10, 6, 120000, 21250, .110, 2.79, 14, 18, 8)  # specs/glaze.md, Table 1
    x, y = (price(glaze, run["format-pass"], (run["bytes-pool"] / 16380e3, run["in-bytes-pool"] / 16380e3), 6, size, blocks=run["blocks"]) for size in (PROOF + REPLY, 70))
    off = lambda x: (abs(x[3] * 1e3 / run["bytes-later"] - 1), abs(x[4] * 1e3 / run["in-bytes-later"] - 1))
    check(f"Glaze's run at 7 of 10, at its own blocks, calls and pool and with the 2.6 kB of the reply: {x[3]:.1f}; {x[4]:.1f} kB, stored {run['bytes-later'] / 1e3:.1f}; {run['in-bytes-later'] / 1e3:.1f};"
          f" with a proof of 70 kB {y[3]:.0f}; {y[4]:.0f}", max(off(x)) < 0.003 and min(off(y)) > 0.05)
    M, a = C.M, 32
    engine = lambda f: np.array(C.run(f, 17, M.SIGNS * a, M.MASKS * a, 6130 * a + 2816, [n * a for n in M.OPENED], M.PRODUCTS * a, 17))
    kept, symbols = 7 * (C.vq(C.per(5632 * a + 2 * C.E, 9)) - C.vq(C.per(2 * C.E, 9))), C.vp(C.per(2816, 9))
    own = np.array([C.vp(40) + C.vq(40) + kept + C.HASH * 2 * a + C.vq(5632 * a) + 64 * a + sum(M.key_entry(8, 17)), 128 + C.vq(1536 * a) + kept + 33 * symbols + 32 * C.TAG])  # values modulo q, rounding, the key
    x, y, z = (engine(8) + own) / 1e6, (engine(7) + own) / 1e6, np.array([M.total(M.plain_batch(8, 17, a)), M.plain_received(8, 17, a)]) / 1e6
    check(f"a batch of 32 of majority Moulin at 17 of 25, by the count of the engine with Moulin's own parts added: {x[0]:.3f}; {x[1]:.3f} MB, by moulin/_majority_model.py {z[0]:.3f}; {z[1]:.3f};"
          f" at degree 7 {y[0]:.3f}; {y[1]:.3f}", max(abs(x / z - 1)) < 1e-4 and min(abs(y / z - 1)) > 0.003)

    print("\n1. Rows: T of N, f | variance of a rest | least B, printed | load, cap, cap at a load of 0.4 | least level, printed | least chain, printed | Q_a (Z - 1), at the level less 0.05 | block of one mean pass, printed | format passes, error | the key less its rests, in key widths")
    side = []
    for r in ROWS:
        e, (b, load, top), zs = key(r.t, r.n, r.f)["e"], need(r.t, r.n, key(r.t, r.n, r.f)["e"], r.dev1, r.dev2), [lost(r.t, h, r.b, r.level, r.chain) for h in range(r.t - r.f, r.t + 1)]
        lower, (v1, v2), low = lost(r.t, r.t - r.f, r.b, r.level - 0.05, r.chain)[0], variances(r.t, r.dev1, r.dev2), 2 * 0.01 ** 2 / ((r.t - r.f) * r.b ** 2)
        print(f"{r.t} of {r.n}, {r.f} | {e:.4f} | {b:.5f}, {r.b} | {load:.2f}, {top:.3f}, {cap(0.4, 0.02 / (r.n * comb(r.n - 1, r.t - 1))):.3f} | {least(r.t, r.t - r.f, r.b, r.chain):.3f}, {r.level} | {shortest(r.t, r.f, r.b, r.level)}, {r.chain} | {max(z[0] for z in zs):.3f}, {lower:.2f}"
              f" | {exp(r.level) / -expm1(-WINDOW):.1f}, {r.block} | {passes[r][0]:.4f}, {passes[r][1]:.4f} | {shift(r):.1f}")
        ok.append(b <= r.b and max(z[0] for z in zs) == zs[0][0] <= BUDGET < lower)
        posterior = (exp(r.b ** 2 * (Z["ENDS"][-1] ** 2 / 514 - 0.5)) / GAP + 2 * exp(Z["LOG_CU"] + r.b ** 2 * Z["ENDS"][-1] ** 2 / 257) / (r.b * Z["ENDS"][0])) / 128
        samplers = (r.t * 2.0 ** (72 - 80.8) + 2.0 ** 72 * comb(r.t, 2) * 1280 * 2.0 ** -105.1) / log(2) + 192 * 2.0 ** -14
        side.append((max(z[2] for z in zs), posterior, (2 * sqrt(280 * log(2) * low) + low) / log(2), sqrt(v1 / v2), zs[0][0] / log(2) + 0.064 + 2.0 ** 64 * 3 * r.t * 2.0 ** -77 / log(2), samplers))
    check("each printed B covers the least one, f cheaters are the worst count, each level meets the budget of 0.28, and each level less 0.05 breaks it", all(ok[-len(ROWS):]))
    last = ROWS[-1]
    by_count = [least(17, 17 - c, last.b, 13) for c in (0, 4, 8, 16)]
    print("the least level at 17 of 25 beside 0, 4, 8 and 16 cheaters: " + ", ".join(f"{x:.3f}" for x in by_count) + f"; 8 for 16 lowers it by {100 - 100 * by_count[2] / by_count[3]:.1f}%")
    print("\n2. Checks of Glaze's proof: T of N | log2 chance that the total leaves +-11 nats | a shell given v_H (2.4 allowed) | log2 ratio in a heavy draw | ratio of widths | loss, bits: exact draws, samplers at Glaze's price")
    for r, s in zip(ROWS, side):
        print(f"{r.t} of {r.n} | {s[0]:.0f} | {s[1]:.3f} | {s[2]:.1f} | {s[3]:.2f} | {s[4]:.2f}, {s[5]:.3f}")
    width = lambda r2: sqrt(2 * pi) / sqrt(r2 ** -2 + 1200.0 ** -2)
    bits = lambda r2, ratio: (pi * (width(r2) / ratio) ** 2 - log(5632)) / log(2)
    print(f"Lemma 11 (b) at the largest ratio holds with epsilon = 2^-{bits(16, side[-1][3]):.0f}, and with 2^-{bits(17, side[-1][3]):.0f} at r_2 = 17; at Glaze's ratio 6.01 with 2^-{bits(16, 6.01):.0f}")
    k = key(17, 25, 8)
    print(f"a hidden piece keeps {1024 * RHO[1] / sqrt(1 / k['v'] + comb(9, 3) / k['noise'][3]):.1f} steps of the grid at 17 of 25 (the ramp's Lemma 5)")
    hidden = lambda r, scale: 1 / (1 / (comb(r.n - r.f, r.n - r.t + 1) * key(*r[:3])["v"]) + sum(comb(r.n - r.t + 1, s) ** 2 / (comb(r.n - r.f, s) * x * scale) for s, x in key(*r[:3])["noise"].items()))
    print(f"by the formula of the ramp's Lemma 3 the hidden sum keeps {hidden(ROWS[2], 1):.3f} of a hard key at 7 of 10, as the key is scaled, and {hidden(ROWS[2], 0.5):.3f} at half the noise on the triples")
    print("T of N | at m_0 by Glaze's rule: m_0, deviations at which three digits end, mean count of coefficients past them | the same at the row's m_0 | rise of B^2 by rounding kappa | B on the scale (under 65,536)")
    rng = np.random.default_rng(1)
    for r in ROWS:
        x, y = digits(r, ceil(70.2 * r.b), rng), digits(r, r.m0, rng)
        ok.append(y[1] < 0.01 and y[2] < ROOM - 1 and y[3] < 2 ** 16)
        print(f"{r.t} of {r.n} | {ceil(70.2 * r.b)}, {x[0]:.1f}, {x[1]:.2g} | {r.m0}, {y[0]:.1f}, {y[1]:.1g} | {100 * y[2]:.2f}% | {y[3]:,.0f}")
    check("at the row's m_0 a key has a coefficient past three digits with chance under 0.01, and the rounding stays inside its 0.7%", all(ok[-len(ROWS):]))

    print("\n3. Prices: T of N, f | attempts, prepared | rounds | kB sent; received | received with T - 1 proofs | pool on ring-LWE | sent after the message | share of the proof in the bytes sent"
          " | B per attempt of the pool | with the 2.6 kB that the crate's reply adds to a proof")
    show = lambda x: f"{x[3]:.2f}; {x[4]:.2f}"
    for r in ROWS + [more["family"][0], more["largest"][0]]:
        p = passes[r][0]
        x, pool = price(r, p), C.pool(r.f, r.t, r.chain, POOL)
        print(f"{r.t} of {r.n}, {r.f}{'' if r in ROWS else ', family'} | {x[0]:.2f}, {x[1]:.1f} | {x[2]:.2f} | {show(x)} | {price(r, p, readers=r.t - 1)[4]:.1f} | {show(price(r, p, 'ring'))} | {x[5]:.1f}"
              f" | {PROOF / p / x[3]:.2f} | {pool[0] / POOL:.0f}; {pool[1] / POOL:.0f} | {show(price(r, p, proof=PROOF + REPLY))}")
    print("the family takes the variance at which equal rests fail Rime's key check as often as its own, and then its largest one (rime_wider_costs.out, part 1)")
    for r, e, _ in (more["family"], more["largest"]):
        print(f"   {e}: deviations {r.dev1}, {r.dev2}, B {r.b}, level {r.level:.2f}, chain {r.chain}, block {r.block}, Q_a (Z - 1) {worst(r):.3f}, format {passes[r][0]:.3f}")
    print("a centred row: T of N | three deviations | B, level, chain, block | Q_a (Z - 1) | format passes | attempts | rounds | kB sent; received")
    for r, (c, p, wide) in zip(ROWS, steered):
        x = price(c, p)
        print(f"{r.t} of {r.n} | {c.dev1:.0f}, {c.dev2:.0f}, {wide:.0f} | {c.b}, {c.level:.2f}, {c.chain}, {c.block} | {worst(c):.3f} | {p:.3f} | {x[0]:.2f} | {x[2]:.2f} | {show(x)}")
    x, (big, small) = price(last, passes[last][0]), (C.pool(8, 17, 13, n) for n in (POOL, 36))
    bare = price(last, passes[last][0], (0, 0))
    print(f"\n4. At 17 of 25 a pool of 10,000 attempts has {2 * 13 + 28} products an attempt, takes {big[2]} rounds and {big[0] / 1e6:.1f} MB sent, and serves {POOL / x[1]:.0f} signatures;"
          f" on ring-LWE an attempt sends {attempt(13, 17)[0]:.2f} kB")
    print(f"a first signature on a pool of 36 attempts: {bare[3] + small[0] / 1e3:.0f} kB sent, {bare[4] + small[1] / 1e3:.0f} received; both directions of a later one: {x[3] + x[4]:.0f}")
    held = comb(24, 16)
    print(f"hidden pieces {comb(17, 9):,}; seeds of a party {held:,}, {32 * held / 1e6:.1f} MB; kappa of all sets {256 * held / 1e6:.0f} MB; coefficients read for a rest {2816 * held:.2g}")
    print(f"key generation, MB sent: seeds {comb(25, 9) * 8 * 32 / 25e6:.0f} in the mean and {comb(24, 8) * 8 * 32 / 1e6:.0f} by the least party, digests {64 * held / 1e6:.0f}; seeds of a party at 23 of 34 {comb(33, 22):.2g}, at 34 of 50 {comb(49, 33):.1g}")

    print("\n5. 17 of 25 on ring-LWE: f | variance of a rest | deviations | B, level, chain, block | Q_a (Z - 1) | format passes, error | attempts | rounds | kB sent; received")
    for f, (r, e, *_) in {8: (last, key(17, 25, 8)["e"]), **{f: more[f] for f in (10, 12, 14, 15)}}.items():
        x = price(r, passes[r][0], "ring")
        print(f"{f} | {e:.3f} | {r.dev1}, {r.dev2} | {r.b}, {r.level:.2f}, {r.chain}, {r.block} | {worst(r):.3f} | {passes[r][0]:.3f}, {passes[r][1]:.3f} | {x[0]:.1f} | {x[2]:.1f} | {x[3]:.0f}; {x[4]:.0f}")
    check("all further rows meet the budget of 0.28 at each count of cheaters up to f", all(worst(r) <= BUDGET for r in [x[0] for x in more.values()] + [x[0] for x in steered]))
    print("all checks hold" if all(ok) else "A CHECK FAILED")


if __name__ == "__main__":
    main()
