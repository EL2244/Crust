"""The constants that Pingo's proof reads of a row, on the rows of proofs/glaze-helpers-whole.md, and the loss of the reduction.

Run: python3 helped_terms.py   (about a minute on two cores)

Section 1 sums the masses of scores on the integers, as pingo_tilt.py does. Section 2 prices masks and samplers, as
pingo_terms.py and shared_fixed_bounds.py do, with the exact divergence of Rime's sampler at the variances of each row.
Controls: the row 3 of 5 returns the figures that the base prints, a level 0.03 lower breaks the bound on Z, a ratio of widths
past the bound and a spoiled sampler are seen, and masks a sixteenth as wide lose over two bits.
"""
import importlib
import sys
from math import ceil, floor, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

from mpmath import mp

import _shared_lack as lack
from _helped_rows import *
from _pingo import ENTRIES, bits

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "rime"))
divergence, ladder = importlib.import_module("_divergence").divergence, importlib.import_module("sampler").ladder
STEP, QS, QP, QA, CUT, EPS, A = lack.STEP, 2.0**64, 2.0**62, 2.0**72, 2.0**-86, 2.0**-42.7, 2**14
J, EDGE, PROOF, HALVED, failed = 1 / 7.988, 2.0**-87.99, 304.1, 167.0, []  # pingo_terms.out
AHEAD = (("ramp", 5, 5, 2, 3, 115000, 20250, 658, 108, 12, "a", 10), ("ramp", 5, 9, 2, 3, 115000, 20250, 716, 117, 13, "a", 10), ("ramp", 7, 10, 3, 4, 117500, 20750, 845, 160, 14, "a", 10))
need = lambda ok, what: failed.extend([] if ok else [what])


def scores(k):
    """Level and chain by the base's rule, Z, the tail at 7.3 nats, and the reach of a cheater's extreme score."""
    r = ROWS[k]
    a, f, b = r[4], r[3], r[7] / 1e4
    sums = lack.totals(a, min(f, a - 1), b, margin_of(r, b))
    top = next(x for x in range(20, 800) if max(lack.high(u, x / 100) for u, _ in sums) * QA <= 0.265)
    n = next(n for n in range(8, 40) if max(lack.low(d, top / 100, n) for _, d in sums) * QA <= 0.01)
    z = lambda x: (1 + 1e-5) * QA * max(lack.high(u, x) + lack.low(d, x, n) for u, d in sums)
    far = max(max(lack.beyond(u, 7.3) + lack.beyond(d, 7.3) for u, d in sums), 2.0**-900)
    one = [lack.cheater(b, margin_of(r, b), s) for s in (1, -1)]
    reach = floor((margin_of(r, b) + b * b / 2 + (1 + 2.0**-10) * b * lack.ENDS[-1]) / STEP)
    return top, n, z(top / 100), z(top / 100 - 0.03), log2(far), min(f, a - 1) * reach * STEP, reach + 2


def loss(c0, z, a, f, eta, masks=True, level=192, edge=2.0**-9):
    """Bits lost at an advantage of 2^-level, with all statistical terms at zero, at the best two orders."""
    sampler = QA * a * 2.0**-81.6 + 2.0**-66 + QS * (a * a - a + f + 1) * 1280 * 2.0**-105.1
    inner = lambda x: z + a * QA * CUT + (2 * a + 2) * QA * 2.0**-109 + 0.51 * QS * x * EPS**2 + (1 - 1 / x) * (log(eta) - level * log(2))
    core = sampler + (1 - 2.0**-14) * min(inner(x) for x in np.geomspace(2, 2**28, 3000))
    return (min(x * c0 + edge + (1 - 1 / x) * core for x in np.geomspace(2, 2**12, 3000)) if masks else core) / log(2) + level


def masks(r, form):
    """(c0, kept pieces): each signer masks one kappa for each active set of the pool that holds it."""
    kind, t, _, f, a = r[:5]
    sets, kappa_ = (1 if form == "a" or kind == "teams" or a == t else a if kind == "ramp" else 6), (r[7] * SCALE / 1e4 / 7)**2 / 4.0**14
    block, pool = max(min(a, t - f) * PROOF, a * HALVED), sets * max((t - f) * kappa_, t * (kappa_ / 2 + 64 / 4.0**14))
    return 0.51 * J * (QS * block + QP * pool) / 4.0**43, 2 * (QS * a * 311 + QP * t * sets * 128)


if __name__ == "__main__":
    jobs = sorted({(v, 1, 0) for r in ROWS for v in widths(r)[0]}, reverse=True) + [(55500, 1, 2**70)]
    with Pool(2) as pool:
        found, price = pool.map(scores, range(len(ROWS)), 1), dict(zip(jobs, pool.map(divergence, jobs, 1)))
    print("1. Row | B | level | chain | 2^72 (Z - 1); with the cut; 0.03 lower (control) | log2 of a total beyond 7.3 nats | room to the last case | all extreme scores, nats; values of one")
    for r, (top, n, z, lower, far, reach, values) in zip(ROWS, found):
        v0, v1 = ceil(top / 100 / STEP), ceil((top / 100 + 6) / STEP)
        word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
        room = min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP
        print(f"   {name(r)} | {r[7] / 1e4} | {top / 100} | {n} | {z:.3f}; {z + r[4] * QA * CUT:.3f}; {lower:.2f} | {far:.0f} | {room:.2f} | {reach:.1f}; {values}")
        need((top, n) == r[8:10] and z + r[4] * QA * CUT <= 0.28 < lower, f"Z at {name(r)}")
        need(room > 7.39 and n * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP and n <= 21 and word < 32 * 256, f"the window at {name(r)}")
        need(0.04 < r[7] / 1e4 <= (0.056 if "d" in r[10] else 0.17) and reach <= 33 and values < 1600 and far < -228, f"Lemma 11 at {name(r)}")
    need(found[0][:2] == (107, 12) and abs(found[0][2] - 0.245) < 5e-4 and abs(found[2][2] - 0.242) < 5e-4, "the base's rows")
    slow = [f"{name(r)}: 2^{ceil(x[4])}" for r, x in zip(ROWS, found) if x[4] > -350]
    print("   tails over 2^-350: " + "; ".join(slow))
    most = max(r[4] for r in ROWS)
    print(f"   Lemma 11 at {most} active and 12 cheaters: {most + 1} factors within 2^-40 keep 1 - 2^{log2((most + 1) * 2.0**-40):.1f}; three factors 1 + {(1 + EPS) * (1 + 2**-21.5)**12 / (1 - 2.0**-30) - 1:.1e};"
          f" scores beyond 30 B weigh 2^{float(mp.log(2 * most * mp.exp(33) * mp.ncdf(-(30 - 0.17 - STEP / 0.04)), 2)):.0f}; private inputs 2^{log2(QA * most / (1 - 2.0**-12)):.1f}")

    smooth, width = sqrt((log(2 * 2816) + 176 * log(2)) / pi), sqrt(2 * pi / (16.0**-2 + 1200.0**-2))
    rest = 2**-86.8 + 2**-93 + 2**-86.7, 2**-87.8 + 2**-97.9 + 2**-99 + 2**-108.9 + 2**-173.9  # the other rows of Table 4 there
    print(f"2. Row | ratio of the widths (bound {width / smooth:.3f}) | omega | smoothing room | Sample for a nonce; a whole attempt | form: log2 c0, log2 pieces, bits lost")
    lost = {}
    for r, x in zip(ROWS, found):
        (v1, v2), omega, _ = widths(r)
        sample = 1280 * 2**price[v1, 1, 0][0] + 1536 * 2**price[v2, 1, 0][0] + 2**-118.1
        total, room, eta, out = rest[0] + (sample + rest[1]) / (1 - 2.0**-12), min(v1 / 64, v2 / 2) / 1183**2, (1 if r[0] == "stock" else 1 + 2.0**-13.9), []
        for form in r[10]:
            c0, pieces = masks(r, form) if form != "d" else (0, 1)
            lost[r, form] = loss(c0, x[2], r[4], r[3], eta, form != "d")
            out.append(f"{form}: " + (f"{log2(c0):.1f}, {log2(pieces):.1f}, " if c0 else "") + f"{lost[r, form]:.2f}")
            need(2 * pieces * EDGE < 2.0**-9 and pieces < 2**77.6, f"kept pieces at {name(r)}")
        print(f"   {name(r)} | {sqrt(v1 / v2):.2f} | {sqrt(omega):.3f} | {room:.1f} | 2^{log2(sample):.2f}; 2^{log2(total):.2f} | " + "; ".join(out))
        need(sqrt(v1 / v2) * smooth < width and omega > 0.01 and room > 1 and v1 < 2**32.2 and max(price[v, 1, 0][1] for v in (v1, v2)) < 13, f"Lemma F at {name(r)}")
        need(sample <= 2**-81.8 and total <= 2**-81.6, f"the sampler at {name(r)}")
    need(abs(lost[ROWS[0], "o"] - 0.51) < 0.01 and abs(log2(masks(ROWS[0], "o")[0]) + 16.1) < 0.05, "the base's loss")
    wide = widths(("ramp", 25, 25, 12, 25, 122500, 22750, 450, 0, 0, "d", 10))[0]
    narrow = loss(256 * masks(ROWS[7], "o")[0], found[7][2], 7, 4, 1)
    for kind, forms in (("Gaussian", "oa"), ("stock", "oa"), ("Gaussian", "d")):
        y = [v for (r, form), v in lost.items() if (r[0] == "stock") == (kind == "stock") and form in forms]
        print(f"   {kind} keys, forms {forms}: the loss runs from {min(y):.2f} to {max(y):.2f} bit")
    print(f"   controls: 122,500; 22,750 among 25 has the ratio {sqrt(wide[0] / wide[1]):.2f}; a spoiled sampler 2^{price[jobs[-1]][0]:.1f}; masks a sixteenth as wide lose {narrow:.1f} bits")
    need(sqrt(wide[0] / wide[1]) * smooth > width and price[jobs[-1]][0] > -92.43 and narrow > 2, "the controls")

    print("3. T | bits of the largest equation | a masked entry does not fit, per proof | field values of a block, online | terms free of calls: online; ahead")
    for t in (5, 7, 9, 11, 13, 17):
        f = t // 2
        e = lambda m: 2.0**(bits(m, t, f, 43) - 1) + 17 * comb(t - 1, f) * 2.0**(m + 43) + 2.0**32
        fit = max(log2(2 * 311) - (2.0**(bits(m, t, f, 43) - 1 - m - 43) - (2.0**-39 + comb(t - 1, f) * 2.0**-44))**2 / (2 * (8 + 1 / 6) * comb(t - 1, f)) / log(2) for m, _ in ENTRIES.values())
        field = t * 2.0**-245 + 2 * (t * (f + 1) + 2 * (f + 1)) * 19 * 2.0**-255
        free = 2.0**-219 + QS * t * 2.0**-159 + QS * 2.0**-240 + QA * f * 2.0**-169.9 + QA * 2.0**-228
        late = 2.0**-219 + QS * ((f + 1) * 2.0**-159 + 2.0**-238) + QA * (f * 2.0**-169.9 + 2.0**-230) + QS * t * 2.0**-256 + QA * 2.0**-228
        big = 2.0**129 + 2 * e(63)**2 + e(32)**2 + e(33)
        print(f"   {t} | {ceil(log2(big))} | 2^{fit:.0f} | 2^{log2(field):.2f} | 2^{log2(free):.1f}; 2^{log2(late):.1f}")
        need(big < 2.0**249 and fit < -50.5 and field < 2.0**-240 and free < 2.0**-90.5, f"sizes at {t}")
    dealt = 2.0**-219 + QS * 25 * (2.0**-159 + 2.0**-170) + QP * 25 * 2.0**-170 + QP * 12 * 2.0**-160 + QA * 12 * 2.0**-169.9 + QA * 2.0**-350
    print(f"   25, dealt | terms free of calls 2^{log2(dealt):.2f}")
    need(dealt < 2.0**-90.1, "sizes on the dealt rows")
    last = [round(((ceil(x[0] / 100 / STEP) + ceil((x[0] / 100 + 6) / STEP)) / 2 + 4096 - 128) / 256) for x in found]
    used = max(2269 + 20 * sum(ladder(v1, 1)) + 44 + 24 * (sum(ladder(v2, 1)) - 1) for r in ROWS for v1, v2 in [widths(r)[0]])
    ratio, seeds = max(sqrt(v1 / v2) for r in ROWS for v1, v2 in [widths(r)[0]]), [(r, form) for r, form in lost if form != "d"]
    f = max(r[3] for r in ROWS if "a" in r[10])
    places = (f + 1) * (345 + 128) + 2  # at most, for a pool of one series
    series = f * places * (f + 2) + (f + 1) * (f + 1) * (f + 2) + (f + 1) * (19 + 41) + 4 * (f + 2)  # deposits with their hand pads, pads over A, foldings, shared values
    print(f"4. On all rows: K* from {min(last)} to {max(last)}; V_1 under 2^{log2(max(widths(r)[0][0] for r in ROWS)):.2f}; Sample within {max(price[j][1] for j in jobs[:-1]):.1f} deviations, on at most {used:,} of 5,440 bits;"
          f" ratio of widths {ratio:.4f}; extreme scores {max(x[5] for x in found):.2f} nats")
    print(f"   on seeds: c0 from 2^{min(log2(masks(*x)[0]) for x in seeds):.2f} to 2^{max(log2(masks(*x)[0]) for x in seeds):.2f}; pieces 2^{max(log2(masks(*x)[1]) for x in seeds):.2f};"
          f" ahead: 13(f + 1) = {13 * (f + 1)}, field values of a series 2^{log2(series):.1f}")
    need(max(last) < 32 and used <= 5440 and ratio < 6.11 and 13 * (f + 1) <= 256 and series < 2**19 and QA * most / (1 - 2.0**-12) < 2**77, "the other constants")
    print("5. The ramp rows of proofs/pingo-helpers-ahead.md, Table 1, that are marked proof, at their printed levels and chains | 2^72 (Z - 1), with the cut | room to the last case | K* | bits lost")
    for r in AHEAD:
        (_, _, n, f, a), b, top, chain = r[:5], r[7] / 1e4, r[8] / 100, r[9]
        sums = lack.totals(a, f, b, margin_of(r, b))
        z, v0, v1 = (1 + 1e-5) * QA * max(lack.high(u, top) + lack.low(d, top, chain) for u, d in sums), ceil(top / STEP), ceil((top + 6) / STEP)
        word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
        room = min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP
        print(f"   {name(r)} | {z:.3f}, {z + a * QA * CUT:.3f} | {room:.2f} | {word // 256} | {loss(masks(r, 'a')[0], z, a, f, 1 + 2.0**-13.9):.2f}")
        need(z + a * QA * CUT <= 0.28 and room > 7.4 and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP and max(lack.beyond(u, 7.3) + lack.beyond(d, 7.3) for u, d in sums) < 2.0**-350, f"Table 1 of pingo-helpers-ahead.md at {name(r)}")
    print(f"   fresh inputs: 2^{82 + 1536 * log2(65 * 8185 / 8380416):.0f} at 10 bits and 2^{82 + 1536 * log2(129 * 4093 / 8380416):.0f} at 11")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
