#!/usr/bin/env python3
"""The nonce on a grid on rows of a menu (proofs/glaze-menu.md, the section on the grid): steps with a longer gap at the wrap, words, rows, prices and rivals.
Run: python3 glaze_menu_grid.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about ten minutes on two cores)
kB sent; received by one party (mean rounds). Controls: printed bytes, a printed union bound and printed prices return, and a longer step, coarser counts and a wrap read as one fail.
"""
import random
from multiprocessing import Pool

import glaze_grid_integers as words
from _glaze_menu_grid import *
from glaze_joined_rows import check, failed

C, fix, mul, power = words.C, words.fix, words.mul, words.power


def chances(c, b, leaf, n, side, gap=None):
    """chances() of glaze_grid_integers.py with the gap d + r at the wrap."""
    (h, top, step, _), d, r = leaf, Q // n, gap or Q % n
    u = words.word(c + (b << C))
    u -= (mul(u, fix(mp.mpf(1) / Q, 148), 148 + C) * Q) << C
    i = mul(u + (d << C - 1), fix(mp.mpf(1) / d, 138), 138 + C)
    f = u - ((i * d + i // n * (Q % n)) << C)
    i, fh, unit = i % n, mul(f, h, C + 30), power(2 * d * r * h >> 42) >> 1
    rising = 2 * i >= n
    steps = min(n - i if rising else i + 1, side + 1)
    wrap = power(((2 * steps * d + r) * r * h >> 42) + ((-fh if rising else fh) * r >> 11)) >> 1
    out, one, reach = [top * power(mul(fh, f, C + 12)) >> 128], 1 << 127, []
    runs = [[out[0], power((d * d * h >> 42) - (s * d * fh >> 11) + (1 << 104)), 0] for s in (1, -1)]
    for t in range(1, side + 1):
        for s, run in zip((1, -1), runs):
            here = t == steps and rising == (s == 1)
            run[0] = run[0] * (run[1] * (wrap if here else one) >> 127) >> 127
            run[1] = (run[1] * step >> 127) * (unit if here else one) >> 127
            run[2] += here * (Q % n)
            out.append(run[0])
            reach.append(s * (t * d + run[2]))
    return i, f, out, [0] + reach


def in_words(r, cells, shape, gap=None, seed=1):
    words.rnd, rng = random.Random(seed), np.random.default_rng(seed)
    words.chances = lambda *a: chances(*a, gap)
    k = words.Key(r, cells, *words.rest(r, rng, shape))
    g, y, b = words.step_one(k, rng)
    for j in range(len(cells)):
        b[j][:64] = [words.rnd.choice([0, Q - 1, Q - 40]) for _ in range(64)]
    logs = words.step_two(k, g, y, b, lambda: words.rnd.getrandbits(128))
    on = all((b[j][p] + v - i * (Q // c)) % Q == 0 for j, c in enumerate(cells) for p, _, v, i, _, _ in logs[j])
    return k.passes and on, k.sum / 2 ** 120, words.errors(k, g, y, logs)


class Coarse(Menu):
    """Plain rounding to 1,536 cells, or to 2,048, and to 512 on the centred row."""
    __slots__ = ()
    variances = property(lambda r: Menu.variances.fget(r)[:2] + (Fraction(r.dev0 ** 2, r.signers) - Fraction(16368 ** 2, 12) - 256,))


def coded(dual, n, each):
    """Bits saved at a place if indices have parities in a code of length n whose dual has these weights, at an equal sum of caps and with independent places."""
    def excess(x, dual):
        t0, t1 = 1 + 2 * sum(exp(-x * i * i) for i in range(1, 6)), 2 * sum(exp(-x * (i + 0.5) ** 2) for i in range(6))
        return log(sum(a * t0 ** (n - w) * t1 ** w for w, a in dual.items())) / n - each
    at = lambda dual: optimize.brentq(excess, 1, 60, args=(dual,))
    return log2(sum(dual.values())) / n - log2(at(dual) / at({0: 1})) / 2


price = lambda r: (lambda x: x["again"] + x["often"])(cells_of(r, first=(18, 22, 26), sure=()))
shown = lambda x: "; ".join(map(show, x))


def job(x):
    return conditions(*x[1:])


if __name__ == "__main__":
    print("1. Steps")
    points = lambda n, d, q: np.array([i % n * d + i // n * q for i in range(-6 * n, 7 * n)])
    weight = lambda p, d, v, q: max(d * stats.norm.pdf(p - c, scale=sqrt(v)).sum() for c in np.linspace(0, q, 4000))
    check(all(weight(points(5, 12, q), 12, 36, q) <= exp(grid.cap(0.25)) for q in range(61, 72)) and weight(points(5, 13, 63), 13, 36, 63) > exp(grid.cap(36 / 169)),
          "five points of step 12 keep the weights under 1 + theta modulo 61 to 71; control, the step rounded up passes it")
    inside = max(max((Q - 1) // 16 // (Q // n) + 1 - n / 16 for n in COUNTS), 0)
    fresh, rate = lambda k: 14 + 10 * log2(512 * k + 1) + 256 * (k - 1) * log2(1 / 16 + inside / 682), (1 - 64 / Q) ** 2048
    check(inside <= 1.01 and fresh(6) < -4900 and fresh(8) < -6900 and 512 * log2(1 - rate / 2) < -499 and 256 * log2(1 - rate / TRIES) < -212,
          "%d counts; a cell holds N/16 + %.3f points at most; a string is an input with chance 2^%.0f and 2^%.0f; the rate keeps %.4f; 512 tries of the simulator fail at 2^%.1f and 256 of a signer at 2^%.1f"
          % (len(COUNTS), inside, fresh(6), fresh(8), rate, 512 * log2(1 - rate / 2), 256 * log2(1 - rate / TRIES)))
    parts = [-79.9 + 9.8, -99 + 19.5 + 3 + 1.5 + 0.2, -59 - 28.2 + 16 + 1.5, -99 + 7 + 16 + 2.9 + 1.5, -74 - 12 + 6 + 2.9 + 1.5, -74 + 5.5 - 10.2, -78 + 5.9 + 3 + log2(7)]
    check(log2(sum(2.0 ** x for x in parts)) < -65, "the bounds on the centres sum to 2^%.1f at the wider ranges" % log2(sum(2.0 ** x for x in parts)))
    print("2. Words of 128 bits. row, rest | sum of m' | log2 errors: centres; variances; summed logarithms")
    for (_, r, cells), shape in [(x, "plain") for x in GRIDDED] + [(GRIDDED[1], "floor"), (GRIDDED[-1], "floor")]:
        ok, s, e = in_words(r, cells, shape)
        check(ok and e[3] and e[0] < -68 and e[1] < -76 and e[2] < -60, "%d, %s | %.3f | %.1f; %.1f; %.1f" % (r.no, shape, s, *e[:3]))
    e = in_words(*GRIDDED[0][1:], "plain", gap=1)[2]
    check(e[2] > -20, "control: with the factors for a gap of one the logarithms err by 2^%.1f" % e[2])
    with Pool(int(os.environ.get("WORKERS", 2))) as workers:
        jobs = workers.map(job, GRIDDED, 1)
    print("3. row | deviations | B; m_1; slack / 10^6; D_0 | level; chain; block | counts; bytes | mu; eps; loss, bits | a key fails the check; the leaf condition | sum of caps: mean; quantile 0.999 | ln M' | points a side; log2 of an attempt; of kappa'")
    for (_, r, cells), x in zip(GRIDDED, jobs):
        check(not x["fails"] and x["loss"] < 0.5 and x["lower"] > r.opt.mu, "%d %s | %d; %d; %d | %.5f; %d; %d; %g | %.3f; %d; %d | %s; %d | %.3f; %.1f; %.3f | %.4f; %s | %.2f; %.2f | %.3f | %d; %.1f; %.2f %s" % (
            r.no, r.name, r.dev1, r.dev2, r.dev0, r.b5 / 1e5, r.m1, r.slack // 10 ** 6, r.d0 / 1e4, r.level / 1e3, r.chain, r.k, " ".join(map(str, cells)), r.cells, x["z"], x["ripple"][0], x["loss"], x["key"][0],
            "%.4f" % x["union"] if x["union"] > 2e-4 else "under 0.0002", x["mean"], x["top"], x["sim"], x["side"], x["attempt"], x["kappa"], x["fails"] or ""))
    old, (_, r, cells) = grid.GRID[213], GRIDDED[0]
    less = tuple(COUNTS[COUNTS.index(n) - 1] for n in cells)
    seen = old.rests * split(old, grid.CELLS[213], 2e-4 / old.rests)[0], r.rests * split(r, less, 1e-3 / r.rests)[0]
    check(row_bytes(grid.CELLS[213]) == 1891 and seen[0] <= 0.002 and seen[1] > 0.01, "controls: row 243 has 1,891 bytes and fails with %.4f (printed: under 0.002); the next lower counts on row %d fail with %.2g" % (seen[0], r.no, seen[1]))
    print("4. row | with cells of 11 bits, at the better of two blocks: first signature within 18; 22; 26 rounds; later within 7.5; 10 | on the grid | change within 22 and within 7.5, %: sent; both ways | millions of weights for a first signature")
    by = {y.no: y for y in ROWS}
    check(shown(price(lift(by[44])))[:48] == "594; 361 (17.5); 485; 317 (21.9); 452; 308 (25.7", "control: row 44 returns %s" % shown(price(lift(by[44]))))
    for (b, r, cells), x in zip(GRIDDED, jobs):
        u, v = [min(c, key=lambda y: sum(y["cost"])) for c in zip(price(b), price(b._replace(k={2: 29, 6: 9}.get(r.no, r.k))))], price(r)
        print("%d | %s | %s | %s | %.0f" % (r.no, shown(u), shown(v), ", ".join("%+.1f; %+.1f" % (100 * v[i]["cost"][0] / u[i]["cost"][0] - 100, 100 * sum(v[i]["cost"]) / sum(u[i]["cost"]) - 100) for i in (1, 3)),
                                            v[1]["attempts"] * TRIES / x["rate"] * 256 * r.fmt.k * x["points"] / 1e6))
    b, r, cells = GRIDDED[0]
    print("5. Rivals and further steps on row %d" % r.no)
    for n in (2048, 1536):
        y = Coarse(*lift(b, noise=Fraction(((Q - 1) // n) ** 2, 12) + 256, cells=row_bytes((n,) * 5 + (512,))))
        print("plain rounding, %d cells and 512 on the centred row: %s" % (n, shown(price(settle(y)))))
    ham = {w: a for w in range(0, 33, 2) for a in [sum(c * sum((-1) ** j * comb(v, j) * comb(32 - v, w - j) for j in range(w + 1)) for v, c in ((0, 1), (16, 62), (32, 1))) // 64] if a}
    codes = (("one parity on 4", {0: 1, 4: 1}, 4), ("E8", {0: 1, 4: 14, 8: 1}, 8), ("length 16, five checks", {0: 1, 8: 30, 16: 1}, 16),
             ("self-dual, 32", {0: 1, 8: 620, 12: 13888, 16: 36518, 20: 13888, 24: 620, 32: 1}, 32), ("first order, 32", ham, 32))
    gains = [(name, coded(dual, n, jobs[0]["mean"] / 1536)) for name, dual, n in codes]
    again = [coded(dual, n, log(1 / 0.16) / 2048) for _, dual, n in codes]
    check(all(abs(again[i] - x) < 0.02 for i, x in ((1, 0.28), (3, 0.45), (4, 0.40))), "coded grids with independent places save, in bits: %s; control, at a chance to keep of 0.16 on 2,048 places %.2f, %.2f and %.2f (printed 0.28, 0.45 and 0.40)"
          % (", ".join("%s %.2f" % x for x in gains), again[1], again[3], again[4]))
    base = price(r)
    for name, g in gains:
        v = price(lift(r, cells=round(r.cells - 192 * g)))
        print("%s: %s; both ways %+.1f%% and %+.1f%%" % (name, shown(v), *(100 * sum(v[i]["cost"]) / sum(base[i]["cost"]) - 100 for i in (1, 3))))
    lam = spectra(values(np.random.default_rng(3).standard_normal((400, 2, 11, 128), np.float32), r), r)
    f = lam[..., None, :]
    for _ in range(4):
        h = f.shape[-1] // 2
        a, c = f[..., :h], f[..., :h - 1:-1]
        f = np.concatenate([(a + c) / 2, 2 * a * c / (a + c)], -2)
    print("a proposal with independent places on blocks of 16 is kept with chance exp(-%.0f)" % np.log(f.max(-1, keepdims=True) / f).sum((-1, -2, -3)).mean())
    print("all conditions and controls hold" if not failed else "A CONDITION OR A CONTROL FAILS")
    sys.exit(1 if failed else 0)
