"""Windows at full size, on values (proofs/cores-circulant.md, Table 5). circulant_inputs.py runs it.

An attempt has 1,536 places on the lines of a printed code, a stock s2 and a challenge with 49 entries. All dealers are honest, the adders of rule 3 run on whole words, and no message is formed.
One sample of attempts is read under several windows. A release is an attempt with psi' in the window at all places, and it is false if a lift is not psi' + 16 c s2.
Chances that are too small for a run are computed from the spread of a lift around its cell and of c s2, for honest dealers and beside f cheaters who put their numbers at the top of their cells, as dealt values allow.
"""
from functools import cache
from math import log2

import numpy as np

from _circulant_parts import NAMED, Q, chain, ranges, shape, whole
from _fips204 import centre, intt, ntt, sample_in_ball

larger = lambda R: np.minimum(R + R // 1023, (1 << 23) - 1)
places = lambda a, count: np.asarray(a).reshape(len(a), count, -1).transpose(1, 2, 0).reshape(count, -1)[:, :1536]      # lines by groups to attempts by places


def on_cores(c, b, g, cases):
    """Residues x, lifts, the range of each output and the low digits of the sum of indices, with J on a grid of nine bits at r = 11."""
    xi = g.integers(0, Q, (c["t"] * c["M"], cases))
    index = np.array(chain(c, list(((-xi % 16) << b) + (larger(xi) >> 23 - b)), b + 4))
    J, U = g.integers(0, 512, index.shape) * 4, g.integers(0, 16, index.shape)
    x = (whole(c) @ xi + 16 * 4092 * J) % Q
    return x, (x + Q * ((U - x) % 16) - Q * ((index + (J << b - 7) >> b) + U) + 8 * Q) % (16 * Q) - 8 * Q, [(up, down + 16) for up, down in ranges(c, b)], (index + (J << b - 7)) % (1 << b)


def rounding(c, b, g, cases):
    """The same for the secret rounding with late inputs."""
    M, k, E = c["M"], c["k"], whole(c)
    X, point = g.integers(0, 16 * Q, (c["t"] * M, cases)), g.integers(0, 16 * Q, (k * M, cases))
    shift = point.copy()
    for a in range(1, k):
        shift[a * M:(a + 1) * M] -= E[a * M:(a + 1) * M, :a * M] @ shift[:a * M]
    total = (E @ X + point) % (16 * Q)
    X[:k * M] = (X[:k * M] + shift) % (16 * Q)
    index = np.array(chain(c, list((X // Q << b) + (larger(X % Q) >> 23 - b)), b + 4))
    return total % Q, (total - Q * (index >> b) + 8 * Q) % (16 * Q) - 8 * Q, [((w - 1) * -(-Q >> b) + w, w) for w in shape(c)["weight"]], index % (1 << b)


def windows(form, c, b, count=4000, step=250):
    """For each window the releases and the false ones among them. Then the places with a false lift and psi' in the lower and in the upper half of [0, q),
    and for each output the mean and the deviation of a lift less the start of its cell."""
    g, cell, m = np.random.default_rng(b), -(-Q >> b), 16 * 196
    groups, s2, out, ends = -(-1536 // (c["k"] * c["M"])), ntt(g.integers(-4, 5, (6, 256))), np.zeros((5, 2), dtype=np.int64), np.zeros(2)
    for _ in range(count // step):
        x, lift, r, low = form(c, b, g, groups * step)
        above = (lift - low * Q / 2 ** b).reshape(c["k"], -1)
        x, lift, (up, down) = places(x, step), places(lift, step), (np.tile(np.repeat(y, c["M"]), groups)[:1536] for y in zip(*r))
        cs = 16 * centre(intt(ntt([sample_in_ball(g.bytes(48)) for _ in range(step)])[:, None] * s2 % Q)).reshape(step, -1)
        psi = (x - cs) % Q
        false = lift != psi + cs
        for i, (lo, hi) in enumerate(((up + m, down + m), (up + m - 2 * cell, down + m - 2 * cell), (m, m), (up, down), (0, 0))):
            inside = ((lo <= psi) & (psi < Q - hi)).all(1)
            out[i] += inside.sum(), (inside & false.any(1)).sum()
        ends += (false & (psi < Q // 2)).sum(), (false & (psi >= Q // 2)).sum()
    return out, ends, list(zip(above.mean(1), above.std(1)))


def spread(b, nc, free, fixed, drift):
    """A lift less the start of its cell: values and chances. A number with an entry in free lies above its index by a uniform part of a cell, and fixed sums the entries of numbers at the top of their cells.
    On cores J lowers a lift by less than drift = 16."""
    k, mass = 2 ** (23 - b), np.ones(drift) / drift
    for e in map(abs, free):
        mass = np.convolve(mass, (np.arange(e * (k - 1) + 1) % e == 0) / k)
    return (sum(e for e in free if e < 0) + fixed) * (k - 1) - drift + 1 + nc * Q / 2 ** b + np.arange(len(mass)), mass


def chance(c, b, lo, hi, drift=1, cheat=()):
    """log2 of the mean count of places with a false lift and lo <= psi' < q - hi, where lo and hi hold a value for each output and cheat lists the positions of cheaters."""
    mass, cell, E, nc = np.ones(1), Q / 2 ** b, whole(c), shape(c)["nc"]
    for _ in range(49):
        mass = np.convolve(mass, np.ones(9) / 9)
    tail = np.append(np.cumsum(mass[::-1])[::-1], 0)
    over = lambda x: tail[np.clip(np.floor(x / 16).astype(int) + 197, 0, 393)]      # the chance that 16 c s2 exceeds x

    @cache
    def line(a, free, fixed):
        lift, p = spread(b, nc[a], free, fixed, drift)
        return sum(p @ (over(lift + i * cell + hi[a]) + over(lo[a] - lift + (i + 1) * cell - 1)) for i in range(60))
    bad = np.isin(np.arange(E.shape[1]) % c["M"], cheat)
    return log2(1536 / 2 ** b * np.mean([line(l // c["M"], tuple(sorted(row[~bad & (row != 0)])), int(row[bad].sum())) for l, row in enumerate(E)]))


def both(c, b, lo, hi, drift=1):
    """The figure for honest dealers, and the largest one over 60 sets of f cheaters."""
    g = np.random.default_rng(0)
    return "%.0f, %.0f" % (chance(c, b, lo, hi, drift), max(chance(c, b, lo, hi, drift, g.choice(c["M"], c["f"], replace=False)) for _ in range(60)))


def minus(c):
    """The code with a minus at each output. For the two codes below the matrix (I | G) becomes (I | -G), so it keeps its ranks."""
    return dict(c, steps=[x[:3] + [-1, 0] if n + c["t"] in c["outs"] else x for n, x in enumerate(c["steps"])])


def run(check):
    m, worst, off, far = 16 * 196, 0, 0, [Q // 2] * 4
    for text, form, name, b in (("cores", on_cores, "17,8:4,9,15", 18), ("cores", on_cores, "25,12:2,5,9", 18), ("the rounding", rounding, "17,8:2,6,9b", 15), ("the rounding", rounding, "25,12:2,6,11b", 16),
                                ("the rounding with a minus at each output and ranges from the weight", rounding, "25,12:2,6,11b", 16)):
        c = minus(NAMED[name]) if "minus" in text else NAMED[name]
        (x, ends, above), drift = windows(form, c, b), 16 if form is on_cores else 1
        for got, lo, hi in zip(ends, ([0] * 4, far), (far, [0] * 4)):
            want = 4000 * 2 ** chance(c, b, lo, hi, drift)
            worst = max(worst, abs(got - want) / want ** 0.5)
        for (mean, deviation), row, nc in zip(above, whole(c)[::c["M"]], shape(c)["nc"]):
            lift, p = spread(b, nc, row[row != 0], 0, drift)
            off = max(off, abs(mean - p @ lift), abs(deviation - (p @ (lift - p @ lift) ** 2) ** 0.5))
        check("%s, code %s, b = %d, 4000 attempts, false releases of all releases: whole range and margin %d of %d; both ends two cells short %d of %d; no range %d of %d; no margin %d of %d; a window of all residues %d of %d"
              % (text, name, b, *x[:, ::-1].ravel()), x[0, 0] > 0 == x[:3, 1].sum() and x[4, 1] > 0 and (form is rounding or x[3, 1] > 0))
    check("control: the computed mean and deviation of a lift in its cell lie within %.1f points of each run, and the computed count of false lifts at each end of a window of all residues within %.1f standard errors" % (off, worst), off < 4 and worst < 3)
    print("Computed with the whole margin: log2 of the mean count of places with a false lift inside the window in one attempt, for honest dealers and beside f cheaters with numbers at the top of their cells")
    print("   cores, no range: " + "; ".join("%s at b = %d %s" % (x, b, both(NAMED[x], b, [m] * 4, [m] * 4, 16)) for x, b in (("17,8:4,9,15", 18), ("25,12:2,5,9", 18), ("25,12:2,5,9", 17), ("25,12:2,6,11b", 17))))
    for x, b in (("17,8:2,6,9b", 15), ("25,12:2,6,11b", 16)):
        up, down = ([y + m for y in r] for r in zip(*rounding(NAMED[x], b, np.random.default_rng(0), 1)[2]))
        print("   the rounding, %s at b = %d: no range %s; a minus at each output %s" % (x, b, both(NAMED[x], b, [m] * 2, [m] * 2), both(minus(NAMED[x]), b, up, down)))
    print("   the rounding, lines of weight 19 and 17 under the range of weight 13, which 25,12:1,4,6b has, at b = 16: " + both(NAMED["25,12:2,6,11b"], 16, [m + 12 * 128 + 13] * 2, [m + 13] * 2))
