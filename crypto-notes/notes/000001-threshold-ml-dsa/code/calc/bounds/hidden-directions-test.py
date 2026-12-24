"""Numbers for section 3 of proofs/lower-bounds/hidden-directions.md: the accept bit on the integers, the tail of the shift, and bytes in a session.

Run:  python3 hidden-directions-test.py

1. On the integers the projection lies on a lattice of spacing D, so each jump J of phi R moves the chance to accept by J D (1/2 - phase).
   The phases are computed for sampled key parts and challenges. We take the projection as a discrete Gaussian on that lattice, and a small case checks this exactly.
2. A walk over filtered challenges, tilted toward long shifts, estimates the length that a challenge passes with chance 2^-64, 2^-80 and 2^-100.
   Past B_max the chance to accept is clipped at 1, which moves mass (B - B_max) E[max(-x, 0) R] / M to first order.
3. A model of Rime's session with accept bits first (rime/_table.py), with cells of 9 to 12 bits and the best widths. The chance that hints fit is Rime's
   measured curve (rime/_curves.json). The model is kind to the test: Rime's steering reads the challenges, which the claim does not cover, the key part is the
   shortest hard one at the reference widths (some rows take Glaze's), and the factor of the key check is kept at all widths.
   Glaze's bytes at 8, 12, 16 and 20 signers and the variance of its rest at 17 of 25 are read from variants/glaze_costs.out, and the bytes are interpolated.
"""
import json
import re
import sys
from importlib.util import module_from_spec, spec_from_file_location
from math import comb, exp, gcd, log, log1p, log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

import numpy as np
from mpmath import mp, mpf
from numba import njit
from scipy.stats import norm

from _matched_tables import B0, tables

CALC = Path(__file__).resolve().parent.parent
N, TAU, T, FIRST, SECOND, HARD, GLAZE = 256, 49, 17, 124000, 24500, (6.3, 1.41), (7.2, 1.475)
FILTER, TWIST = 1 + 4097 / TAU ** 2, np.exp(1j * pi * np.arange(N) / N)  # the filter: squares of c c* off the centre sum to at most 64^2
longest = lambda t: 1.2 * float(B0) * sqrt(t)
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def roots(p):
    """The values of polynomials at one root of each conjugate pair of X^256 + 1."""
    return np.fft.ifft(p * TWIST, axis=-1)[..., :N // 2] * N


def challenges(rng, count, limit):
    c = np.zeros((count, N))
    np.put_along_axis(c, np.argpartition(rng.random(c.shape), TAU, axis=1)[:, :TAU], rng.choice([-1.0, 1.0], (count, TAU)), axis=1)
    x = np.abs(roots(c)) ** 2 / TAU
    keep = (x * x).mean(1) <= limit
    return c[keep], x[keep]


def key_part(rng):
    """A key part of discrete Gaussians that passes the key check, its weights at the roots in units of b0^2 T, and the bound of the check."""
    k = np.arange(-80, 81)
    while True:
        u = np.concatenate([rng.choice(k, (m, N), p=np.exp(-k * k / (2 * s * s)) / np.exp(-k * k / (2 * s * s)).sum()) for m, s in zip((5, 6), HARD)])
        power = np.abs(roots(u)) ** 2
        h = TAU * (power[:5].sum(0) / FIRST ** 2 + power[5:].sum(0) / SECOND ** 2) / float(B0) ** 2
        bound = h.mean() + 64 / TAU * h.std()
        if bound <= 1.44:
            return u, h, bound


def jumps(table, top):
    ends = np.array(table["ends"])
    return ends, table["M"] * np.minimum(1, np.exp(top * ends - top * top / 2)) * norm.pdf(ends)


def moved(ends, sizes, steps):
    """The change in the mean of R on the lattice with this many points for each unit, to first order. R is 0 between ends 2i and 2i + 1."""
    phase = np.array([float(mp.frac(mpf(e) * steps)) for e in ends])
    return float((sizes * (phase - 0.5) * (-1.0) ** np.arange(1, len(ends) + 1)).sum() / steps)


def lattices(seed, count=250):
    """Points of the projection for each unit, at the reference widths and at a second width of 24,800, for sampled key parts and challenges."""
    rng, out = np.random.default_rng([1, seed]), []
    with mp.workdps(60):
        while len(out) < count:
            u = key_part(rng)[0]
            for c in challenges(rng, 10, FILTER)[0]:
                cu = np.rint(np.fft.ifft(np.fft.fft(c * TWIST) * np.fft.fft(u * TWIST, axis=1), axis=1) / TWIST).real.astype(np.int64)
                n1, n2, g1, g2 = int((cu[:5] ** 2).sum()), int((cu[5:] ** 2).sum()), int(np.gcd.reduce(cu[:5].ravel())), int(np.gcd.reduce(cu[5:].ravel()))
                row = []
                for second, a, b in ((SECOND, 49 ** 2, 248 ** 2), (24800, 1, 25)):  # <z, W cu> = T (a <z1, cu1> + b <z2, cu2>) / (a FIRST^2)
                    shift = mp.sqrt(T * (mpf(n1) / FIRST ** 2 + mpf(n2) / second ** 2))
                    row.append(str(a * FIRST ** 2 * shift / (T * gcd(a * g1, b * g2))))
                out.append(row)
    return out[:count]


def small_case(seed, table, top):
    """Three coefficients of deviation 60 and three of 24: the exact change by convolution, the formula, and the formula on the lattice of an integer ratio."""
    rng, size = np.random.default_rng([2, seed]), 1 << 17
    while True:
        v = rng.integers(-3, 4, (2, 3))
        if np.gcd.reduce(v[0]) == np.gcd.reduce(v[1]) == 1:
            break
    product = np.ones(size, complex)
    for row, deviation, weight in zip(v, (60, 24), (4, 25)):
        z = np.arange(-14 * deviation, 14 * deviation + 1)
        for entry in row:
            mass = np.bincount(z * entry * weight % size, np.exp(-z * z / (2 * deviation ** 2)), size)
            product *= np.fft.fft(mass / mass.sum())
    steps = 14400 * sqrt((v[0] ** 2).sum() / 3600 + (v[1] ** 2).sum() / 576)
    x = ((np.arange(size) + size // 2) % size - size // 2) / steps
    r = table["M"] * np.minimum(1, np.exp(top * x - top * top / 2)) * (np.searchsorted(table["ends"], x) % 2 == 0)
    return np.array([np.fft.ifft(product).real @ r - 1, moved(*jumps(table, top), mpf(steps)), moved(*jumps(table, top), mpf(steps) / 4)]) * steps


@njit
def walk(h, seed, limit, tilts, burn, run):
    """The mean and the variance of E = mean(h x) over challenges with mean(x^2) <= limit and weight exp(tilt E), by Metropolis steps that move one sign."""
    np.random.seed(seed)
    cos, sin = np.empty((N, 128)), np.empty((N, 128))
    for p in range(N):
        for r in range(128):
            cos[p, r], sin[p, r] = np.cos(pi * p * (2 * r + 1) / N), np.sin(pi * p * (2 * r + 1) / N)
    while True:
        place, sign = np.random.permutation(N), np.where(np.random.random(TAU) < 0.5, 1.0, -1.0)
        re, im = sign @ cos[place[:TAU]], sign @ sin[place[:TAU]]
        if (((re * re + im * im) / TAU) ** 2).mean() <= limit:
            break
    now, out, a, b = (h * (re * re + im * im)).mean() / TAU, np.zeros((len(tilts), 2)), np.empty(128), np.empty(128)
    for i in range(len(tilts)):
        for step in range(burn + run):
            k, to, new = np.random.randint(TAU), np.random.randint(TAU - 1, N), 1.0 if np.random.random() < 0.5 else -1.0
            to = k if to == TAU - 1 else to
            p, q, e, square = place[k], place[to], 0.0, 0.0
            for r in range(128):
                a[r], b[r] = re[r] + new * cos[q, r] - sign[k] * cos[p, r], im[r] + new * sin[q, r] - sign[k] * sin[p, r]
                x = (a[r] * a[r] + b[r] * b[r]) / TAU
                e, square = e + h[r] * x, square + x * x
            if square <= 128 * limit and log(np.random.random()) < tilts[i] * (e / 128 - now):
                re[:], im[:], now, place[k], place[to], sign[k] = a, b, e / 128, q, p, new
            if step >= burn:
                out[i, 0] += now / run
                out[i, 1] += now * now / run
    out[:, 1] -= out[:, 0] ** 2
    return out


def tail(job):
    """The shift at each level of the tail, over the bound of the key check. The integral of the means gives ln E exp(tilt E), and a saddle point the tail."""
    seed, filtered = job
    rng = np.random.default_rng([3, seed])
    _, h, bound = key_part(rng)
    tilts, limit = np.arange(0, 1101, 12.5), FILTER if filtered else 1e9
    mean, var = walk(h / h.mean(), seed, limit, tilts, 15000, 60000).T
    free = np.concatenate([[0], np.cumsum(np.diff(tilts) * (mean[1:] + mean[:-1]) / 2)])
    bits = ((tilts * mean - free)[1:] + np.log(tilts[1:] * np.sqrt(2 * pi * var[1:]))) / log(2)
    assert bits[-1] > 100
    sampled = np.quantile(np.concatenate([challenges(rng, 20000, limit)[1] @ h / 128 for _ in range(10)]), 1 - 2.0 ** -10)
    excess = [float(B0) * sqrt(T * h.mean() / np.interp(level, bits, mean[1:])) / (2 * np.interp(level, bits, tilts[1:])) for level in (64, 80, 100)]
    return [sqrt(np.interp(level, bits, mean[1:]) * h.mean() / bound) for level in (64, 80, 100, 10)] + [sqrt(sampled / bound)] + excess


SHIFTS = [0.05 + 0.015 * i for i in range(12)]
curve = np.array([row[1:3] for row in json.loads((CALC / "rime/_curves.json").read_text()) if row[0] == 65])


def slopes(j):
    made = tables(j, SHIFTS + [longest(T)])
    return [log(made[b]["M"]) / b for b in SHIFTS], made[longest(T)]


def session(k, p, c, bits=10):
    """Bytes and rounds of a signature: k attempts, all signers accept with chance p, and up to four answered attempts each give a signature with chance c."""
    joint = np.array([comb(k, i) * p ** i * exp((k - i) * log1p(-p)) for i in range(4)] + [0])
    joint[4] = 1 - joint.sum()
    fail = joint @ (1 - c) ** np.arange(5)
    return (128 + 192 * bits * k + 48 + (k + 7) // 8 + 3680 * joint @ np.arange(5)) / (1 - fail), (3 - joint[0] + fail) / (1 - fail)


def best(job):
    """The fewest bytes over widths and cells, for sessions of 'room' times the mean number of attempts."""
    t, slope, room, key, factor = job
    found = []
    for first in range(105000, 160001, 2500):
        box = (1 - 2 * norm.sf((2 ** 19 - 196) / first)) ** 1280
        for hidden in range(18000, 28001, 250):
            c = box * norm.cdf(np.interp(hidden, curve[:, 0], norm.ppf(curve[:, 1])))
            for bits in (9, 10, 11, 12):
                nonce = hidden ** 2 - t * 4 ** (23 - bits) / 12
                if nonce > 0:
                    shift = factor * sqrt(t * TAU * (1280 * key[0] ** 2 / first ** 2 + 1536 * key[1] ** 2 / nonce))
                    p = exp(-t * shift * np.interp(shift, SHIFTS, slope))
                    found.append((*session(round(room / (p * c)), p, c, bits), 1 / (p * c), first, hidden, bits, shift))
    assert SHIFTS[0] < min(found)[-1] < SHIFTS[-1]
    return min(found)


if __name__ == "__main__":
    text = (CALC / "variants/glaze_costs.out").read_text().replace(",", "")
    row = lambda t, n: re.search(rf"^ +{t} of {n} \| [\d.]+ \|.*", text, re.M).group().split(" | ")
    rest, glaze = float(row(17, 25)[6]), {t: float(row(t, t)[2].split(";")[0]) for t in (8, 12, 16, 20)}
    fit = np.polyfit(list(glaze), np.log(list(glaze.values())), 3)
    js, sizes = (14, 11, 9, 8, 7), (8, 9, 10, 11, 12, 13, 16, 17)
    with Pool() as pool:
        made = dict(zip(js, pool.map(slopes, js, chunksize=1)))
        steps = [row for part in pool.map(lattices, range(8)) for row in part]
        tails = np.array(pool.map(tail, [(seed, True) for seed in range(16)] + [(seed, False) for seed in range(4)], chunksize=1))
        lower = tails[:16, 1].mean()
        jobs = {(j, t, room): (t, made[j][0], room, HARD, 1.2) for j in (7, 9, 11) for t in sizes for room in (1, 2)}
        jobs |= {(j, t, "tail"): (t, made[j][0], 1, HARD, 1.2 * lower) for j in (7, 9, 11) for t in sizes}
        jobs |= {(j, t, "pair"): (t, made[j][0], 1, GLAZE, 1.2) for j in (7, 9, 11) for t in sizes}
        jobs |= {(7, key, factor): (17, made[7][0], 1, [sqrt(rest) * x for x in key], factor) for key in (HARD, GLAZE) for factor in (1.2, 1.24)}
        sent = dict(zip(jobs, pool.map(best, jobs.values(), chunksize=1)))

    print(f"1. The accept bit on the integers, T = 17, {len(steps)} pairs of a key part and a challenge; log2 of the change over 1/M")
    print("    j | second width | spacing | root mean square: sampled, by uniform phases | largest seen, largest at the sampled spacings | attempts | nats over them, over 2^74")
    cell = {}
    for j in sorted(js):
        ends, size = jumps(made[j][1], longest(T))
        m = made[j][1]["M"]
        for i, second in enumerate((SECOND, 24800)):
            with mp.workdps(60):
                y, per = np.array([moved(ends, size, mpf(row[i])) for row in steps]), np.array([1 / float(row[i]) for row in steps])
            rms, uniform, count = log2((y * y).mean()) / 2, log2((per ** 2).mean() * (size ** 2).sum() / 12) / 2, 64 + T * log2(m)
            cell[j, i] = c = (rms, uniform, log2(per.max() * size.sum() / 2), 2 * rms - log2(2 * (m - 1)))
            print(f"   {j:2d} | {second} | {log2(per.mean()):.1f} | {rms:.1f}, {uniform:.1f} | {log2(np.abs(y).max()):.1f}, {c[2]:.1f} | {count:.1f} | {count + c[3]:.1f}, {74 + c[3]:.1f}")
    check("the phases are uniform: both roots of mean squares agree within 0.1 bit", all(abs(c[0] - c[1]) < 0.1 for c in cell.values()))
    check("j = 7 to 11: about 2^-39 and 2^-28 in root mean square, and at most 2^-36 and 2^-25 at the sampled spacings", all(round(c[0]) == (-39, -28)[i] and c[2] < (-36, -25)[i] for (j, i), c in cell.items() if j < 14))
    check("over 2^74 attempts at j = 7 and 8: about 2^-4 and 2^18 nats", all(abs(74 + cell[j, i][3] - (-4, 18)[i]) < 0.75 for j in (7, 8) for i in (0, 1)))
    small = np.array([small_case(seed, made[7][1], longest(T)) for seed in range(24)])
    spread, off = sqrt((small[:, 0] ** 2).mean()), np.abs(small[:, 1:] - small[:, :1])
    print(f"   small case, 24 shifts, change over the spacing: root mean square {spread:.3f}; largest gap to the formula {off[:, 0].max():.4f}; mean gap on the wrong lattice {off[:, 1].mean():.2f}")
    check("control: the formula returns the exact change in six dimensions, and not on the wrong lattice", off[:, 0].max() < 0.01 * spread and off[:, 1].mean() > spread)

    print("\n2. The shift that a filtered challenge passes with a small chance, under the bound of the key check; 16 key parts, least, mean and most")
    x, top, m = np.linspace(-12, 0, 120001), longest(T), made[11][1]["M"]
    left = (-x * norm.pdf(x) * np.exp(top * x - top * top / 2) * (np.searchsorted(made[11][1]["ends"], x) % 2 == 0)).sum() * (x[1] - x[0])
    for i, level in enumerate((64, 80, 100)):
        gain = 100 * (1 - tails[:16, i])
        print(f"   2^-{level}: {gain.min():.1f}%, {gain.mean():.1f}%, {gain.max():.1f}%; with no filter, on 4 of them: {100 * (1 - tails[16:, i]).mean():.1f}%; "
              f"log2 of the clipped mass over the attempts of j = 11: {64 + T * log2(m) - level + log2(tails[:16, 5 + i].mean() * left):.0f}")
    check("about 5% at 2^-64 and 4% at 2^-80", [round(100 * (1 - tails[:16, i].mean())) for i in (0, 1)] == [5, 4])
    check("control: at 2^-10 the walks return the quantile of 200,000 drawn challenges within 0.2%", np.abs(tails[:, 3] / tails[:, 4] - 1).max() < 0.002)
    check("control: with no filter the shift at 2^-100 passes the bound", tails[16:, 2].mean() > 1 > tails[:16, 2].max())
    print("   attempts at T = 17 with B_max lower by the mean at 2^-80, j = 7, 9, 11: " + ", ".join(f"{exp(T * longest(T) * lower * np.interp(longest(T) * lower, SHIFTS, made[j][0])):.0f}" for j in (7, 9, 11)))

    print("\n3. kB that a signer sends for a signature, T of T for T = " + ", ".join(map(str, sizes)))
    spec = spec_from_file_location("table", CALC / "rime/_table.py")
    rime = module_from_spec(spec)
    spec.loader.exec_module(rime)
    gaps = [[session(r.more[0], r.M ** -r.t, r.c, bits)[0] / r.session("flags")[2] - 1 for bits in (10, 11)] for r in rime.rows("STOCK_65")]
    check("control: the session returns Rime's rows at 10 bits, and not at 11", gaps != [] and all(abs(a) < 1e-9 and b > 0.04 for a, b in gaps))
    print("   Glaze, read at 8, 12, 16 and 20         " + " ".join(f"{exp(np.polyval(fit, t)):7.0f}" for t in sizes))
    cross = {}
    for name, room in (("one signature in the mean", 1), ("Rime's rule, two in the mean", 2), ("one, B_max at the tail 2^-80", "tail"), ("one, on Glaze's key pair", "pair")):
        for j in (7, 9, 11):
            over = [log(sent[j, t, room][0] / 1000) - np.polyval(fit, t) for t in sizes]
            cross[j, room] = np.interp(0, over, sizes)
            print(f"   {name:28s} j = {j:2d}   " + " ".join(f"{sent[j, t, room][0] / 1000:7.0f}" for t in sizes) + f" | passes Glaze at {cross[j, room]:.1f}")
    for j in (7, 9, 11):
        whole = [4.416 * exp(t * longest(t) * np.interp(longest(t), SHIFTS, made[j][0])) for t in sizes]
        print(f"   attempts times 4,416 B       j = {j:2d}   " + " ".join(f"{x:7.0f}" for x in whole) + f" | passes Glaze at {np.interp(0, [log(x) - np.polyval(fit, t) for x, t in zip(whole, sizes)], sizes):.1f}")
    for j in (7, 9, 11):
        print(f"   j = {j:2d}, one in the mean, rounds, attempts, widths and bits at T = 9, 13, 17: " + "; ".join("{1:.1f}, {2:.0f}, {3}, {4}, {5}".format(*sent[j, t, 1]) for t in (9, 13, 17)))
    for key in (HARD, GLAZE):
        print(f"   17 of 25, j = 7, a rest of variance {rest} times the pair {key}, factors 1.2 and 1.24: " + ", ".join(f"{sent[7, key, factor][0] / 1e6:.0f} MB" for factor in (1.2, 1.24)))
    near = lambda j, printed: all(abs(sent[j, t, 1][0] / 1000 / x - 1) < 0.02 for t, x in zip((9, 13, 17), printed))
    check("T = 9, 13, 17: 58, 355, 2,900 kB at j = 7; 92, 820, 9,800 at j = 9; 143, 1,700, 29,000 at j = 11", near(7, (58, 355, 2900)) and near(9, (92, 820, 9800)) and near(11, (143, 1700, 29000)))
    check("j = 9 and 11 pass Glaze between 8 and 11 signers in all four forms", all(8 < cross[j, room] < 11 for j in (9, 11) for room in (1, 2, "tail", "pair")))
    check("17 of 25, j = 7, with the factor 1.24 of a check on whole keys: over 100 MB", sent[7, HARD, 1.24][0] > 1e8)
    sys.exit(1 if failed else 0)
