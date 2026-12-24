"""A nonce from a short table shows the key through the score of the table (proofs/lower-bounds/joint-engines.md, section 5).

Run: python3 attacks-bounds-short-tables.py   (about three minutes on four cores)

The attempt. In units of sigma, a coordinate of the nonce is x + zeta. The tested part x comes from a table on the integers with the masses
exp(-k^2 / 16), each rounded to a multiple of 2^-bits. The points are scaled so that the variance is alpha = 0.825. The noise zeta is normal, of variance 1 - alpha,
and no step reads it. With the shift nu = c s / sigma and u = -nu / alpha, the exact test passes with chance exp(<x, u> - alpha |u|^2 / 2 - level).
The move. The coalition knows the table, so it knows the density f of x + zeta and the score psi = (f' + y f) / f, whose mean square is J.
On a pass psi(z) has the mean u J. Least squares on c* psi(z), times -alpha sigma / J, estimates s with the error alpha sigma / sqrt(49 passes J).
Controls: the plain mean of c* z on the same passes, and the same score on passes from a table of 40 bits.

Ideal: the table, the noise and the test are one box, in floating point. A seeded generator stands for the hash. One polynomial, narrower widths,
and a level that clips a tail of 2^-20. The last line scales the rule to 2^64 passes.
"""
from math import log, log2, sqrt
from multiprocessing import Pool

from scipy.special import erfcinv

from _bounds_plays import *

ALPHA, GRID = 8 / 9.7, np.linspace(-9, 9, 36001)
factor = lambda n: (2 * sqrt(2) * erfcinv(1 - 0.5 ** (1 / n))) ** 2 / TAU  # passes over (alpha sigma)^2 / J, for n coefficients at chance 1/2


def table(bits):
    k = np.arange(-31, 32)
    mass = np.rint(np.exp(-k * k / 16) / np.exp(-k * k / 16).sum() * 2.0**bits)
    mass[31] += 2.0**bits - mass.sum()
    k, mass = k[mass > 0], mass[mass > 0] / 2.0**bits
    return k * sqrt(ALPHA / (mass * k * k).sum()), mass


def score(bits):
    """psi on the grid, and J."""
    x, mass = table(bits)
    d = GRID[:, None] - x
    bump = mass * np.exp(-d * d / (2 * (1 - ALPHA))) / sqrt(2 * np.pi * (1 - ALPHA))
    f, slope = bump.sum(1), (-d / (1 - ALPHA) * bump).sum(1)
    psi = slope / f + GRID
    return psi, float((psi * psi * f).sum() * (GRID[1] - GRID[0]))


def run(job):
    drawn, read, sigma, eta, passes, seed = job
    s = np.random.default_rng(eta).integers(-eta, eta + 1, (1, N))
    (points, mass), psi = table(drawn), score(read)[0]
    longest = 1.35 * sqrt(TAU * (s * s).sum() / ALPHA) / sigma  # the longest sqrt(alpha) |u| that is served
    level = longest * sqrt(40 * log(2))
    rng, scores, plain, tried = np.random.default_rng(seed), Sums(1), Sums(1), 0
    while scores.count < passes:
        c = challenges(rng, 4096)
        shift = times(c, s)
        x, u = points[np.searchsorted(mass.cumsum(), rng.random(shift.shape)).clip(0, len(mass) - 1)], -shift / (ALPHA * sigma)
        square = ALPHA * (u * u).sum((1, 2))
        good = (square <= longest**2) & (np.log(rng.random(4096)) < (x * u).sum((1, 2)) - square / 2 - level)
        z = np.rint(sigma * (x[good] + rng.normal(0, sqrt(1 - ALPHA), x[good].shape))) + shift[good]
        scores.add(c[good], np.interp(z / sigma, GRID, psi))
        plain.add(c[good], z)
        tried += len(c)
    return scores, plain, tried, s


def play(pool, drawn, read, sigma, eta, passes):
    got = pool.map(run, [(drawn, read, sigma, eta, passes // 4, (drawn, sigma, passes, i)) for i in range(4)])
    quotient = lambda i: coefficients(sum(g[i].top for g in got) / sum(g[i].bottom for g in got))
    count = sum(g[0].count for g in got)
    return -ALPHA * sigma / score(read)[1] * quotient(0), quotient(1), count, count / sum(g[2] for g in got), got[0][3]


if __name__ == "__main__":
    print("log2 J for tables of 3, 4, 5, 6, 8, 12, 20, 40 bits:", ", ".join(f"{log2(score(b)[1]):.1f}" for b in (3, 4, 5, 6, 8, 12, 20, 40)))
    with Pool(4) as pool:
        print("1. Bits of the table; log2 J; sigma; passes; pass rate; share of s in the estimate; error over rule; share in the plain mean")
        for drawn, read, sigma, passes in ((4, 4, 1000, 20000), (4, 4, 2000, 80000), (6, 6, 1000, 60000), (8, 8, 1000, 200000), (40, 4, 1000, 20000)):
            estimate, plain, count, rate, s = play(pool, drawn, read, sigma, ETA, passes)
            j, length = score(read)[1], sqrt((s * s).sum())
            (a, error), rule = share(estimate, s), ALPHA * sigma / sqrt(TAU * count * j)
            b, spread = share(plain, s)[0], sigma / sqrt(TAU * count) / length
            check(f"{'control, drawn on 40 bits and read as ' * (drawn != read)}{read}; {log2(j):.1f}; {sigma}; {count}; {rate:.2f};"
                  f" {a:.2f} +- {error / length:.2f}; {error / rule:.2f}; {b:.2f} +- {spread:.2f}",
                  abs(a - (drawn == read)) < 3.5 * error / length and (drawn != read or abs(error / rule - 1) < 0.15) and abs(b) < 3.5 * spread)
        print("2. Rounding of a ternary polynomial at sigma = 300. Passes over (alpha sigma)^2 / J; right coefficients of 256; by the plain mean")
        unit = (ALPHA * 300) ** 2 / score(4)[1]
        for drawn, times_unit in ((4, 1.3), (4, 0.2), (40, 1.3)):
            estimate, plain, count, rate, s = play(pool, drawn, 4, 300, 1, int(times_unit * unit))
            right = [int((np.rint(e) == s).sum()) for e in (estimate, plain)]
            event = drawn == 4 and times_unit > 1
            check(f"{'' if event else 'control, too few; ' if drawn == 4 else 'control, drawn on 40 bits; '}{count / unit:.1f}; {right[0]}; {right[1]}",
                  (right[0] == N) == event and right[1] < 128)
    print("3. Scaled")
    j = log2(factor(K * N) * (0.82 * 17100) ** 2) - 64
    check(f"all coefficients round right with chance 1/2 after {factor(N):.2f} (alpha sigma)^2 / J passes for one polynomial and {factor(K * N):.2f}"
          f" for six; at sigma = 17,100, alpha = 0.82 and 2^64 passes this is J = 2^{j:.1f}", round(j, 1) == -36.4)
    done()
