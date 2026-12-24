"""The key check of the pooled pick with no dealer (ideas/test-hidden/glaze-pooled-keys.md): the share of refused keys with a check ahead, the tail with no check (spared), and the chance of two refusals and the count eta of guesses with a late check.

Run: python3 pick_keys_check.py   (about three minutes on two cores)
Control: with its mean lowered by 5%, each row misses its bound."""
from multiprocessing import Pool

from _pick_keys_design import *
from _pick_keys_late import *

LESS, MORE, USUAL, WIDE = (0.7, 0.45), (1.0, 0.663), (0.4, 5.4), (0.55, 7)
ROWS = ((31, 17, 25, 4, LESS, "ahead", USUAL, 107500, 22600, 7500), (32, 17, 25, 3, LESS, "ahead", USUAL, 107500, 22850, 8684), (33, 17, 25, 2, LESS, "ahead", USUAL, 107500, 22750, 11842),
        (34, 17, 25, 4, LESS, "late", USUAL, 107500, 22800, 11842), (35, 17, 25, 3, LESS, "late", USUAL, 112500, 24750, 11842), (36, 17, 25, 4, LESS, "spared", USUAL, 110000, 23650, 14342),
        (37, 17, 25, 3, LESS, "spared", USUAL, 112500, 24150, 16316), (38, 17, 25, 2, LESS, "spared", USUAL, 110000, 23700, 22895), (39, 17, 25, 4, LESS, "spared", WIDE, 110000, 23900, 10790),
        (40, 17, 25, 3, LESS, "spared", WIDE, 112500, 24500, 12105), (41, 13, 19, 3, LESS, "ahead", USUAL, 102500, 21300, 6022), (42, 13, 19, 3, LESS, "spared", WIDE, 107500, 22600, 8775),
        (43, 17, 25, 4, MORE, "ahead", USUAL, 110000, 24000, 14342), (44, 17, 25, 3, MORE, "ahead", USUAL, 112500, 24500, 16316))


def job(x):
    no, T, N, h, rho, mode, caps, dev1, dev2, mean = x; row = grouped(T, N, h, rho, dev1, dev2, caps); every = log2(N * comb(N - 1, T - 1)); seen = (row.reserve, mean / row.mu, row.v(mean))
    if mode == "ahead":
        share = lambda m: sum(2 ** (split(row, lambda t: ratios(row, m, t)[:, i], 1., every + 14, no + i)[0] + every) for i in (0, 1))
        a, b = share(mean), share(round(0.95 * mean))
        return seen, "a share of %.4f of the keys fails; control %.2g" % (a, b), a < 0.015 < b
    d, low = fail(row, mean), fail(row, round(0.95 * mean))
    if mode == "spared":
        return seen, "delta 2^%.1f, all honest rests 2^%.1f; control 2^%.1f" % (d, d + log2(row.rests), low + log2(row.rests)), d + log2(row.rests) < -92.1 < low + log2(row.rests)
    both = lambda y: np.logaddexp2.reduce([c + max(2 * y / (1 + r), -199) for c, r in pairs(row.key)]); e = eta(row, mean)[2]
    return seen, "delta 2^%.1f, pairs 2^%.1f, eta %.2f (%.2f bits), some rest fails with 2^%.0f; control, pairs 2^%.1f" % (d, both(d), e, log2(e), d + every, both(low)), both(d) < -92.1 < both(low) and e < 10.01


if __name__ == "__main__":
    with Pool(2) as pool:
        out = pool.map(job, ROWS, 1)
    for x, (seen, text, holds) in zip(ROWS, out):
        print("%s %d; %d of %d, h = %d; %s; %s; caps %s; %d, %d; mean %d, reserve %d, %.3f mu, v %.4f: %s" % ("ok  " if holds else "FAIL", *x, *seen, text))
    raise SystemExit(0 if all(x[2] for x in out) else 1)
