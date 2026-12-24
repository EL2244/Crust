#!/usr/bin/env python3
"""The prices of the joined form of Glaze on a key on small groups: the rows, the levers on top of them, and the key.
Run: python3 glaze_groups_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

All prices are kB sent; kB received, for each party and later signature, with the pool, by the count of glaze_joined_prices.py.
The times of part 3 are rough, at the units of _check_units.py, for one table of all copies.
Controls: the count returns the printed prices of the joined form, of the tossed proof, of the grid and of the five rounds.
"""
import _glaze_grid as grid
import _glaze_joined as joined
import glaze_tossed_sizes as tossed
import group_keys_key as gk
import small_pool_prices as small
from _glaze_groups import *
from glaze_joined_prices import both, price

show = lambda x: "%.0f; %.0f, %.1f" % (x["sent"], x["got"], x["rounds"])
LAYOUT = tossed.best("I", 13)
added = lambda r: QA * max(tossed.mass(r, h) * ((r.signers - h) * 2.0 ** LAYOUT["test"] + 2.0 ** LAYOUT["call"]) for h in r.honest)


def on_grid(r):
    """An estimate: the bytes of an image are read from the rows on the grid at the same deviation, and the level falls with the rounding noise."""
    seen = sorted((float(x.variances[1]), grid.row_bytes(grid.CELLS[n])) for n, x in grid.GRID.items() if x.fmt == r.fmt)
    mean = lambda v: r.fmt.l * r.widths[0] ** 2 / v[0] + r.widths[1] ** 2 * ((r.fmt.k - 1) / v[1] + 1 / v[2])
    free = [float(x) for x in grid.Grid.variances.fget(r)]
    less = sqrt(mean(free) / mean([float(x) for x in r.variances]))
    return r._replace(level=round(r.level * less)), float(np.interp(log(free[1]), np.log([a for a, _ in seen]), [b for _, b in seen])) - 352 * r.fmt.k


def gridded(r, f, k=None):
    g, less = on_grid(r)
    x = f(g, k or r.k)
    return dict(x, sent=x["sent"] + x["attempts"] * less / 1e3, got=x["got"] + less / x["passes"] / 1e3)


plain, toss = lambda r, k: price(r, k=k), lambda r, k: tossed.tossed_price(r, LAYOUT, k)


def first(r, form):
    """MB sent and received for a first signature, on the least pool that signs with chance 0.99."""
    pool_, (own, blocks) = small.whole(r, form, small.enough(r, 1)), small.signing(r)
    return tuple((a + b) / 1e6 for a, b in zip(pool_, own))


if __name__ == "__main__":
    old = {r.no: r for r in joined.ROWS + joined.NARROWER}
    seen = [plain(old[203], 18), plain(old[221], 9), toss(old[203], 18), gridded(old[203], plain), gridded(old[221], plain)]
    printed = [(151, 466), (85, 435), (142, 319), (141, 465), (80, 434)]
    made = gk.generation(25, 3, 736 * 8 + 32, 736 * 7 * 8)
    ok = all(abs(x["sent"] / a - 1) < 0.015 and abs(x["got"] / b - 1) < 0.01 for x, (a, b) in zip(seen, printed)) and abs(seen[2]["got"] / 466 - 1) > 0.02 and round(made[0] / 1e3) == 98
    print("controls: %s (printed %s); key generation on triples %.0f; %.0f kB (printed 98; 356): %s"
          % (" | ".join(map(show, seen)), " | ".join("%d; %d" % x for x in printed), made[0] / 1e3, made[1] / 1e3, "within 1.5%" if ok else "MISSED"))
    print("1. row | kB sent; received | rounds | attempts prepared | format passes | a pool: attempts; MB sent; received; signatures | the row on replicated pieces; change of bytes sent; of both together")
    for r in ROWS:
        x, y = plain(r, r.k), plain(old[RIVAL[r.no]], old[RIVAL[r.no]].k)
        ahead = small.whole(r, "kinds", r.blocks)
        ok = ok and x["size"] == r.blocks * r.k
        print("%d %s | %.1f; %.1f | %.2f | %.1f | %.3f | %d; %.1f; %.1f; %.0f | %d: %s; %+.0f%%; %+.1f%%" % (r.no, r.name, x["sent"], x["got"], x["rounds"], x["attempts"], x["passes"], x["size"], ahead[0] / 1e6,
              ahead[1] / 1e6, x["size"] / x["attempts"], RIVAL[r.no], show(y), 100 * x["sent"] / y["sent"] - 100, 100 * both(x) / both(y) - 100))
    print("2. Levers, priced and not checked (the grid estimated): row | blocks of 0.7 times the size | the grid | tossed proof of %.1f kB; its term in nats | grid and toss | these on smaller blocks"
          " | MB for a first signature, by kinds; on squares" % (LAYOUT["size"] / 1e3))
    for r in ROWS:
        k = max(2, round(0.7 * r.k))
        ok = ok and added(r) <= tossed.BUDGET
        print("%d | %s | %s | %s; %.4f | %s | %s | %.1f; %.1f and %.1f; %.1f" % (r.no, show(plain(r, k)), show(gridded(r, plain)), show(toss(r, r.k)), added(r), show(gridded(r, toss)),
              show(gridded(r, toss, k)), *first(r, "kinds"), *first(r, "crossed")))
    from _check_units import UNITS, minutes
    print("3. The key, with shares in 20 bits: T of N, h | shared seeds | secrets stored, kB | key generation, kB sent; received, at most | copies for one set of T; for all sets | rests to check"
          " | core-minutes for all sets " + UNITS)
    for t, n, h in sorted({(r.t, r.n, r.h) for r in ROWS}):
        seeds, one, every, _, _ = KEYS[t, n, h].counts()
        print("%d of %d, %d | %d | %.1f | %.0f; %.0f | %d; %d | %d | %.1f" % (t, n, h, seeds, (32 * (seeds + n) + 640 * 7) / 1e3, *(x / 1e3 for x in gk.generation(n, h, 736 * 8 + 32, 640 * 7 * (n - t))),
              one, every, comb(n - 1, t - 1), minutes(every, comb(n - 1, t - 1))))
    print("all controls and conditions hold" if ok else "A CONTROL OR A CONDITION FAILS")
