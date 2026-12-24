#!/usr/bin/env python3
"""The prices of proofs/glaze-narrower-key.md, on the count of the joined form: the rows, and the trade between width and bytes at 17 of 25.
Run: python3 glaze_narrower_prices.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; runs on two cores)

All prices are kB sent; kB received, for each party and later signature, with the pool. Rounds count from the message on, with spare blocks committed
for the repeats. Controls: the count returns the printed price of the joined form and the measured one of the built form on the key (1.0, 0.663).
"""
from multiprocessing import Pool

from glaze_joined_prices import *
from _glaze_narrower import ADDED

GOAL, BASE = 0.246, NARROWER[0]
sized = lambda r: r._replace(k=max(2, round(mean_block(r.level))))
line = lambda x: "%s | %.1f rounds | %.1f attempts | format %.3f" % (show(x), x["rounds"], x["attempts"], x["passes"])
mean_gamma = lambda r: sum(a * w for a, w in gamma_weights(r))


def keyed(job):
    """Row 221 fitted again for a key of other widths, at the given deviations."""
    widths, dev = job
    kind = type("Key", (Row,), dict(widths=property(lambda r: widths)))
    r = kind(*BASE)._replace(**dict(zip(("dev1", "dev2", "dev0"), dev)))
    grow = sqrt(mean_gamma(r) / mean_gamma(BASE))
    r = sized(refit(r._replace(b5=round(r.b5 * grow), m1=round(r.m1 * grow)), GOAL))
    return tuple(r), price(r, k=r.k)


if __name__ == "__main__":
    by = {r.no: r for r in ROWS}
    old = by[203]._replace(dev1=110000, dev2=24500, dev0=45000, b5=8060, level=3175, chain=15, m1=0)
    was = dict(rule=OLD_RULE, best=False)
    seen = price(by[203], k=by[203].k), price(old, "built", link="mac", **was)
    ok = all(abs(x["sent"] / a - 1) < 0.02 and abs(x["got"] / b - 1) < 0.02 for x, (a, b) in zip(seen, ((151, 466), (253, 1161))))
    print("controls on the key (1.0, 0.663): joined %s (printed 151; 466), built %s (measured 253; 1,161): %s" % (*map(show, seen), "within 2%" if ok else "MISSED"))
    print("1. row | narrower key | the joined form on (1.0, 0.663) | pool: attempts, MB sent, signatures")
    for r, no in zip(NARROWER + ADDED, (203, 202, 201, 205, 206, 203)):
        x, y = price(r, k=r.k), price(by[no], k=by[no].k)
        print("%d %s | %s | %s | %d, %.1f, %.0f" % (r.no, r.name, line(x), line(y), x["size"], (x["size"] * x["coins"][0] + KEY_PROOF + 70 + 48 * (x["size"] // r.k)) / 1e6, x["size"] / x["attempts"]))
    trade = [((1000, 663), (107500, 26500, 55000)), ((700, 500), (105000, 25500, 50000)), ((700, 450), (102500, 25000, 55000)), ((700, 430), (102500, 25000, 50000)), ((600, 420), (100000, 25000, 50000))]
    with Pool(2) as workers:
        a = workers.map(keyed, trade, 1)
    print("2. 17 of 25 by the widths of the key | deviations | B; level; chain; block | price")
    for (w, dev), (r, x) in zip(trade, a):
        print("%s | %s | %.5f; %.3f; %d; %d | %s" % (w, dev, r[8] / 1e5, r[13] / 1e3, r[14], r[15], line(x)))
