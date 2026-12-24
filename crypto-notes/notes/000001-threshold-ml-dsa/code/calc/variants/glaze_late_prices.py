#!/usr/bin/env python3
"""The radius of the late form: the kB that its roots, salts and paths add, on the count of glaze_joined_prices.py. lasting_falls_prices.py imports radius.
Run: python3 glaze_late_prices.py   (from code/calc/variants; needs numpy, scipy and mpmath; under a minute)

Bytes are kB sent; kB received, for each party and later signature, with the pool.
Control: the count of the plain form returns the rows of glaze_joined_prices.out.
"""
from _glaze_joined import *
from glaze_joined_prices import price


def lines(name, start, end):
    text = open(os.path.join(HERE, name)).read()
    return text[text.index(start):text.index(end) if end else None].split("\n")[1:]


def radius(r, digest, salt):
    """The root under the seal of Reveal, all roots in the call, and salt and path with each proof."""
    x, depth = price(r, k=r.k), ceil(log2(r.k))
    leaf, calls = salt + digest * depth, 1 / x["passes"]
    return (x["attempts"] / r.k * digest + calls * leaf) / 1e3, calls * (digest * r.signers + (r.t - 1) * leaf) / 1e3


if __name__ == "__main__":
    every = ROWS + NARROWER
    stored = {int(y[:3]): y.split(" | ")[1] for part in (lines("glaze_joined_prices.out", "3. row", "4. Priced"), lines("glaze_joined_prices.out", "5. A narrower", None)) for y in part if y}
    same = all("%.1f; %.1f" % (price(r, k=r.k)["sent"], price(r, k=r.k)["got"]) == stored[r.no] for r in every)
    print("control: the plain count %s the stored rows" % ("returns" if same else "MISSES"))
