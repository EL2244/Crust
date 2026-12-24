"""Prices of cores with the hash left alone (proofs/nunatak-plain-cores.md) on the engine on seeds (proofs/seed-engine.md, section 7).

Run:  python3 seed_plain_costs.py

Each entry is kB sent by the busiest party / kB received for a later signature, and core-seconds, with short masks at a gap of 65.6
bits above the key, three stages and batches of 32 attempts. Base rows are those of nunatak_plain_costs.py. Rows on slots leave out up to 1 kB (deeper trees
at signers, slots that are not full, a MAC of approval for each attempt), and work counts 80 bits of stream for a residue, which is an upper figure.
"""
import contextlib
import io
import sys
from math import ceil, comb, log2
from pathlib import Path

import _cores as CO
import _plain_cores as PL

HERE, bad = Path(__file__).resolve().parent, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


PK = {"__file__": str(HERE / "seed_packed_costs.py"), "__name__": "seed_packed_costs.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "seed_packed_costs.py").read_text().split("class SlotRounding")[0], PK)
SE, old_element, old_price = PK["SE"], PL.element, PL.price
PK["FAM"][10, 3, 4] = PK["family"](10, 3, 4)
anchors = PK["mask"](PK["FAM"][10, 3, 4][4])
check("among 10, any three holders miss one of %d anchors of four, and some four do not" % len(anchors), PK["hit"](10, 3, anchors) and not PK["hit"](10, 4, anchors))


def element(e):
    """With slots a square or a cube takes one residue from each preparer for all slots."""
    if not isinstance(e, PK["Slots"]):
        return old_element(e)
    return tuple((23 * e.show, x[1], x[2] + 23 * e.cover) for x in old_element(e))


def price(e, b, bp, b2, digit, m, W, J, W2, J2, stages, **kw):
    """The design's price, with this engine's check of the rows modulo q in place of its fold."""
    x = old_price(e, b, bp, b2, digit, m, W, J, W2, J2, stages, **kw)
    size = kw.get("size", 32)
    rows = size * 1536 * (sum(PL.JOINT[J]) * 1280 / 1536 + sum(PL.JOINT[J2]))
    if not (rows and isinstance(e, SE["Cores"])):
        return x
    per, fold = (x[4] + kw.get("ahead", 1)) / size, (30 * ceil(log2(rows) / 4) + 12) * CO.E * (2 * e.f + 1) / e.M
    args = (e.M, e.f, 2 ** 22, 2 ** 22)      # the added bytes hang on the other rings only through the number of levels
    new, base = (SE["batch"](*args, residues=int(r), **{"l": 260, **e.opt}) for r in (rows, 0))
    more = lambda k: new[k] - base[k]
    work = (more("stream") - 8 * fold * e.keys) / CO.AES + more("secs")
    return (x[0] + (more("sent") - fold) * per / 1e3, x[1] + (more("down") - fold) * per / 1e3, x[2] + work * per) + x[3:]


PL.element, PL.price = element, price
show = lambda x: "%.0f/%.0f, %.2g s" % x[:3]
print("1. f + 1 of 2f + 1 on all seeds: base | this engine")
got, falls = [], []
for f in (2, 4, 6, 8, 12):
    old, new = (PL.best(e, 3, 65.6) for e in (CO.Engine(2 * f + 1, f, f + 1), SE["variant"](SE["Cores"], 2 * f + 1, f, f + 1)))
    got.append(round(old[0]))
    falls.append(1 - new[0] / old[0])
    print(f"   {f + 1} of {2 * f + 1} |", show(old), "|", show(new), new[8], flush=True)
check("the printed rows return: 140, 208, 280, 336, 438", got == [140, 208, 280, 336, 438])
check("bytes sent fall by %.1f to %.1f%%" % (100 * min(falls), 100 * max(falls)), 0.005 < min(falls) and max(falls) < 0.015)
e, (b, bp, b2, pre, k, *w) = SE["variant"](SE["Cores"], 25, 12, 13), new[8]
m, d = next(m for m in e.matrices() if m["k"] == k), next(d for d in PL.groups(e, b2) if d[0] == pre)
term = lambda secs: log2(2 * (secs * CO.AES / comb(24, 12) / 128) ** 2) - 129      # all work of a batch read as one stream
fresh, mean = price(e, b, bp, b2, d, m, *w, 3, reuse=False, ahead=0), term(new[2] * 32 / (new[4] + 1))
print("   the term for AES at 13 of 25, at most: 2^%d for a batch of new items, 2^%d for the mean batch, 2^%d over 2^64 signatures" % (ceil(term(fresh[2] * 32 / fresh[4])), ceil(mean), ceil(mean + 64 - log2(32 / (new[4] + 1)))))
print("2. Spare parties on all seeds: base | base with no signer under its own Shows | panels and no fold | slots; rounds, attempts")
got = []
for M, f, k, old, among in ((10, 3, 4, 1, 7), (25, 8, 9, 5, 17), (25, 8, 9, 5, None)):
    es = CO.Engine(M, f, f + 1, None, old), PK["Old"](M, f, f + 1, None, old), SE["variant"](SE["Cores"], M, f, f + 1, flat=True), PK["Slots"](M, f, f + 1, k)
    x = [PL.best(e, 3, 65.6, among=among) for e in es]
    got.append(round(x[0][0]))
    print(f"   {f} corrupt among {M},", f"{f + 1} in turns among {among}" if among else f"{f + 1} sign", "|", " | ".join(map(show, x)), "; %.1f, %.1f" % x[3][3:5], x[3][8], flush=True)
check("the printed rows return: 110, 128, 154", got == [110, 128, 154])
check("control: five slots in place of nine send more", PL.best(PK["Slots"](25, 8, 9, 5), 3, 65.6, among=17)[0] > PL.best(PK["Slots"](25, 8, 9, 9), 3, 65.6, among=17)[0] + 5)
sys.exit(1 if bad else 0)
