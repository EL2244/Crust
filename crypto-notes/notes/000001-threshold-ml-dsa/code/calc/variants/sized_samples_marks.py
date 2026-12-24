#!/usr/bin/env python3
"""The bound on a false mark over the life of a key, pool by pool (proofs/glaze-sized-samples.md, section 5).
Run: python3 sized_samples_marks.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a minute)

The bound is the union bound of Lemma X2 of proofs/glaze-lasting-samples.md over 20 columns, all values and all ordered pairs, in the sessions and calls that 2^44 listed attempts of one party cover.
A session holds the masks of the projections (48, or the rows of the class), three more values (eight with hashed weights) and ten for each group. A call holds 577 values at most. A figure of 1 or more bounds nothing.
Pools, calls and listed attempts are mean values of the walk in _sized_samples.py. Part 3 reads noise and dither as normal values at the widths of their chains, and it counts each sum past wd as a false key.
Controls: the count returns the figures in sized_samples_prices.out and the 747 values at the caps; a play by lot meets the walk and misses it on a block less; draws meet the normal tail at a short wd and miss the tail of the longest digit.
"""
import re
from pathlib import Path

import lasting_samples_levers as levers
import lasting_samples_rows as rows
from scipy.special import erfc
from sized_samples_prices import *

C = smp.C
values = lambda groups, row=None: (48 + 3 if row is None else row["m"] + 8) + 10 * groups
each = lambda r, sessions, held, calls: 2.0 ** X2 * C["columns"] * r.signers * (sessions * held * (r.signers - 1) + calls * 577 * (r.t - 1))


def least_class(r, blocks, groups, dash=0):
    """The smallest class whose cap holds the session, with the tree."""
    samples = levers.layout(r, blocks, groups, True, True, 5)[1]
    return next(y for y in levers.CLASSES if 256 * samples <= y["slots"] and y["hashed"] == dash)


def repeated(r, j, stages, groups, row=None):
    """First signatures of new sets, on pools that repeat until one signs."""
    x = first(r, r.k, j, stages, groups, True, 1, True, None if row is None else (1, True))
    return 2.0 ** 44 / x["listed"] * each(r, x["pools"], values(groups, row), x["calls"])


def used_up(r, j, stages, groups, row=None):
    """A set that signs often, on sessions that serve messages until their stages or groups are out."""
    return 2.0 ** 44 / (j * stages * r.k) * each(r, 1, values(groups, row), drained(r, r.k, j, stages, groups)[1])


def tail(wd, digits):
    """The mean over these digits of the chance that digit * noise - dither passes wd in size, for normal values."""
    e, y = float(rows.width(C["e"])), float(rows.width(C["y"]))
    return float(np.mean(erfc(wd / np.sqrt(2 * (y * y + (digits * e) ** 2))))), e, y


if __name__ == "__main__":
    text, r, name = (Path(__file__).parent / "sized_samples_prices.out").read_text(), by[65], dict(zip(map(id, levers.CLASSES), ("A", "B", "C", "A'", "B'", "C'")))
    was = [float(re.search(p, text, re.M).group(1)) for p in (r"^49 65 .*; 36\.\d, (-[\d.]+) \|", r"^65 87 .*; 41\.\d, (-[\d.]+) \|", r"^65 \| .*; ([\d.]+)$")]
    y = often(r, 7.5)
    seen = [log2(repeated(by[49], 4, 2, 2)), log2(repeated(r, 1, 4, 1)), used_up(r, y["j"], y["stages"], y["groups"])]
    lemma = next(float(v) for what, v, *_ in rows.figures(C) if what.startswith("log2 of a false key"))
    ok = [round(a, d) for a, d in zip(seen, (1, 1, 2))] == was and values(64, levers.CLASSES[-1]) == 747 and values(64) == 691 and X2 - 0.03 < lemma < X2
    print("controls: 2^%.1f on row 49, 2^%.1f and %.2f on row 65 (stored %s, %s and %s); %d and %d values at the caps; Lemma X2 gives 2^%.2f, and the count takes 2^%.1f" % (*seen, *was, values(64), values(64, levers.CLASSES[-1]), lemma, X2))
    x = first(r, r.k, 1, 2, 1, True, 1, True)
    lots, short = played(r, x, 400000), played(r, dict(x, stages=1), 400000)
    ok = ok and abs(lots[0] - x["pools"]) < 3 * sqrt(x["pools"] * (x["pools"] - 1) / 400000) and abs(lots[2] / x["calls"] - 1) < 0.001 and short[0] / x["pools"] > 1.2
    print("control: two blocks and one group on row 65 take %.4f pools and %.4f calls, and by lot, in 400,000 plays, %.4f (error 0.0007) and %.4f; on one block %.3f pools" % (x["pools"], x["calls"], lots[0], lots[2], short[0]))
    print("1. First signatures on row 65, one block at a time. groups; form | 1 to 8 blocks")
    for groups in (1, 2, 16, 64):
        for dash in (None, 0, 1):
            cls = [None if dash is None else least_class(r, b, groups, dash) for b in range(1, 9)]
            print("%d; %s | %s" % (groups, "no lever" if dash is None else "levers, class " + " or ".join(sorted({name[id(c)] for c in cls})), ", ".join("%.2f" % repeated(r, 1, b, groups, c) for b, c in zip(range(1, 9), cls))))
    print("   four blocks and one group in the classes A to C': " + ", ".join("%.2f" % repeated(r, 1, 4, 1, c) for c in levers.CLASSES))
    print("   row 49, two stages of four blocks and two groups: no lever %.3f, levers %.3f" % (repeated(by[49], 4, 2, 2), repeated(by[49], 4, 2, 2, least_class(by[49], 8, 2))))
    z = often(r, 7.5, js=range(1, 6), lever=True)
    print("2. A set that signs often on row 65. The sessions (stages x blocks, groups): %d x %d, %d: %.2f; with levers %d x %d, %d: %.2f" % (
        y["stages"], y["j"], y["groups"], seen[2], z["stages"], z["j"], z["groups"], used_up(r, z["j"], z["stages"], z["groups"], least_class(r, z["j"] * z["stages"], z["groups"]))))
    for c in [None] + levers.CLASSES:
        held = [b for b in range(1, 65) if (fields(r, r.k, b, b, False) if c is None else 256 * levers.layout(r, b, b, False, True, 5)[1] <= c["slots"])]
        print("   one block at a time, a group for each block, %s: %s; the least, up to the %d blocks that the caps admit, %.2f" % (
            "no lever" if c is None else "class " + name[id(c)], ", ".join("%d: %.3f" % (b, used_up(r, 1, b, b, c)) for b in (1, 2, 3, 4, 8, 16, 32) if b in held), held[-1], min(used_up(r, 1, b, b, c) for b in held)))
    print("   two and four blocks side by side, no lever, on 4 to 32 blocks: " + "; ".join(", ".join("%.2f" % used_up(r, j, b // j, b) for b in (4, 8, 16, 32)) for j in (2, 4)))
    top = 2 ** (sum(C["trees"]) - 1)
    digits = np.arange(-top, top)
    mean, e, dt = tail(C["W"], digits)
    print("3. Normal values: a false key has 2^%.2f at the longest digit and 2^%.2f in the mean over uniform digits, which is one part in %.1f of 2^%.1f" % (log2(tail(C["W"], digits[:1])[0]), log2(mean), 2.0 ** X2 / mean, X2))
    rng, n, wd = np.random.default_rng(1), 10 ** 7, 3 * dt
    hit = float(np.mean(abs(rng.integers(-top, top, n) * rng.normal(0, e, n) - rng.normal(0, dt, n)) > wd))
    error = sqrt(hit / n)
    ok = ok and abs(hit - tail(wd, digits)[0]) < 3 * error < tail(wd, digits[:1])[0] - hit
    print("   control, at three widths of the dither: %.6f in %d draws (error %.6f), the mean tail %.6f, the tail of the longest digit %.6f" % (hit, n, error, tail(wd, digits)[0], tail(wd, digits[:1])[0]))
    print("all controls hold" if ok else "A CONTROL FAILS")
    sys.exit(0 if ok else 1)
