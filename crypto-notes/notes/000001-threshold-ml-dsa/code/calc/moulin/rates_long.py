#!/usr/bin/env python3
"""The chance that one honest attempt gives a signature, on 512 keys a cell (specs/moulin-signing.md, Table 3; the attempts listed in _moulin.py).

Run: python3 rates_long.py          (about a minute on four cores; reads _rates_long.txt and plays three of its blocks again)
     python3 rates_long.py --long   (about three core-hours; writes _rates_long.txt)
The plays, the seeds and the estimate p are those of rates.py, with 100 attempts for each key on ideal nonces. Void attempts are counted.
The estimate multiplies the rate of the test in closed form, the normal tail of z and the mean chance of at most 55 hints over a fresh normal y'.
Its deviation is the spread between keys and leaves out the error of this model, which the count of signatures tests, to 0.002 in a cell.
A block is 16 keys. The file holds for each block the sum of the keys' chances that the hints fit, the sum of their squares and the count of signatures.
Control: a block played under a limit of 54 hints leaves its cell.
"""
import sys
from math import sqrt
from multiprocessing import Pool
from pathlib import Path

import rates
from rates import PER_KEY, one_key
from _moulin import ATTEMPTS, SETS, VOID, response_fits, test_rate, widths

KEYS, BLOCK, NEAR = 512, 16, 0.0025
DATA = Path(__file__).with_name("_rates_long.txt")


def key_sums(job):
    r = one_key(job)
    assert r["refused"] == r["changed"] == 0
    return sum(r["fits"]) / PER_KEY, r["signed"]


def play(pool, name, signers, first, count):
    base = 1000 * signers + 100000 * list(SETS).index(name)
    keys = pool.map(key_sums, [(name, signers, "", base + i) for i in range(first, first + count)], chunksize=1)
    blocks = [keys[i:i + BLOCK] for i in range(0, count, BLOCK)]
    return [(sum(f for f, _ in b), sum(f * f for f, _ in b), sum(s for _, s in b)) for b in blocks]


def stored():
    cells = {}
    for line in DATA.read_text().splitlines()[1:]:
        name, signers, _, fits, squares, signed = line.split(";")
        cells.setdefault((name, int(signers)), []).append((float(fits), float(squares), int(signed)))
    return cells


def estimate(name, signers, blocks):
    """The chance, one deviation of it from the spread between keys, and the share of attempts that signed."""
    keys = BLOCK * len(blocks)
    fixed = (1 - VOID) * test_rate(name) * response_fits(widths(name, signers)[0])
    mean, square = (sum(b[i] for b in blocks) / keys for i in (0, 1))
    return fixed * mean, fixed * sqrt((square - mean * mean) / (keys - 1)), sum(b[2] for b in blocks) / (keys * PER_KEY)


def same(a, b):
    return abs(a[0] - b[0]) < 1e-7 and abs(a[1] - b[1]) < 1e-7 and a[2] == b[2]


if __name__ == "__main__":
    if "--long" in sys.argv:
        with Pool() as pool, DATA.open("w") as out:
            print("# python3 rates_long.py --long   set;signers;block;fits;squares;signed", file=out, flush=True)
            for name, signers in ATTEMPTS:
                for i, (fits, squares, signed) in enumerate(play(pool, name, signers, 0, KEYS)):
                    print(f"{name};{signers};{i};{fits:.9f};{squares:.9f};{signed}", file=out, flush=True)
        sys.exit()
    cells = stored()
    assert list(cells) == list(ATTEMPTS) and all(len(b) * BLOCK == KEYS for b in cells.values())
    print(f"{KEYS} keys and {KEYS * PER_KEY:,} attempts in each cell; one deviation in brackets")
    apart, over = {}, []
    for (name, signers), blocks in cells.items():
        p, error, direct = estimate(name, signers, blocks)
        apart[name, signers] = ATTEMPTS[name, signers] * p - 1
        over.append((direct - p, p * (1 - p) / (KEYS * PER_KEY)))
        assert abs(direct - p) < 4 * sqrt(over[-1][1])
        print(f"{name}, {signers} signers: p = {p:.4f} ({error:.4f}), {1 / p:.4f} attempts ({error / p**2:.4f}); listed {ATTEMPTS[name, signers]:.3f}, "
              f"{100 * apart[name, signers]:+.2f}% or {abs(apart[name, signers]) * p / error:.1f} deviations; share that signed {direct:.4f} ({sqrt(over[-1][1]):.4f})")
    mean, spread = sum(x for x, _ in over) / len(over), sqrt(sum(v for _, v in over)) / len(over)
    assert abs(mean) < 4 * spread
    print(f"in the mean over all cells the share that signed lies {mean:+.4f} ({spread:.4f}) from the estimate")
    print(f"the stock verifier took all {sum(b[2] for blocks in cells.values() for b in blocks):,} signatures and refused each with one bit changed")
    assert all(abs(x) < NEAR for x in apart.values())
    print(f"the listed cells lie within {100 * max(map(abs, apart.values())):.2f}% of the estimate")
    with Pool() as pool:
        for name, signers, i in (("small", 17, 31), ("large", 128, 7), ("wide 32", 17, 19)):
            assert same(play(pool, name, signers, BLOCK * i, BLOCK)[0], cells[name, signers][i])
            print(f"block {i} of {name}, {signers} signers, played again: equal to the stored line")
    rates.OMEGA_HINTS -= 1
    with Pool() as pool:
        low = estimate("large", 128, play(pool, "large", 128, BLOCK * 7, BLOCK))[0]
    p, error, _ = estimate("large", 128, cells["large", 128])
    true, wide = estimate("large", 128, cells["large", 128][7:8])[0], error * sqrt(KEYS / BLOCK)
    assert abs(true - p) < 4 * wide < p - low
    print(f"control: under a limit of 54 hints block 7 of large, 128 signers gives {low:.3f} for {true:.3f}, {(p - low) / wide:.0f} deviations of a block under its cell")
