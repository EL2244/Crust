"""What the covering with 18 sets saves at 9 of 13, for section 6 of proofs/pingo-keys.md.

Run: python3 shared_keys_eighteen.py   (about eight minutes on four cores)

Whole keys are drawn as in shared_keys_check.py, 400 on the 19 sets of the row and 400 on the 18 sets that
shared_keys_rows.py lists, and each key gives the least B at which all its 6,435 rests pass. The row's B is scaled by the
ratio of these values, so that about the same share of keys passes. Level, chain, attempts and bytes then follow by the
rule of Table 5 of proofs/pingo.md (_pingo.py), at the deviations of the row. Check: the row itself comes back.
Control: a second batch of 400 keys on the 19 sets shows no saving.
"""
import json
import re
from multiprocessing import Pool
from pathlib import Path

import _pingo as pingo
from shared_keys_check import *

HERE, ROW, BATCH = Path(__file__).absolute().parent, ROWS[-1], 100
SHORT = tuple(map(int, re.search(r"short = \((.*)\)", (HERE / "shared_keys_rows.py").read_text())[1].split(",")))


def least(job):
    """The least B of each key of one batch."""
    listed, seed = job
    rng, lack, groups, out = np.random.default_rng(seed), covering(13, 9, listed), np.array(list(combinations(range(13), 9))), []
    share = 1 / np.maximum(np.bitwise_count(np.arange(1 << 13)), 1).astype(np.float32)
    for _ in range(BATCH):
        gamma = energy(on_cover(lack, rng.integers(-4, 5, lack.shape), share, groups).reshape(-1, 11, 256), ROW)
        plain = statistic(gamma)
        out.append(sqrt(statistic(kappa(gamma[plain >= 0.99 * plain.max()].astype(float))[1]**2).max()) / SCALE)
    return out


def price(b):
    top, n, _ = pingo.exact(9, 4, b)
    passes = pingo.pad(9, 13, 1, pingo.STOCK, *ROW[5:7])[1]
    points = pingo.schedules(9, 4, 9, top, passes, n)
    return top, n, pingo.exp(top) / -pingo.expm1(-pingo.WINDOW) / passes, pingo.at_rounds(points, 5), pingo.other(points, 5, 3)


if __name__ == "__main__":
    b = ROW[7] / 1e4
    with Pool(4) as pool:
        found = np.array(pool.map(least, [(x, 10 * k + s) for k, x in enumerate((None, SHORT, None)) for s in range(4)], 1)).reshape(3, -1)
        at = lambda x: np.array([x.mean(), *np.quantile(x, (0.5, 0.9, 0.99))])
        ratio, error = found.mean(1) / found[0].mean(), np.hypot(*(x.std(ddof=1) / x.mean() for x in found[:2])) / sqrt(found.shape[1])
        scaled = [np.ceil(1e4 * b * r) / 1e4 for r in ratio[1:]]
        by_root = np.ceil(1e4 * b * sqrt(0.629 / 0.665)) / 1e4  # the longest rests, shared_keys_rows.out, part 3
        tried = [b, *scaled, scaled[0] - 2e-4, scaled[0] + 2e-4, by_root]
        prices = pool.map(price, tried, 1)
    print("1. Sets | least B of a key: mean, median, 90%, 99% | keys that pass at the B in use")
    for name, x, bound in zip(("19", "18", "19, second batch"), found, [b] + scaled):
        print(f"   {name} | " + ", ".join(f"{y:.4f}" for y in at(x)) + f" | {(x <= bound).sum()} of {len(x)} at {bound:.4f}")
    print(f"   18 sets over 19: {ratio[1]:.4f} +- {error:.4f} in the mean, " + ", ".join(f"{y:.4f}" for y in (at(found[1]) / at(found[0]))[1:]) + " at the three quantiles")
    print("2. B | level, chain | attempts | kB sent; received at five rounds | saved: attempts; kB sent")
    names = ("the row", "18 sets", "control, the second batch", "18 sets, less 0.0002", "18 sets, plus 0.0002", "18 sets, by the root of the longest variance")
    for name, x, (top, n, tries, up, down) in zip(names, tried, prices):
        print(f"   {name}, {x:.4f} | {top:.2f}, {n} | {tries:.1f} | {up:.1f}; {down:.1f} | {100 * (1 - tries / prices[0][2]):.1f}%; {100 * (1 - up / prices[0][3]):.1f}%")
    assert list(prices[0][:2]) == json.loads((HERE / "_pingo_rows.json").read_text())["cover 9 13 9"][1:3]
    assert abs(ratio[2] - 1) < 3 * error < 1 - ratio[1] and prices[2][2] >= 0.99 * prices[0][2]
    print("the row comes back, and the control saves nothing")
