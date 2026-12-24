"""How the ends of z differ between signatures of Nunatak and stock signatures, for section 6 of specs/nunatak.md.

Run: python3 nunatak_ends.py

A stock signature has each coefficient of z uniform up to the size gamma1 - beta - 1. By Lemma 3 of proofs/nunatak.md, Nunatak
keeps a value z with the chance that psi = 8(z + m + G) + U - g passes (T3), for the sums m and U of three masks and three
dithers and a uniform rounding g. These chances are counted in integers. Ideal: z is taken as independent of the tests on the
low part. The shares are compared with the signatures of the crate's report code/nunatak/runs/counts.txt.
"""
import re
import sys
from math import sqrt
from pathlib import Path

import numpy as np

from _nunatak_bytes import G, GAMMA1, L65, MASK, q, windows

END = 523564  # the size at which the specification compares the two signers
size, margin = GAMMA1 - L65.beta - 1, windows(L65)[1]


def kept(values):
    """For each z from -size to size, the number of draws on which it passes, and the number of all draws."""
    ways, least = np.array([1], dtype=np.int64), 8 * 3 * MASK[0] - 7  # ways[i] counts the draws with 8m + U - g = least + i
    mask = np.zeros(8 * (values - 1) + 1, dtype=np.int64)
    mask[::8] = 1
    for part in [mask] * 3 + [np.ones(8, dtype=np.int64)] * 4:
        ways = np.convolve(ways, part)
    below = np.concatenate([[0], np.cumsum(ways)])
    base = 8 * (np.arange(-size, size + 1) + G) + least
    return below[np.clip(q - margin - base, 0, len(ways))] - below[np.clip(margin - base, 0, len(ways))], below[-1]


def above(weight):
    z = np.arange(-size, size + 1)
    return 1 - (1 - weight[abs(z) > END].sum() / weight.sum()) ** L65.nz


count, draws = kept(MASK[1])
z = np.arange(-size, size + 1)
never, thin = count == 0, (count > 0) & (count < draws)
print(f"z lies between {z[~never].min()} and {z[~never].max()}, where FIPS 204 allows a size up to {size}")
print(f"values never output: {never.sum()}; stock signatures with such a value: {100 * (1 - (1 - never.mean()) ** L65.nz):.2f}%")
print(f"values thinned out: {thin[z < 0].sum()} at the low end and {thin[z > 0].sum()} at the high end; all others between {z[count == draws].min()} and {z[count == draws].max()} are kept")
plain, _ = kept(1)
print(f"with masks of one value, the dithers and the rounding alone thin out {((plain > 0) & (plain < plain.max())).sum()} values in all")
share = {"stock signer": above(np.ones(len(z))), "Nunatak": above(count.astype(float))}
print(f"largest coefficient above {END} in size: " + ", ".join(f"{100 * p:.1f}% for the {k}" if k[0] == "s" else f"{100 * p:.1f}% for {k}" for k, p in share.items()))

held, seen = [], {"Nunatak": [], "stock signer": []}
for line in (Path(__file__).resolve().parents[2] / "nunatak/runs/counts.txt").read_text().splitlines():
    if found := re.search(rf"z above {END} in (\d+) of (\d+), least (-\d+), most (\d+)", line):
        seen["stock signer" if line.startswith("stock") else "Nunatak"].append([int(x) for x in found.groups()])
for name, other in (("Nunatak", "stock signer"), ("stock signer", "Nunatak")):
    hits, made, least, most = (f(x) for f, x in zip((sum, sum, min, max), zip(*seen[name])))
    error = sqrt(share[name] * (1 - share[name]) / made)
    held += [abs(hits / made - share[name]) < 3 * error, abs(hits / made - share[other]) > 3 * error]
    held.append((z[~never].min() <= least and most <= z[~never].max()) == (name == "Nunatak"))
    print(f"runs, {name}: {hits} of {made}, {100 * hits / made:.1f}% with error {100 * error:.1f}; z from {least} to {most}")
print("each run meets its own share within three errors and misses the other's (control), and only the stock signer leaves the range:", "ok" if all(held) else "FAIL")
sys.exit(0 if all(held) else 1)
