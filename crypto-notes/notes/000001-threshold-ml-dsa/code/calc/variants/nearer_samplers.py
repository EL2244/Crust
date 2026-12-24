"""Rime's sampler at the variances of the rows of proofs/pingo-87.md: nonces, pieces and noises.

Run: python3 nearer_samplers.py   (about two minutes on two cores)

The divergence of order 2^14 of one coefficient must stay under Rime's bound. The control moves 2^-34 of mass between two sizes.
"""
import json
from fractions import Fraction
from math import ceil, log2
from multiprocessing import Pool
from pathlib import Path

import _few
from _shared_keys import RAMP

divergence, ladder = _few.rime("_divergence").divergence, _few.rime("sampler").ladder
ROWS = json.loads((Path(__file__).absolute().parent / "_nearer_rows.json").read_text())
KEYS = {"lift 61": ("2.7", "2.03"), "lift 10": ("3.0", "2.55"), "lift 1": ("3.6", "3.1"), "rebalanced": ("3.5", "0.9"), "narrow": ("1.0", "0.663")}
PARTIES = {7: 10, 9: 13, 13: 19, 17: 25}

if __name__ == "__main__":
    nonce = {name: (r[6]**2 // r[2], r[7]**2 // r[2] - ceil(4**(23 - r[8]) / 12)) for name, r in ROWS.items()}
    steps = lambda x, key: tuple(-(-Fraction(x) * Fraction(w)**2 * 2**20 // 1) for w in key)
    parts = {(name, x): steps(x, KEYS[name.split(",")[0]]) for name, r in ROWS.items() if name.split(",")[0] in KEYS for x in RAMP[PARTIES[r[0]], r[2]][1:3]}
    jobs = sorted({v for pair in list(nonce.values()) + list(parts.values()) for v in pair}, reverse=True)
    with Pool(2) as pool:
        found = pool.map(divergence, [(v, 1, 0) for v in jobs] + [(55500, 1, 2**70)], 1)
    of = dict(zip(jobs, found))
    for name, (a, b) in nonce.items():
        print(f"{name} | a nonce: 2^{log2(1792 * 2**of[a][0] + 2048 * 2**of[b][0] + 2**-118.1):.2f}")
    worst, keys = max(x[0] for x in found[:-1]), max(of[v][0] for pair in parts.values() for v in pair)
    bits = max(48 * 60 + 177 + 28 * sum(ladder(a, 1)) + 32 * sum(ladder(b, 1)) for a, b in list(nonce.values()) + list(parts.values()))
    print(f"{len(jobs)} variances from {jobs[-1]:,} to {jobs[0]:,}: worst 2^{worst:.2f}, on pieces and noises 2^{keys:.2f}; widest range {max(x[1] for x in found[:-1]):.1f} deviations;"
          f" {bits:,} of the 7,616 bits of a string; control 2^{found[-1][0]:.2f}")
    assert worst <= -92.43 < found[-1][0] and bits <= 7616 and max(x[1] for x in found[:-1]) < 13
