"""The price of Rime's sampler at the variances of the rows, for proofs/pingo-fixed.md.

Run: python3 shared_fixed_nonce.py   (about five minutes on two cores)

The divergence of order 2^14 is that of ../rime/sampler.py, which builds the exact masses of a coefficient in integers.
The control moves 2^-34 of mass between two sizes and must pass the bound.
"""
import json
from math import log2
from multiprocessing import Pool
from pathlib import Path

import _few

sampler = _few.rime("sampler")
ROWS = json.loads((Path(_few.__file__).absolute().parent / "_pingo_rows.json").read_text())
variances = lambda a, first, second: ((first**2 // a, 1), (second**2 // a - 5592406, 1))


def run(job):
    return tuple(map(float, sampler.divergence(*job)))


if __name__ == "__main__":
    rows = {name: variances(int(name.split()[3]), r[3], r[4]) for name, r in ROWS.items()}
    jobs = sorted({v for pair in rows.values() for v in pair}, key=lambda v: -v[0] / v[1])
    with Pool(2) as pool:
        found = pool.map(run, jobs + [jobs[-1] + (2**70,)], 1)
    of = dict(zip(jobs, found))
    print("row | divergence of a coefficient, first and second part | of a vector | range in deviations")
    for name, (a, b) in rows.items():
        print(f"{name} | 2^{log2(of[a][0]):.2f}, 2^{log2(of[b][0]):.2f} | 2^{log2(1280 * of[a][0] + 1536 * of[b][0] + 2**-118.1):.2f} | {max(of[a][1], of[b][1]):.1f}")
    worst = max(log2(d) for d, _ in found[:-1])
    print(f"worst 2^{worst:.2f} against Rime's bound 2^{sampler.BOUND}; control 2^{log2(found[-1][0]):.2f}")
    assert worst <= sampler.BOUND < log2(found[-1][0]) and max(r for _, r in found) < 13
