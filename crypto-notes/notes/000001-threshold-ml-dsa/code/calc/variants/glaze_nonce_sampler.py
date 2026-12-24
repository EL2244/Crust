#!/usr/bin/env python3
"""Renyi divergence of order 2^14 of one coefficient of Rime's sampler, at the variances of Sigma_0 that Glaze's rows use.
Run: python3 glaze_nonce_sampler.py   (from code/calc/variants; needs mpmath; some minutes on four cores)

The draw n_0 of proofs/glaze.md (Fixed point) has the per-party variances dev1^2/T' - 16^2 on the first part and
(12 dev2^2 - T' cell^2)/(12 T') - 16^2 on the second, for T' signers, as code/glaze/core/src/key.rs forms them. The
divergence is that of code/calc/rime/sampler.py, which builds the exact law of a coefficient in integers. The control
moves 2^-34 of mass between two sizes and must exceed the bound.
"""
import importlib.util
import os
import sys
from math import log2, sqrt
from multiprocessing import Pool

from mpmath import log

import _glaze_rows as gr

HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("rime_sampler", os.path.join(HERE, "..", "rime", "sampler.py"))
rime = importlib.util.module_from_spec(spec)
sys.modules["rime_sampler"] = rime
spec.loader.exec_module(rime)
BOUND = -92.43


def one(job):
    top, den, spoil = job
    d, reach = rime.divergence(top, den, spoil)
    return float(log(d, 2)), float(reach)


if __name__ == "__main__":
    first, second, third = gr.table_3(), gr.TABLE_3B, gr.TABLE_3E
    jobs = [(v.numerator, v.denominator, 0) for r in first + second + third for v in r.draw_variances]
    small = min(jobs[:2 * len(first)], key=lambda j: j[0] / j[1])
    with Pool(4) as pool:
        out = pool.map(one, jobs + [small[:2] + (2 ** 70,)], 1)
    print("row        sigma_0,1  sigma_0,2  ratio   divergence, part 1  part 2     per vector (1,280 + 1,536 coefficients)")
    worst = [-1e9, -1e9]
    for k, r in enumerate(first + second + third):
        (a, b), (n1, n2) = r.draw_variances, r.sizes
        d1, d2 = out[2 * k][0], out[2 * k + 1][0]
        vec = log2(n1 * 2 ** d1 + n2 * 2 ** d2 + 2 ** -118.1)
        later = k >= len(first)
        worst[later] = max(worst[later], d1, d2)
        if not later:
            print("%2d of %-2d   %8.1f   %8.1f   %.4f  2^%.2f            2^%.2f   2^%.2f" % (r.t, r.n, sqrt(a), sqrt(b), sqrt(a / b), d1, d2, vec))
            continue
        if k == len(first):
            print("worst 2^%.2f, Rime's bound 2^%.2f: %s" % (worst[0], BOUND, "holds" if worst[0] <= BOUND else "fails"))
            print("Tables 3b and 3e: row | sigma_0,1 | sigma_0,2 | ratio | divergence, part 1 | part 2 | coefficients | per vector")
        print("%s | %.1f | %.1f | %.4f | 2^%.2f | 2^%.2f | %d | 2^%.2f" % (r.name, sqrt(a), sqrt(b), sqrt(a / b), d1, d2, n1 + n2, vec))
    control = out[-1][0]
    print("worst 2^%.2f, Rime's bound 2^%.2f: %s; widest range %.2f deviations" %
          (worst[1], BOUND, "holds" if worst[1] <= BOUND else "fails", max(x[1] for x in out[:-1])))
    print("control 2^%.2f: %s" % (control, "seen" if control > BOUND else "not seen"))
