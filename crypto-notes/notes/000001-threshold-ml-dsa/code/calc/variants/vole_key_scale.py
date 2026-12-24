#!/usr/bin/env python3
"""Glaze's key check on the scale of proofs/glaze-vole.md (the paragraph after Lemma P1), on the rows of Table 3 in proofs/glaze.md.
Run: python3 vole_key_scale.py   (from code/calc/variants; needs numpy, scipy and numba; about three minutes on four cores)

Both scales are 6 D / (m0 ln 2). Glaze has D = 9^6, m0 = ceil(70.2 B) and small coefficients of kappa up to 364. The relation at
degree 19 has D = 19^5, m0 = ceil(6 D B / (56,000 ln 2)), small coefficients up to 544 and a constant one up to 13,717. On each scale
kappa is rounded, cut and lifted by Glaze's rule, in floating point, and rests are read as normal, as in glaze_key_check.py.
1. The rise of the left side of (K3) from the real kappa to the integer one, over 20,000 plain rests of each row.
2. The union bound on a failed key, by importance sampling with exact weights, and what a dealer's repeats cost in R. The column for
   Glaze's scale repeats part 1 of glaze_key_check.py.
The control takes a scale that is eight times coarser, on which each row must pass 2%.
"""
import os
from math import ceil, comb, floor, log, log2, sqrt
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"  # four workers, each on one core
import numpy as np

import _glaze_key_check as kc
import _glaze_rows as rows

D, TOP, SMALL, CONSTANT, GOAL, COUNT = 19 ** 5, 56000, (11 * 11 * 9 - 1) // 2, 2 * 19 ** 3 - 1, 0.02, 20000


class Degree19(rows.Row):
    coarser = 1

    @property
    def derived(self):
        """m0, the scale times 2^64, and B as an integer on the scale."""
        m0 = ceil(6 * D * self.b / 1e4 / (TOP * log(2)))
        scale = 6 * D / (m0 * log(2)) / self.coarser
        return m0, round(scale * 2 ** 64), floor(scale * self.b / 1e4)


class Coarse(Degree19):
    coarser = 8


SCALES = ((rows.Row, kc.CUT), (Degree19, SMALL), (Coarse, SMALL // 8))


def one(job):
    row, (kind, cut) = job
    row, kc.CUT = kind(*row), cut
    var = kc.variance(row)
    model = kc.Model(row, var, kc.both)
    gamma = (model.weight * model.draw(np.random.default_rng(5), COUNT)).sum(0)
    real = gamma / (1 - float(row.omega2))
    rise = kc.check(gamma, row)[0] / (row.fmt.tau * real.mean(1) + row.fmt.spread * real.std(1)) - 1
    rests = row.signers * comb(row.n, row.signers)
    return row.derived[2], rise, [rests * x for x in kc.weighed(row, var)]


def main():
    table = rows.table_3()
    with Pool(4) as pool:
        done = pool.map(one, [(r, s) for r in table for s in SCALES], 1)
    glaze, here, coarse = done[0::3], done[1::3], done[2::3]
    print("1. T of N | B | B on Glaze's scale; on this one | mean rise in %%, with an error under %.4f: Glaze's scale; this one | largest rise | share of rests over 0.5%%"
          % (max(100 * x[1].std() / sqrt(COUNT) for x in glaze + here) + 5e-5))
    for r, g, h in zip(table, glaze, here):
        print("   %d of %d | %.3f | %s; %s | %.3f; %.3f | %.2f; %.2f | %.3f; %.3f" % (r.t, r.n, r.b / 1e4, f"{g[0]:,}", f"{h[0]:,}", 100 * g[1].mean(),
              100 * h[1].mean(), 100 * g[1].max(), 100 * h[1].max(), (g[1] > 0.005).mean(), (h[1] > 0.005).mean()))
    print("   means: Glaze's scale %.2f to %.2f%%, this one %.2f to %.2f%%"
          % tuple(f(100 * x[1].mean() for x in side) for side in (glaze, here) for f in (min, max)))
    print("2. T of N | union bound on a failed key: Glaze's scale; this one | log2 R | control, eight times coarser")
    for r, g, h, c in zip(table, glaze, here, coarse):
        print("   %d of %d | %.4f +- %.5f; %.4f +- %.5f | %.4f; %.4f | %.2g, %s" % (r.t, r.n, *g[2], *h[2], -log2(1 - g[2][0]), -log2(1 - h[2][0]),
              c[2][0], "over 2%" if c[2][0] - 3 * c[2][1] > GOAL else "within 2%"))
    worst = max(h[2][0] + 3 * h[2][1] for h in here)
    print("   largest bound on this scale, with three errors: %.4f, so R costs %.3f bit at most" % (worst, -log2(1 - worst)))
    room = max(h[0] for h in here) / sqrt(rows.F65.tau)
    print("   (K3) keeps the constant coefficient under %.0f, inside its range of %s" % (room, f"{CONSTANT:,}"))
    ok = worst <= GOAL and room <= CONSTANT and all(c[2][0] - 3 * c[2][1] > GOAL for c in coarse)
    print("all checks and controls hold" if ok else "FAILED")


if __name__ == "__main__":
    main()
