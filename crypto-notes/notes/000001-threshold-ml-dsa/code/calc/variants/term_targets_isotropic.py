"""What another target than the normal one can gain in the isotropic model, for section 3 of proofs/lower-bounds/reject-term.md and ideas/test-split/joint-term.md.

Run:  python3 term_targets_isotropic.py   (about two minutes)
The shift has one length and a uniform direction in d dimensions, and the simulator is any density that does not read the direction. The squared trace of the shift's covariance over
the sum of its squared eigenvalues is about 2,780 / m2, so d = 1,390 stands for a challenge with m2 = 2 and d = 1,030 for one at the edge of Rime's filter. The rest is as in term_targets.py:
T of T at the reference widths, b0 = 0.0203, one share of the term, two bits lost at level 204, read as chi squared at 2^-7.2/Q. The dual (iso in _term_targets.py) bounds the attempts
from below for every such simulator, so its gap to the best table on one score bounds the gain from above. The primal is the rule that the smoothed dual implies. Its error is read on
the degrees of the dual, and it counts only where this error is near the budget. iso reads the norm of the certificate under the normal target. The last check reads it at the length of the tested response, as Theorem 2 does.
"""
import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np
from _term_targets import basis, iso, solve

np.seterr(all="ignore")
B0, SHARES, RADIAL, seen = 0.0203, (0.55, 0.7, 0.85), 2, []
chi = lambda lq: 2 * np.log(2) / 2.0**lq / 203


def by_length(nu, rho, d, top, budget, v):
    """-ln of the dual's value if the squared norm over directions is taken in the mean over the term, at each length of the tested response."""
    h, degree, w, s = basis(d, top, RADIAL)
    b, grid = v * (1 + rho) ** (degree / 2), w.reshape(24, -1)
    wr, wy, t = grid.sum(1), grid.sum(0), (s.reshape(24, -1)[:, -1] / 10) ** 2
    p = np.linalg.qr(((t - 1) * np.sqrt(d / 2))[:, None] ** np.arange(7) * np.sqrt(wr)[:, None])[0] / np.sqrt(wr)[:, None]
    square = p @ ((wr * ((b @ h).reshape(24, -1) ** 2 @ wy)) @ p / (1 + rho) ** np.arange(7))
    omega = 1 + v @ h + np.sqrt(budget * (b @ b)) * np.repeat(1 + square / (b @ b), len(wy)) / 2
    return -np.log((w * np.exp(-nu * s - nu * nu / 2)) @ np.maximum(omega, 0))


def one(job):
    """Attempts: the table on one score, the dual, the primal, the dual by length; and the primal's error in bits over the budget."""
    t, f, lq, d = job
    nu, rho = B0 * (t + f * t) ** 0.5, f * t
    top = int((lq + 7.2) / np.log2(1 + rho)) + 3
    dual, primal, error, v = iso(nu, rho, chi(lq), d, top, RADIAL, True)
    return (*np.exp(t * np.array([solve(nu, rho, ("chi", chi(lq)), 30 if lq > 40 else 20)[0], dual, primal, by_length(nu, rho, d, top, chi(lq), v)])), error)


def check(name, holds):
    seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


if __name__ == "__main__":
    jobs = [(t, f, lq, 1390) for lq in (64, 34, 30, 24) for t in (9, 13, 17) for f in SHARES] + [(17, f, lq, 1030) for lq in (64, 34) for f in SHARES] + [(17, 0.7, 64, d) for d in (10**5, 200)]
    with ProcessPoolExecutor() as pool:
        got = dict(zip(jobs, pool.map(one, jobs)))
    print("least attempts over the shares 0.55 T, 0.7 T and 0.85 T: a table on one score; the dual (per cent under the table); the primal, where its error is within a tenth of a bit of the budget")
    for lq in (24, 30, 34, 64):
        line = []
        for t in (9, 13, 17):
            rows = np.array([got[t, f, lq, 1390] for f in SHARES])
            near = rows[rows[:, 4] < 0.1, 2]
            line.append("T = %d: %.4g; %.4g (%.1f); %s" % (t, rows[:, 0].min(), rows[:, 1].min(), 100 * (1 - rows[:, 1].min() / rows[:, 0].min()), "%.4g" % near.min() if len(near) else "-"))
        print("  2^%d: " % lq + " | ".join(line))
    gain = lambda job: 100 * (1 - got[job][1] / got[job][0])
    print("per cent under the table at 2^64, share by share: " + " | ".join("T = %d: " % t + ", ".join("%.1f" % gain((t, f, 64, 1390)) for f in SHARES) for t in (9, 13, 17)))
    print("per cent under the table at T = 17 and d = 1,030, share by share: " + " | ".join("2^%d: " % lq + ", ".join("%.1f" % gain((17, f, lq, 1030)) for f in SHARES) for lq in (34, 64)))
    check("each dual lies under its table", all(r[1] < r[0] for r in got.values()))
    check("in 100,000 dimensions the dual at T = 17 and 2^64 returns the table within 0.3%", gain((17, 0.7, 64, 10**5)) < 0.3)
    check("control: in 200 dimensions it lies %.0f%% under the table" % gain((17, 0.7, 64, 200)), gain((17, 0.7, 64, 200)) > 15)
    check("the norm read by length moves no dual at d = 1,390 or 1,030 by 0.1%", all(abs(r[3] / r[1] - 1) < 1e-3 for job, r in got.items() if job[3] in (1390, 1030)))
    print("\n%d of %d checks hold" % (sum(seen), len(seen)))
    sys.exit(0 if all(seen) else 1)
