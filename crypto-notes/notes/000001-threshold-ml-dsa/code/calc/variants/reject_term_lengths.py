"""A search for linear sharings in which unequal lengths, on pieces of unequal widths, lower the exponent of local tests, for section 9 of proofs/lower-bounds/reject-term.md.

Run:  python3 reject_term_lengths.py   (about nine minutes on four cores)
The model is that of Theorem B1 in proofs/rime-variants.md. A sharing is a matrix G with unit diagonal over the sets U of T - 1 parties, so that each such set misses one unit
of the key, and for each set S of T signers weights W_j(U), which are 0 for j in U and sum to 1 over j. Signer j's part has the squared length V_j = W_j G^-1 W_j.
No symmetry is asked of G or W. A signer's exponent is taken as linear in the length of its part over the width of its piece. The best widths at a fixed sum of variances
then put the factor (mean of V_j^p)^(1/2p) on the exponent of S, at p = 1/3, where equal lengths give the root of F(T, N). An exponent that is convex in the length, or a term that
damps a narrow piece more, gives a larger p, and the factor grows with p. The search lowers the geometric mean of the factor over all S, which is at most the factor of the worst S. Each step solves for W, then weighs
each V_j by the slope V_j^(p - 1), then solves for G. A start holds uneven weights for 20 steps, so that the sharing becomes uneven, and is then set free for 40 steps.
This is a local search from five starts, for tests with no hints. Two starts run again at p = 0.01, which favours unequal lengths more.
"""
import itertools
import sys
from concurrent.futures import ProcessPoolExecutor
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path

import numpy as np

spec = spec_from_file_location("sharing", Path(__file__).resolve().parent.parent / "rime" / "_sharing.py")
sharing = module_from_spec(spec)
spec.loader.exec_module(sharing)
CASES, HOLD, FREE, seen = ((6, 11), (7, 10), (5, 9), (3, 5)), 20, 40, []
STARTS = {  # the first weights of the signers s of one set
    "by rank in the set": lambda s, n, rng: np.exp(2 * np.arange(len(s)) / len(s)),
    "by rank, steep": lambda s, n, rng: np.exp(8 * np.arange(len(s)) / len(s)),
    "by party": lambda s, n, rng: np.exp(4 * np.array(s) / n),
    "one long part": lambda s, n, rng: np.array([0.01] + [1.0] * (len(s) - 1)),
    "random": lambda s, n, rng: np.exp(2 * rng.standard_normal(len(s))),
}


def search(job):
    """The mean factor and the range of V at the end of the hold, the least mean factor met, and the range of V at the end."""
    t, n, p, start = job
    blind, sets, rng = list(itertools.combinations(range(n), t - 1)), [list(s) for s in itertools.combinations(range(n), t)], np.random.default_rng(1)
    m, outside = len(blind), [np.ix_(*2 * [[i for i, u in enumerate(blind) if j not in u]]) for j in range(n)]
    lam, g, d, log = np.array([STARTS[start](s, n, rng) for s in sets]), np.eye(m), np.ones(m), []
    for step in range(HOLD + FREE):
        cov, b = np.linalg.inv(g), np.zeros((n, m, m))
        for j, f in enumerate(outside):
            b[j][f] = np.linalg.inv(cov[f])
        w = np.zeros((len(sets), t, m))
        for k, s in enumerate(sets):  # the least of sum lam_j V_j over W, by its dual
            y = np.linalg.solve(sum(b[j] / x for j, x in zip(s, lam[k])), np.ones(m))
            w[k] = [b[j] @ y / x for j, x in zip(s, lam[k])]
        v = ((w @ cov) * w).sum(2)
        assert np.allclose(w.sum(1), 1) and np.allclose(np.diag(g), 1)
        log.append((np.exp(np.log((v**p).mean(1)).mean() / (2 * p)), v.min(), v.max()))
        if step >= HOLD - 1:
            lam = np.minimum(v, 20) ** (p - 1)  # the cap acts only in the control, and keeps the systems well conditioned
        x = (w * np.sqrt(lam / (lam * v).sum(1)[:, None])[:, :, None]).reshape(-1, m)
        c = x.T @ x
        for _ in range(3):  # the least trace of G^-1 C at a unit diagonal, by a fixed point for the multipliers d
            e, q = np.linalg.eigh(np.sqrt(np.outer(d, d)) * c)
            h = (q * np.sqrt(np.maximum(e, 1e-18))) @ q.T
            d = np.diag(h).copy()
        g = h / np.sqrt(np.outer(d, d))
    return (*log[HOLD - 1], min(x[0] for x in log), *log[-1][1:])


def check(name, holds):
    seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


if __name__ == "__main__":
    jobs = [(t, n, p, s) for t, n in CASES for p, starts in ((1 / 3, STARTS), (0.01, ("by rank, steep", "random")), (-4, ("random",))) for s in starts]
    with ProcessPoolExecutor() as pool:
        got = dict(zip(jobs, pool.map(search, jobs)))
    for t, n in CASES[::-1]:
        f = float(sharing.best(t, n))
        print("%d of %d: F = %.3f, its root %.3f. Mean factor (range of V) after the hold; the least mean factor met (range of V at the end)" % (t, n, f, f**0.5))
        for job in jobs:
            if job[:2] == (t, n) and job[2] > 0:
                print("  p = %.2f, %-19s %.2f (%.1f to %.1f); %.3f (%.2f to %.2f)" % (job[2], job[3] + ":", *got[job]))
        check("no start passes under the root of F, and each returns to within 0.1% of it", all(-1e-6 < got[job][3] / f**0.5 - 1 < 1e-3 for job in jobs if job[:2] == (t, n) and job[2] > 0))
        gain = 1 - got[t, n, -4, "random"][3] / f**0.5
        check("control: at p = -4, which rewards one short part, the same search gains over 1%", gain > 0.01)
    print("\n%d of %d checks hold" % (sum(seen), len(seen)))
    sys.exit(0 if all(seen) else 1)
