"""Theorem 2 of proofs/lower-bounds/reject-term.md (every key-free simulator) at unequal shares of the term, for its section 3 and ideas/test-split/joint-term.md.

Run:  python3 term_targets_uneven.py   (about four minutes on four cores)
The setting is that of term_targets.py: 17 of 17 at the reference widths, equal pieces, b0 = 0.0203 with shares 11 : 17 of its square on the two blocks, two bits lost
at level 204, challenges under Rime's filter, all orders in six intervals, and eta, beta_0 and delta left out. The term has theta_1 and theta_2 times a piece's
variance on the blocks. The script searches certificates (certs in _term_targets.py) and evaluates each in full. The theorem also serves if the adversary is given
the key on one block, and the grid takes the best of the three readings. The counts on one score and in two scores are for the normal target and shifts of one length.
"""
import json
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
from _reject_term import square_many
from _term_targets import DIM, TAU, bound, certs, herm, majorant, roots_hermitenorm, solve

np.seterr(all="ignore")
T, B0, SHARE, M2, CAPS, seen = 17, 0.0203, np.array([11, 17]) / 28, 2.706, (24, 34), []
FIRST, SECOND = (1, 3, 10, 20, 30, 50, 100), (0.3, 1, 3, 10, 30, 100)
chi = lambda lq: 2 * np.log(2) / 2.0**lq / 203
shift = lambda th: B0 * np.sqrt(SHARE * (T + np.array(th, float)))


def theorem(job):
    th, lq, part = job
    return np.exp(T * min(c[2] for c in certs(T, np.array(th) / T, lq, M2, np.array(part))))


def sampled(v, th, a, eps, draws=200000):
    """The term l B / a' of the theorem for the certificate v, with its two chi squared variables sampled."""
    e, x, ap, rng = shift(th) ** 2, min(TAU, (128 * M2) ** 0.5), a / (a - 1), np.random.default_rng(1)
    kappa, al, (y, w) = x * e / DIM, 0.51 * ap * (ap - 1), roots_hermitenorm(2 * len(v))
    xi = (e * (1 - M2 / x) + kappa * rng.chisquare(M2 * DIM / x**2, (draws, 2))) @ (1 + np.array(th) + a * kappa) / e.sum()
    big = (v[:-1] * xi[:, None] ** (np.arange(1, len(v)) / 2)) @ herm(len(v) - 1, y)[1:] * eps / v[-1]
    return v[-1] / eps / ap * np.exp((a - 1) * (e / (2 + 2 * np.array(th))).sum()) * ((al * big**2 + majorant(ap, al) * big**4) @ w / w.sum()).mean()


def check(name, holds):
    seen.append(bool(holds))
    print(("ok   " if holds else "FAIL ") + name, flush=True)


if __name__ == "__main__":
    jobs = [(th, lq, part) for lq in CAPS for th, part in [((a, b), (1, 1)) for a in FIRST for b in SECOND] + [((a, a), (1, 0)) for a in FIRST] + [((b, b), (0, 1)) for b in SECOND]]
    with ProcessPoolExecutor() as pool:
        got = dict(zip(jobs, pool.map(theorem, jobs)))
    stored = json.loads((Path(__file__).resolve().parent / "_term_targets.json").read_text())["certs"]
    for lq in CAPS:
        f, cs = stored["%d|%d|%g" % (T, lq, M2)]
        even = theorem(((f * T, f * T), lq, (1, 1)))
        table = min(np.exp(T * solve(B0 * (T + f * T) ** 0.5, f * T, ("chi", chi(lq)), 20)[0]) for f in (0.55, 0.7, 0.85))
        print("2^%d, one share on both blocks, as in term_targets.py: Theorem 2 %.1f, the best table on one score %.1f" % (lq, even, table))
        for th in ((30, 1), (1, 30)):
            nu, mine = shift(th), got[th, lq, (1, 1)]
            one = max(np.exp(T * solve(e @ nu, e * e @ th, ("chi", chi(lq)), 20)[0]) for a in np.linspace(0.05, 1.52, 22) for e in [np.array([np.cos(a), np.sin(a)])])
            order = np.argsort(th)
            two = np.exp(T * square_many(nu[order], np.array(th, float)[order], np.log2(chi(lq)))[0])
            print("  shares %d and %d: Theorem 2 %.1f, or %.2f of that table; for the normal target at these shares one score asks %.0f and two scores %.0f" % (*th, mine, mine / table, one, two), flush=True)
            check("Theorem 2 lies under both counts for the normal target", mine < min(one, two))
        best = np.array([[max(got[(a, b), lq, (1, 1)], got[(a, a), lq, (1, 0)], got[(b, b), lq, (0, 1)]) for b in SECOND] for a in FIRST])
        print("  the best of the three readings; a row for each theta_1, and columns for theta_2 = " + ", ".join(map(str, SECOND)))
        for a, row in zip(FIRST, best):
            print("    %3d: " % a + " ".join("%6.1f" % x for x in row))
        a, b = np.unravel_index(best.argmin(), best.shape)
        print("  the least on the grid: %.1f at %g and %g, or %.2f of the table" % (best.min(), FIRST[a], SECOND[b], best.min() / table))
        check("at one share the new search meets the stored certificates within 1%", abs(even / np.exp(T * min(c[2] for c in cs)) - 1) < 0.01)
        a, _, _, v = certs(T, np.array([30, 1]) / T, lq, M2)[-1]
        eps = 2 * np.log(2) / 2.0**lq
        ratio = [bound(shift((30, 1)) ** 2, np.array(r), a, eps, len(v) - 1, M2, given=v)[4] / sampled(np.array(v), (30, 1), a, eps) for r in ((31, 2), (2, 31))]
        check("at 30 and 1 the term in B is %.2f times its value by sampling from the theorem's text, which takes each block's own kappa" % ratio[0], 0.98 < ratio[0] < 1.05)
        check("control: with the shares swapped in the moments it is %.2f times that value" % ratio[1], ratio[1] < 0.9)
    print("\n%d of %d checks hold" % (sum(seen), len(seen)))
    sys.exit(0 if all(seen) else 1)
