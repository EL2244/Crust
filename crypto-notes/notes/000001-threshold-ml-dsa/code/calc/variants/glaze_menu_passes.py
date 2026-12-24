#!/usr/bin/env python3
"""Attempts for a pass on the menu's rows for 17 signers on ML-DSA-65, beside the bound of Lemma B1 at the deviations of each row (proofs/glaze-menu.md, section 10).
Run: python3 glaze_menu_passes.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; under a minute)

A row at level L takes e^L / (1 - e^-W) attempts for a pass in the mean, with W = 3.5, before the verifier's refusals and whole blocks. Rows and levels are those of Table U2,
whose conditions glaze_menu_join.py tests. The bound is the model of glaze_menu_bound.py, in floating point, for equal Gaussian pieces, so it leaves out host, grid and steering.
Controls: row 44 returns the counts of glaze_menu_bound.out, sampled normal scores meet the rate of a pass, and both fail when the charge or the level is changed.
"""
import re

from _glaze_menu_bound import *
import _glaze_menu_join as join

ok = []
def check(holds, text): ok.append(bool(holds)); print("ok  " if holds else "FAIL", text)
tries = lambda level: exp(level / 1e3) / (1 - exp(-W))
bound = lambda r, room=0.6: [some_set(2.209, *shift_of(r), room / n) for n in (r.units, 2 ** 44)]


def sampled(r, level, count=4_000_000):
    """The share of attempts in which normal scores and the exponential coin sum to a value in [level, level + W), and its standard error."""
    rng, s = np.random.default_rng(r.no), r.big_b * sqrt(r.signers)
    x = rng.normal(-s * s / 2, s, count) + rng.exponential(1.0, count)
    p = ((x >= level / 1e3) & (x < level / 1e3 + W)).mean()
    return p, sqrt(p * (1 - p) / count)


if __name__ == "__main__":
    base = {r.no: r for r in ROWS}[44]
    stored = open(os.path.join(HERE, "glaze_menu_bound.out")).read()
    spread = float(re.search(r"some set, any exact rests \| ([\d.]+)", stored)[1])
    alone = float(re.search(r"charge of 0.6 / 2\^44: some set ([\d.]+)", stored)[1])
    got, off = bound(base), bound(base, 0.3)
    check(abs(got[0] - spread) < 0.01 and abs(got[1] - alone) < 0.05 and abs(off[0] - spread) > 0.3, "control: row 44 gives %.2f and %.1f, as glaze_menu_bound.out; at half the room %.2f differs" % (*got, off[0]))
    rows = [(x[1], join.made(*x)) for x in join.LISTED if x[2] == 17 and x[1] != "K"]
    for _, r in rows[:2]:
        (p, e), (q, _) = sampled(r, r.level), sampled(r, r.level - 100)
        check(abs(p - 1 / tries(r.level)) < 4 * e < abs(q - 1 / tries(r.level)), "control: on row %d one attempt in %.1f of 4,000,000 lands in the window (+- %.1f); at a level lower by 0.1 one in %.1f differs" % (r.no, 1 / p, e / p ** 2, 1 / q))
    print("row, menu | deviations | b_0 | level | attempts for a pass | the bound for some set of 17, with the room on nine parties; on one party")
    for menu, r in [("none", base)] + rows:
        print("%d, %s | %d; %d; %d | %.5f | %.3f | %.1f | %.1f; %.1f" % (r.no, menu, r.dev1, r.dev2, r.dev0, shift_of(r)[0], r.level / 1e3, tries(r.level), *bound(r)))
    print("all controls hold" if all(ok) else "A CONTROL FAILS")
    sys.exit(0 if all(ok) else 1)
