"""The variance m of a signer's rest against the size of the groups, for Rime with group estimates.

Run: python3 rime_wider_group_sizes.py   (about two minutes on four cores, and 3 GB)
     python3 rime_wider_group_sizes.py --long PROCESSES T N   (the lines of one large row of _rime_wider_group_sizes.txt; up to two core-hours, 3 GB a process)

It serves the section on estimates held by groups of ideas/test-split/rime-wider.md. m is in units of the variance that the
hidden piece keeps, at the best variance gamma of a piece, with noise N_G / (1 - 1 / gamma) as in Lemma 1(c) of
proofs/rime-wider.md. Part 1 takes all groups of one size, where all parties and signer sets are alike (atlas/_rests.py).
Part 2 takes lists drawn by the crate's hash, on which a party has in the mean three times as many groups as pieces
(2 of 25, 3 of 25) or as many (3 of 64, 5 of 25), as on the crate's rows, so that smaller groups take longer lists. It
gives the largest m over all parties and signer sets from the exact posterior (rime_wider_rime_rows.py). The luck of a list
moves m by some percent, so the rows give means over 16 lists for each size, over 4 at 3 of 64, and one list at 5 of 25. On the two large
rows gamma is the best of five values for party 1. The long run stores them, and the default run repeats party 1 on the crate's lists. Controls: part 1 against the posterior at 3 of 10,
where a wrong size must differ, and part 2 at the crate's sizes against the fits of rime_wider_rime_rows.py.
"""
import importlib
import sys
from math import comb, exp, log
from multiprocessing import get_context
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar

import rime_wider_rime_rows as R

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "atlas"))
rest = importlib.import_module("_rests").rest

# Groups for each piece of a party, sizes, and lists for each size. List j has j more groups, so the hash draws it anew.
SMALL = {(2, 25): (3, range(6, 19), 16), (3, 25): (3, range(6, 16), 16)}
LARGE = {(3, 64): (1, range(20, 37, 2), 4), (5, 25): (1, range(7, 13), 1)}
GAMMAS = {(3, 64): (2.8, 3.25, 3.78, 4.4, 5.1), (5, 25): (3.4, 4.0, 4.6, 5.4, 6.4)}


def length(t, n, times, g):
    return times * comb(n - 1, t - 1) * n // g


def listed(t, n, times, g, more=0):
    return R.Groups(t, n, g, length(t, n, times, g) + more)


def least(form, parties):
    """gamma, and the largest m over the signer sets of these parties at that gamma."""
    r = minimize_scalar(lambda x: max(form.party_m(i, exp(x)).max() for i in parties), bounds=(log(1.3), log(60)), method="bounded", options=dict(xatol=0.01))
    return exp(r.x), r.fun


def small(job):
    t, n, g, more = job
    form = listed(t, n, SMALL[t, n][0], g, more)
    return (len(form.groups), form.worst, *least(form, range(n)))


def long_run(processes, t, n):
    print(f"# python3 rime_wider_group_sizes.py --long PROCESSES {t} {n}: T N g, groups, N_G, gamma, m largest, m mean, m largest of party 1 at each gamma")
    times, sizes, lists = LARGE[t, n]
    for g in sizes:
        for more in range(lists):
            R.FORM, gammas = listed(t, n, times, g, more), GAMMAS[t, n]
            with get_context("fork").Pool(processes) as pool:
                first = pool.map(R.task_m, [(0, x) for x in gammas], 1)
                at = int(np.argmin([x.max() for x in first]))
                ms = [first[at]] + pool.map(R.task_m, [(i, gammas[at]) for i in range(1, n)], 1)
            print(t, n, g, len(R.FORM.groups), R.FORM.worst, gammas[at], f"{max(x.max() for x in ms):.5f} {np.mean(ms):.5f}", *(f"{x.max():.5f}" for x in first), flush=True)


def main():
    if sys.argv[1:2] == ["--long"]:
        return long_run(*map(int, sys.argv[2:5]))
    bad = []

    def say(text, ok):
        print(f"  {text}: {'pass' if ok else 'FAIL'}")
        bad.extend([] if ok else [text])

    def show(t, n, m, width=2):
        best = min(m, key=m.get)
        near = [g for g in m if m[g] <= 1.02 * m[best]]
        print(f"{t} of {n} | {2 * n / (t + 1):.1f} | {best}, {m[best]:.3f} | {', '.join(map(str, near))} | "
              + ", ".join(f"{g}: {m[g]:.3f}" for g in m if abs(g - best) <= width))

    head = "T of N | 2N / (T + 1) | best size, m | sizes within 2% of it | m at the sizes near it"
    print("1. All groups of one size\n" + head)
    for t, n in (*SMALL, *LARGE):
        show(t, n, {g: rest(t, t, n, t - 1, (g,)) for g in range(2, n - t + 1)})
    exact = least(R.Groups(3, 10, 5, 0), [0])[1]
    say(f"control, 3 of 10 with all groups of 5: {rest(3, 3, 10, 2, (5,)):.4f}, and {exact:.4f} from the posterior (within 0.001)", abs(rest(3, 3, 10, 2, (5,)) - exact) < 0.001)
    say(f"control, groups of 4 in their place: {rest(3, 3, 10, 2, (4,)):.4f} (not within 0.001)", abs(rest(3, 3, 10, 2, (4,)) - exact) > 0.001)

    print("\n2. Lists drawn by the crate's hash, largest m over all parties and signer sets\n" + head)
    jobs = [(t, n, g, more) for (t, n), (_, sizes, lists) in SMALL.items() for g in sizes for more in range(lists)]
    with get_context("fork").Pool() as pool:
        got = dict(zip(jobs, pool.map(small, jobs, 1)))
    stored = {}
    for x in map(str.split, (HERE / "_rime_wider_group_sizes.txt").read_text().splitlines()):
        if x[0] != "#":
            t, n, g, count = map(int, x[:4])
            stored[t, n, g, count - length(t, n, LARGE[t, n][0], g)] = [float(y) for y in x[3:]]
    for (t, n), (_, sizes, lists) in (SMALL | LARGE).items():
        ms = {g: [(got | stored)[t, n, g, more][3] for more in range(lists)] for g in sizes}
        show(t, n, {g: np.mean(x) for g, x in ms.items()}, 6)
        named = R.GROUPS.get((t, n), (2 * n // (t + 1),))[0]  # the crate's size, where it has a row
        for g in sorted({min(ms, key=lambda g: np.mean(ms[g])), named}) if lists > 1 else ():
            print(f"   size {g}: {np.mean(ms[g]):.3f} +- {np.std(ms[g], ddof=1) / lists ** 0.5:.3f} in the mean of {lists} lists, from {min(ms[g]):.3f} to {max(ms[g]):.3f}")
    say("on the large rows the best gamma lies inside its five values, for each list", all(GAMMAS[k[:2]][0] < x[2] < GAMMAS[k[:2]][-1] for k, x in stored.items()))
    fit, x = R.ROWS["groups", 3, 25], got[3, 25, 12, 0]
    say(f"control, the crate's list at 3 of 25: {x[0]:,} groups, N_G {x[1]}, m {x[3]:.4f} (the fit: {fit['family']:,}, {fit['worst']}, {fit['m_max']:.4f})",
        x[:2] == (fit["family"], fit["worst"]) and abs(x[3] / fit["m_max"] - 1) < 0.002)
    for (t, n), gammas in GAMMAS.items():
        g, fit = R.GROUPS[t, n][0], R.ROWS["groups", t, n]
        x, form = stored[t, n, g, 0], listed(t, n, LARGE[t, n][0], g)
        again = form.party_m(0, x[2]).max()
        say(f"{t} of {n} with groups of {g}, party 1 again at gamma {x[2]}: {again:.4f} (stored {x[5 + gammas.index(x[2])]:.4f})", abs(again - x[5 + gammas.index(x[2])]) < 1e-4)
        say(f"control, the same row: {int(x[0]):,} groups, N_G {int(x[1]):,}, m {x[3]:.4f} largest and {x[4]:.4f} mean (the fit: {fit['family']:,}, {fit['worst']:,}, "
            f"{fit['m_max']:.4f}, {fit['m_mean']:.4f})", (x[0], x[1]) == (fit["family"], fit["worst"]) and abs(x[3] / fit["m_max"] - 1) < 0.002)
    print("\nall checks pass" if not bad else "\nFAILED: " + "; ".join(bad))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
