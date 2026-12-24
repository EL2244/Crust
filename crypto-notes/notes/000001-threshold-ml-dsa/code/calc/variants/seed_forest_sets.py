"""The forests for moves of keys on seeds, built and tested.

Run:  python3 seed_forest_sets.py      (about four minutes)

A row gives the keys that a set-up sends, at 32 bytes each: in the mean, at the busiest sender and at the busiest receiver.
"""
import sys

from _coverings import family, inside, second
from _seed_forest import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def under(U, allowed, n):
    """A family inside 'allowed' that holds a set with one more member over each set of U, by a greedy pass in rounds."""
    names, at = np.unique(above(U, n), return_inverse=True)
    at, ok, left, out, r = at.reshape(len(U), -1), np.isin(names, allowed), np.arange(len(U)), [], 0
    while len(left):
        a = at[left]
        count = np.bincount(a.ravel(), minlength=len(names)) * ok
        top, r = count.max(), r + 1
        score = np.where(count[a] == top, mix(names[a], r) + 1, 0)
        won = np.bincount(a[np.arange(len(a)), score.argmax(1)][score.max(1) > 0], minlength=len(names)) == top
        out.append(names[won])
        left = left[~won[a].any(1)]
    return np.sort(np.concatenate(out))


def row(name, levels, n, a, spare=0):
    sets, par, holders = forest(levels, n, max(a, spare))      # more tops share the load better
    d, kB = int(size(levels[0], n).min()), 32 / 1e3
    turns = [drops(sets, par, holders, n, np.random.default_rng(i).permutation(n)[:a].tolist()) for i in range(8)]
    sent, got, _ = loads(sets, par, holders, n)
    one, most = loads(sets, par, holders, n, range(min(a, 1))), loads(sets, par, holders, n, range(a))
    up, depth = np.where(par > 0, np.searchsorted(sets, par), -1), 0
    at = np.arange(len(sets))
    while (at >= 0).any():
        at, depth = up[at[at >= 0]], depth + 1
    kept = got + np.bincount([j for h in holders.values() for j in h[:2]], minlength=n)
    check("%s, a = %d | %d, %d, %d, %d | %.1f, %.1f, %.1f | %.1f, %.1f | %.1f, %.1f | %.3f, %.3f, %.1f | %.3f, %.0f" % (
        name, a, len(levels[0]), len(sets), len(holders), depth, sent.mean() * kB, sent.max() * kB, got.max() * kB, len(levels[0]) * (n - d - 2) / n * kB, len(levels[0]) / n * kB,
        kept.max() * kB, (~bits(levels[0], n)).sum(0).max() * kB, one[2] / sent.sum(), most[2] / sent.sum(), most[0].max() * kB,
        np.mean([x[0] for x in turns]) / sent.sum(), max(x[1].max() for x in turns) * kB),
        all(tested(U, sets, par, holders, n, a) for U in levels) and sent.sum() == got.sum() >= len(levels[0]))
    return sets, par, holders


print("family | wanted sets, nodes, tops, depth | kB sent in the mean, at most, received at most | one maker for each set, the floor | kB stored, with all seeds | share of new keys with one and with a absent, kB sent at most then | a drop out in turn: keys that go again, over those of a calm run, and kB sent at most")
for n, f in ((4, 1), (7, 2), (10, 3), (13, 4), (16, 5), (19, 6)):
    x = row("all sets of %d among %d" % (f, n), [all_sets(n, f)], n, f)
every, nine, ten = all_sets(25, 8), family(0), family(1)
row("all sets of 8 among 25, under the covering by nine", [every, nine], 25, 8)
row("the same, under the covering by ten", [every, under(every, np.unique(inside(ten, 10, 9)[0]), 25), ten], 25, 8)
for name, U, d in (("nine", nine, 9), ("ten", ten, 10)):
    for a in (25 - d - 9, 25 - 2 * d - 1):
        row("the covering by %s" % name, [U], 25, a)
for n, a in ((17, 0), (19, 2), (20, 3), (21, 4), (23, 6)):
    row("a crew of %d, all sets of 8" % n, [all_sets(n, 8)], n, a, max(a, 3))
rest = every[every & 1 == 0]
y = row("the sets of 8 without one place", [rest, nine[nine & 1 == 0]], 25, 8)
sent, got, _ = loads(*y, 25)
tops = lambda j: got[j] == sum(j in h[2:] for h in y[2].values())      # a place that lies in no node is sent keys of tops only
check("there this place is sent keys of tops only, %.1f kB, and the 24 others send %.1f and get %.1f in the mean" % (got[0] * .032, sent[1:].mean() * .032, got[1:].mean() * .032), tops(0))
check("control: each of the others is sent more than keys of tops", not any(tops(j) for j in range(1, 25)))
row("the family of sets of ten that separates", [np.union1d(ten, family(4))], 25, 6)
for low in (15, 14):
    row("the second family for 17 signers, sets of %d" % low, [np.unique(second(17, low))], 25, 0, 3)
groups = [combinations(g, 9) for g in (range(12), range(12, 25))]
covers = {sum(1 << j for j in A) | 1 << j for g in groups for A in g for j in range(25) if j not in A}
row("keys for covers on nine slots", [np.array(sorted((1 << 25) - 1 - b for b in covers))], 25, 0, 3)
sets, par, holders = x
wrong = par.copy()
at = np.nonzero(par)[0][0]
wrong[at] = next(s for s in sets if s & sets[at] != sets[at])
check("control: a parent that does not contain its child is refused", not tested(all_sets(19, 6), sets, wrong, holders, 19, 6))
check("control: so is a forest with a wanted set left out, and one with tops that are too large", not tested(all_sets(19, 6), sets[1:], par[1:], holders, 19, 6) and not tested(all_sets(19, 6), sets, par, holders, 19, 7))
sys.exit(1 if bad else 0)
