"""Families of owners among 25 holders with 8 corrupt (proofs/seed-engine-coverings.md, section 2 and the last paragraph of section 5).

Run:  python3 coverings_owners.py      (under a minute)

A family separates if the members over each set of 8 meet in this set only. Each family below is tested on all 1,081,575 sets of 8.
Coverings, good members and added sets are those of coverings_sets.py. A set-up sends 32 bytes for each holder of a seed but two, as counted there.
At d = 9 a set of 8 is separated exactly if it lies in two members, and a member holds nine sets of 8, which gives the lower bound.
The greedy pass goes through all sets of nine in rising order, nine times, and takes a set if 9, then 8, ... then 1 of its sets of 8 lie in fewer than two members.
"""
import contextlib
import io
import sys
from math import comb
from pathlib import Path

import numba
import numpy as np

from _coverings import F, N, all_sets, family, inside, members, missed, patch

HERE, bad = Path(__file__).resolve().parent, []
CS = {"__file__": str(HERE / "coverings_sets.py"), "__name__": "part"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "coverings_sets.py").read_text().split('print("d | sets')[0], CS)
every = CS["every"]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def joined(U, d):
    """Sets of 8 that lie in no member, or have a further holder in all members over them."""
    meet = np.full(1 << N, (1 << N) - 1, np.int32)
    C, W = inside(U, d)
    np.bitwise_and.at(meet, C, W.astype(np.int32))
    return int((meet[every] != every).sum())


def with_good(U, d):
    """The covering with the good sets that cores and exact lines add."""
    good = CS["goodness"](d)[0]
    g = np.concatenate([good(U[i:i + 20000]) for i in range(0, len(U), 20000)])
    return np.union1d(U, patch(missed(U[g], d, every), d, good))


@numba.njit(cache=True)
def twice(nines, taken, count):
    for want in range(9, 0, -1):
        for i in range(len(nines)):
            if not taken[i]:
                gain, t = 0, nines[i]
                while t:
                    gain += count[nines[i] ^ (t & -t)] < 2
                    t &= t - 1
                if gain >= want:
                    taken[i], t = True, nines[i]
                    while t:
                        count[nines[i] ^ (t & -t)] += 1
                        t &= t - 1


most = lambda U: int((len(U) - members(U).sum(0)).max())
say = lambda U, d: "%d sets, at most %d seeds at a party, %.2f MB of set-up" % (len(U), most(U), len(U) * (N - d - 2) * 32 / N / 1e6)
nine, ten = family(0), family(1)
good = {9: with_good(nine, 9), 10: with_good(ten, 10)}
print("coverings with their good sets: d = 9, %s; d = 10, %s" % (say(good[9], 9), say(good[10], 10)))

owners = {10: np.union1d(ten, family(4))}
check("d = 10: the family of owners separates: " + say(owners[10], 10), joined(owners[10], 10) == 0)
x = np.union1d(owners[10], good[10])
check("   with the added good sets it separates: " + say(x, 10), joined(x, 10) == 0)
check("   control: the covering with its good sets leaves %d sets of 8 joined to a further holder" % (n := joined(good[10], 10)), n > 0)

print("d = 9: a family that separates has at least 2 C(25, 8) / 9 = %d sets" % -(-2 * comb(N, F) // 9))
nines = np.sort(all_sets(N, 9))
taken, count = np.isin(nines, nine), np.bincount(inside(nine, 9)[0], minlength=1 << N).astype(np.uint8)
twice(nines, taken, count)
owners[9] = nines[taken]
check("   the greedy pass adds %d sets to the covering of %d, and the family separates: %s" % (len(owners[9]) - len(nine), len(nine), say(owners[9], 9)), joined(owners[9], 9) == 0 and np.isin(nine, owners[9]).all())
x = np.union1d(owners[9], good[9])
check("   with the added good sets it separates: " + say(x, 9), joined(x, 9) == 0)
check("   control: without its last added set, %d sets of 8 are joined to a further holder" % (n := joined(np.setdiff1d(owners[9], np.setdiff1d(owners[9], nine)[-1:]), 9)), n > 0)

print("owned masks in place of good members: the family of owners over the covering with its good sets, in sets and in seeds at the busiest party")
for d in (9, 10):
    print("   d = %d: %.2f and %.2f" % (d, len(owners[d]) / len(good[d]), most(owners[d]) / most(good[d])))
sys.exit(1 if bad else 0)
