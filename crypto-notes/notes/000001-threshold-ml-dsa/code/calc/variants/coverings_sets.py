"""The families of proofs/seed-engine-coverings.md, rebuilt and tested on all sets of 8 among 25.

Run:  python3 coverings_sets.py      (about four minutes)
"""
import sys
from math import comb

import _cores as CO
import _rounding_costs as RC
from _coverings import *
from _exact_gates import CODES, columns

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


every = all_sets(N, F)
check("there are %d sets of 8" % len(every), len(np.unique(every)) == comb(N, F))

# roles that the profile fixes, in all 25 turns: three matrices of cores, both codes of the rounding, runs of nine leaders, and the circulant code of exact lines
spread = lambda m: [p for p, c in m["cols"] for _ in range(c)]
CORES = [m for m in CO.MATRICES if m["f"] == 8 and (m["k"], m["dealers"]) in ((6, 21), (5, 17), (5, 20))]
ROUND = [[[v >> i & 1 for i in range(k)] for v in cols] for k, cols in RC.CODES[25, 8]]
G = np.array(columns(CODES[25, 8])[N:]).T


def goodness(d, rounding=False):
    """Sets that hold the support of no sum of rows. For the rounding, the supports of rows with eight ones are listed apart."""
    if rounding:
        small = np.array(turns(s for c in ROUND for s in supports(c, 2, d)))
        return lambda U, but=0: ((U[:, None] & small == small) & (small != but)).sum(1) == 0, [s for s in small if int(s).bit_count() == F]
    small = np.array(turns([s for m in CORES for s in supports(spread(m), Q, d)] + [(1 << F + 1) - 1]))

    def good(U):
        A = G[places(U, d)[:, :, None], places(((1 << N) - 1) ^ U, N - d)[:, None, :]]      # a sum of rows that vanishes off U reads only rows in U
        return np.concatenate([(U[i:i + 999, None] & small == small).sum(1) == 0 for i in range(0, len(U), 999)]) & full_rank(A, Q) & full_rank(A, P)
    return good, []


def named(U, s, d, good):
    """The member that a row with support s names: one of the family if one holds no other support, else a new set."""
    X = U[U & s == s]
    X = X[good(X, s)]
    return int(X[0]) if len(X) else next(V for x in combinations([j for j in range(N) if not s >> j & 1], d - F) for V in [int(s) | mask(x)] if good(np.array([V]), s)[0])


def ranks(X, name):
    """Whether both codes of the rounding have full rank modulo 2 off each set, in all turns, with a unit column for each row that names the set."""
    out = np.ones(len(X), bool)
    for A in (np.array(c).T for c in ROUND):
        for r in range(N):
            unit = np.array([X == name.get(mask((np.nonzero(row)[0] + r) % N), -1) for row in A]).T[:, :, None] * np.eye(len(A), dtype=np.int64)
            out &= full_rank(np.concatenate([A[None] * ~np.roll(members(X), -r, 1)[:, None, :A.shape[1]], unit], 2), 2)
    return out


print("d | sets, bound by counting | seeds at a party | for cores and exact lines, then for the rounding: not good, sets of 8 in no good set, added; in all, most at a party, MB of set-up")
for line, d in enumerate((9, 10, 11, 12)):
    U = family(line)
    held = len(U) - members(U).sum(0)
    check("d = %d: each set of 8 lies in one of %d sets (%d by counting); a party holds %d to %d seeds" % (d, len(U), -(-comb(N, F) // comb(d, F)), held.min(), held.max()), len(missed(U, d, every)) == 0)
    for rounding in (False, True)[:2 if d < 11 else 1]:
        good, rows = goodness(d, rounding)
        g = np.concatenate([good(U[i:i + 20000]) for i in range(0, len(U), 20000)])
        own = np.array([named(U, s, d, good) for s in rows], np.int64)
        W = np.union1d(U[g], own)
        left = missed(W, d, every)
        more = patch(left, d, good)
        W, new = np.concatenate([W, more]), np.setdiff1d(np.concatenate([more, own]), U)
        total = len(U) + len(new)
        check("   %s: %d, %d, %d; %d, %d, %.2f" % ("rounding" if rounding else "cores, lines", (~np.isin(U, W)).sum(), len(left), len(new), total, (held + len(new) - members(new).sum(0)).max(), total * (N - d - 2) * 32 / N / 1e6),
              len(missed(W, d, every)) == 0 and good(more).all() and total == len(np.union1d(U, W)))
        if rounding:      # the same test by ranks modulo 2, where a row keeps its last summand off the member that it names
            X, name = W if d == 10 else np.concatenate([U[g][::40], own, more]), dict(zip(map(int, rows), map(int, own)))
            check("      %d of %d rows name a member of the family; ranks off %d of these sets, for each code and turn" % (np.isin(own, U).sum(), len(rows), len(X)), ranks(X, name).all())
            check("      control: with no last summand ranks fail off each named member", not ranks(own, {}).any())
        else:      # the same test by ranks, with no list of supports: all members that are taken as good at d = 10, and a sample at the others
            X = members(W if d == 10 else np.concatenate([W[:g.sum():40], W[g.sum():]]))
            check("      ranks off %d of these sets, for each matrix and turn" % len(X), all(full_rank(A[None] * ~np.roll(X, -r, 1)[:, None, :A.shape[1]], Q).all() for A in (np.array(spread(m)).T for m in CORES) for r in range(N)))
    if d in (10, 12):
        X = members(U)
        check("control: ranks fail off %d members of the plain covering" % (n := int(sum(~full_rank(A[None] * ~np.roll(X, -r, 1)[:, None, :A.shape[1]], Q) for A in (np.array(spread(m)).T for m in CORES) for r in range(N)).astype(bool).sum())), n > 0)
U = ten = family(1)
check("control: with one orbit left out, %d sets of 8 lie in no set" % len(x := missed(U[np.isin(U, np.setdiff1d(U, (1 << group("line")[:, [0, 2, 4, 5, 6, 7, 8, 9, 11, 12]]).sum(1)))], 10, every)), len(x) > 0)
check("control: the circulant code has full rank off each of 2,000 sets of 8, and not off the support of a row",
      full_rank(G[places(every[::541], 8)[:, :, None], places(((1 << N) - 1) ^ every[::541], 17)[:, None, :]], Q).all() and not goodness(9)[0](np.array([mask([0] + list(np.nonzero(G[0])[0]))])).any())


def meet(U, d):
    C, W = inside(U, d)
    order = np.argsort(C, kind="stable")
    C, W = C[order], W[order]
    at = np.r_[0, np.nonzero(np.diff(C))[0] + 1]
    return C[at], np.bitwise_and.reduceat(W, at)


both = np.union1d(ten, family(4))
C, W = meet(both, 10)
check("the larger family of %d sets of ten separates: the members over each set of 8 meet in this set only; %.2f MB of set-up" % (len(both), len(both) * 13 * 32 / N / 1e6), len(C) == comb(N, F) and (C == W).all())
C, W = meet(ten, 10)
check("control: the covering alone leaves %d sets of 8 with a further party in all their members" % (C != W).sum(), (C != W).any())


def outside(V):
    """Sets of 8 in no member of a second family."""
    seen = np.zeros(1 << N, bool)
    for c in range(F + 1):      # sets with c helpers: walk down from the members
        a, b = all_sets(17, F - c), all_sets(8, c) << 17
        for h in b:
            has = V[V & h == h] & (1 << 17) - 1
            got = np.zeros(1 << 17, bool)
            got[has] = True
            for j in range(17):      # closed under taking subsets
                v = got.reshape(-1, 2, 1 << j)
                v[:, 0] |= v[:, 1]
            seen[a[got[a]] | h] = True
    return every[~seen[every]]


fill = lambda C, among, n: C | mask([j for j in among if not C >> j & 1][:n - sum(C >> j & 1 for j in among)])
print("second families for 17 signers: size of a set | sets | seeds at a signer, at a helper | MB of set-up")
for low in (15, 14, 13, 12):
    V = second(17, low)
    lost = outside(V)      # a set that the mix misses takes a member of its own
    V = np.concatenate([V, np.array([fill(fill(int(C), range(17), F), range(17, N), low - F) for C in lost], np.int64)])
    size, left = members(V).sum(1), outside(V)
    held = len(V) - members(V).sum(0)
    check("   %d | %d | %d, %d | %.2f; sets of 8 in no member: %d" % (low, len(V), held[:17].max(), held[17:].max(), len(V) * (N - low - 2) * 32 / N / 1e6, len(left)),
          len(left) == 0 and size.max() == low and members(V)[:, :17].sum(1).max() == F)
check("control: at size 12, without the last members of their own, %d sets of 8 lie in no member" % len(lost), len(lost) > 0)
sys.exit(1 if bad else 0)
