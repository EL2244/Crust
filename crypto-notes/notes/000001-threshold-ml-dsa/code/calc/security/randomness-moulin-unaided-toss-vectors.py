"""Unaided Moulin: an honest new party of a resharing whose build derives other vectors from toss 4, with and without a hash of these vectors in the digest (specs/moulin-unaided.md, 6.1 and 9).

Run: python3 randomness-moulin-unaided-toss-vectors.py   (about six minutes; it needs a C compiler)

The parties are those of the second program, at full size (_moulin_unaided_plays.py). An unequal build lies outside the model, where such a party counts as corrupt.
All old parties are honest and on true builds. The new committee is 3 of 4: party 1 has the flaw, party 2 is true, and parties 3 and 4 and the coordinator are corrupt.
The lists for C9 have no pad. Party 1 lists fb(1) + <cv', f(1)>. With the same sums at their own points the cheaters get bl + <cv', M>, and bl + <cv, M> opens.
They fit their lists to the three other points, so C9 passes, and with no hash the loading opens K - M. Each run spends consents and shows six equations modulo P in the 5,895 values of K.
"""
import numba
import numpy as np

import _moulin_unaided_plays as K
from _moulin_unaided_plays import P, WHOLE

FLAW = K.Rule("a flaw: vector n reads the stream of number n - 1", ("deal", 'G("toss", self.run.sid, 4, total, n, 0)', 'G("toss", self.run.sid, 4, total, n - 1, 0)'))
after = lambda name, dg: K.Rule(name, ("deal", "        self.cv = cv = ", "        before = self.run.dg\n        self.cv = cv = "),
                                ("deal", "\n    def check(self, got):", "        self.run.dg = %s\n\n    def check(self, got):" % dg))
BARE = after("the digest takes in no hash of the vectors", "before")
HASHED = after("the digest takes in a hash of the vectors", 'Hash("vectors", before, *[pack(v, P) for v in cv])')
NK = 5895
at = lambda x, points: sum(K.mul(v, w) for v, w in zip(points.values(), K.lagrange([(j - x) % P for j in points], P))) % P


def groups(true, first):
    g, new = K.Group(true, "vectors", 2, 3), K.Group(true, "vectors/new", 3, 4, {3, 4}, order=1)
    g.keygen()
    new[1].build = first
    return g, new


def run(g, new, fitted=True, lattice=False, until=12):
    """One run of the move. Gives the session, and the six equations if the loading opened."""
    s = g.open_reshare([1, 2], new, lattice=lattice).run(until=4)
    mem = s.memory(0)
    cv, listed = mem["deal"].cv, {j: s.values(4, 128 + j, "c9/points") for j in (1, 2)}
    first = WHOLE.encoding.G("toss", mem["run"].sid, 4, mem["run"].toss_total(4, mem["news"], mem["coms"][4], mem["got"]["toss-4"]), 0, 0).uniform(NK, P)
    other, opened = np.concatenate([first[None], cv[:-1]]), sum(s.values(4, i, "c9/open") for i in (1, 2)) % P
    deals = {j: s.memory(128 + j)["deal"] for j in (3, 4)}
    both = at(0, {1: listed[1]} | {j: (d.fb + K.mul(other, d.f).sum(axis=1)) % P for j, d in deals.items()})
    for j, d in deals.items() if fitted else ():
        d.listed.own = K.pack(at(j, {0: opened} | listed), P)
        s.put(4, 128 + j, "c9/points", d.listed.own)
    if s.run(until, K.onward).aborts:
        return s, None
    rows = (other - cv) % P
    return s, (rows, (both - opened + K.mul(rows, K.unpack(s.got[11][0]["load"], NK + 1301, P)[:NK]).sum(axis=1)) % P)


def one_run(true, first, **how):
    g, new = groups(true, first)
    s, seen = run(g, new, **how)
    if seen is None:
        return False, "refused by " + ", ".join("%s at party %d" % (c, i) for i, c in sorted(s.aborts.items()) if not s.places[i].corrupt)
    exact = int((K.mul(seen[0], K.judge_secret(g)).sum(axis=1) % P == seen[1]).sum())
    return exact == 6, "%d of 6 are exact" % exact + ", and the move passes all checks" * s.passed()


@numba.njit(parallel=True)
def clear(M, c, low, high, first):
    """Takes row c, whose pivot is 1, off the rows from low to high, in the columns from first on."""
    for r in numba.prange(low, high):
        f = M[r, c]
        g = f / P
        for k in range(first, M.shape[1]):
            y = M[r, k] - (f * M[c, k] - np.int64(g * M[c, k]) * P)
            y += (y >> 63) & P
            y += (y >> 63) & P
            y -= P
            M[r, k] = y + ((y >> 63) & P)


def eliminate(M):
    """Gaussian elimination modulo P, in place. The last column ends as the solution."""
    n = M.shape[1] - 1
    for c in range(n):
        r = c + int(np.flatnonzero(M[c:, c])[0])
        M[[c, r], c:] = M[[r, c], c:]
        M[c, c:] = K.mul(M[c, c:], pow(int(M[c, c]), -1, P))
        clear(M, c, c + 1, len(M), c + 1)
    for c in reversed(range(n)):
        clear(M, c, 0, c, n)


def many_runs():
    g, new = groups(K.build(BARE), K.build(BARE, FLAW))

    def part(k, n):
        for p in g.places + new.places:
            p.rand = K.Source("part %d/%d/%d" % (k, p.i, p.for_keygen))
        return np.concatenate([np.column_stack(run(g, new)[1]) for _ in range(n)])
    M = np.concatenate(K.each([lambda k=k: part(k, 61 + (k < 7)) for k in range(16)]))
    numba.set_num_threads(min(4, numba.get_num_threads()))
    eliminate(M)
    whole = (M[:NK, NK] == K.judge_secret(g)).all()
    return bool(whole) and K.judge_key(g.pk, K.centred(M[:1280, NK], P)), "%d runs, and all of K, with the MAC key" % (len(M) // 6)


SIX = ("equations in K show", "none shows")
K.table([("event", "no hash, one run on the lattice engine", lambda: one_run(K.build(BARE), K.build(BARE, FLAW), lattice=True, until=None), SIX),
         ("control", "the cheaters do not fit their lists", lambda: one_run(K.build(BARE), K.build(BARE, FLAW), fitted=False), SIX),
         ("control", "no flaw", lambda: one_run(K.build(BARE), K.build(BARE)), SIX),
         ("control", "the digest takes in the hash", lambda: one_run(K.build(HASHED), K.build(HASHED, FLAW)), SIX)])
result = many_runs()
K.table([("event", "no hash, runs that end after the loading, with the engine as ideal", lambda: result, ("the key", "no key"))])
