"""Plans of stored collisions in a Merkle tree whose calls hold a position and no salt.

A site is a node with two known openings. A site with a sites above it needs 2^a claws, one for each choice above.
Below a site one path stays free of sites, and the search for a claw varies what hangs under it."""
from functools import lru_cache
from math import log2, pi, sqrt

CLAW = log2(2 * sqrt(pi / 2)) + 128  # trials of a memoryless search on 256 bits: two collisions in the mean, one of them a claw


def hit(d, t):
    """The chance that one of t queries passes a given node at depth d."""
    return 1 - (1 - 2.0 ** -d) ** t


def plan(t, depth, lam, extra=7):
    """Best set of sites for the value: expected sites met, less lam times the calls of one trial at each claw."""
    @lru_cache(None)
    def V(d, a):
        best = (0.0, 0.0, 0.0, 0, ('stop',))
        if d >= min(depth - 4, 14) or a > 7:
            return best
        v = V(d + 1, a)
        if 2 * v[0] > best[0]:
            best = (2 * v[0], 2 * v[1], 2 * v[2], 2 * v[3], ('split',))
        val = ben = hit(d, t)
        cost = cnt = 0
        for e in range(8):
            if e:
                v = V(d + e, a + 1)
                val += v[0]; ben += v[1]; cost += v[2]; cnt += v[3]
            c = 2 ** a * (e + extra)
            if val - lam * c > best[0]:
                best = (val - lam * c, ben, cost + c, cnt + 2 ** a, ('site', e))
        return best
    return V


def sites(V, d=0, a=0, idx=0):
    """Each site as (depth from the root, index, sites above, length of the free path beside which lower sites hang)."""
    act = V(d, a)[4]
    if act[0] == 'stop':
        return []
    if act[0] == 'split':
        return sites(V, d + 1, a, 2 * idx) + sites(V, d + 1, a, 2 * idx + 1)
    out, j = [(d, idx, a, act[1])], idx
    for i in range(1, act[1] + 1):
        out += sites(V, d + i, a + 1, 2 * j)
        j = 2 * j + 1
    return out


def met(S, t, depth, rnd):
    """The number of sites that t random queries meet."""
    pre = {(d, x >> depth - d) for x in (rnd.getrandbits(depth) for _ in range(t)) for d in range(15)}
    return sum((d, i) in pre for d, i, _, _ in S)
