#!/usr/bin/env python3
# python3 resets-moulin-unaided-pool.py   (about three minutes)
# Exact count, on a toy, for Lemmas 5 and 8 of proofs/resets-moulin-unaided.md: lazy pads and a pool, under hits that the adversary picks from its view.
# Three honest parties. Party i holds u_i = x_i + (zero-share in Z_3) and a coin zeta_i, and a hit party also sends on versions u_i + eps. Each message
# leaves under a zero-share in Z_4: f1(u, zeta) - mw_i on input 1 and f2(u, zeta) on input 2, which close, and f3(u, zeta) on input 3, a side branch.
# Only x_0 = x - x_1 - x_2 and mw_0 are secret. The real game draws each edge between two parties. The simulator follows the three rules of Game 4+,
# and draws the sum on input 1 uniformly, as the first row of Table 4 does. It reads x only through the virtual element: f1 when the sum of f1 opens,
# and f2 at the closing of input 2. On these tables f1 fixes f2. We compare the joint laws of (view, x), for three adversaries.
# All of it is ideal: uniform edges, and no commitments (label check), encryptions, rounding of the key step or corrupt party.
# A distance above 0 in a control speaks of one simulator. The two lines on guesses give a bound for each simulator that reads x only in this way.
import itertools
from collections import Counter
from fractions import Fraction as Fr
from multiprocessing import Pool

import numpy as np

Q, G = 3, 4
F = {1: lambda u, z: (2 * u - z + (u == 2)) % G,  # not additive in u
     2: lambda u, z: (u + z) % Q,                 # reduced modulo Q, sent modulo G
     3: lambda u, z: (2 * u + z) % Q}             # the same under another challenge
X12, MW12 = (1, 2), (3, 1)                        # named shares of parties 1 and 2
ZETA = [(0, 2), (1, 1)]                           # a biased coin: weights 2 and 1


def chain(api, hits):
    """Versions on two inputs that close. Each hit party sends all three versions on input 1."""
    v = [api.send(0, 1, 0)]
    h = v[0] % 3                                  # the first hit depends on the view
    api.hit(h)
    v += [api.send(h, 1, 1)] + [api.send(i, 1, 0) for i in (1, 2)]      # input 1 closes here
    v += [api.send(h, 1, 2), api.opened()]        # the sum of f1, as the opening of W shows it
    h2 = (h + 1 + (v[-1] + v[1]) % 2) % 3
    last = 3 - h - h2
    v += [api.send(h2, 2, 0)]
    if hits >= 2:
        api.hit(h2)
        v += [api.send(h2, 2, 2), api.send(h2, 1, 1), api.send(h2, 1, 2)]
    v += [api.send(h, 2, 1), api.send(h, 2, 2), api.send(last, 2, 0)]   # input 2 closes here
    if hits >= 3:
        api.hit(last)
        v += [api.send(last, 1, 1), api.send(last, 1, 2)]
    return v


def side(api, hits):
    """A side branch, on which the good party never sends."""
    v = [api.send(0, 1, 0)]
    h = v[0] % 3
    api.hit(h)
    v += [api.send(h, 3, 0), api.send(h, 3, 1)]
    h2 = (h + 1 + (v[1] + v[2]) % 2) % 3
    v += [api.send(h, 1, 1)] + [api.send(i, 1, 0) for i in (1, 2)] + [api.opened()]
    api.hit(h2)
    return v + [api.send(h2, 3, 2), api.send(h2, 3, 0), api.send(h2, 1, 1)]


def origin(api, hits):
    """The first process of h that sends on input 2 holds a false origin for the good party."""
    v = [api.send(0, 1, 0)]
    h = v[0] % 3
    api.hit(h)
    v += [api.send(h, 1, 1)] + [api.send(i, 1, 0) for i in (1, 2)] + [api.opened()]
    h2 = (h + 1 + (v[-1] + v[1]) % 2) % 3
    last = 3 - h - h2
    v += [api.send(h, 2, 1, last), api.send(h2, 2, 0), api.send(last, 2, 0)]        # input 2 closes here
    api.hit(h2)
    return v + [api.send(h, 2, 2), api.send(h2, 2, 1), api.send(h, 2, 0, last)]


class Real:
    """All values of the edges of two inputs, of mw_0 and of one edge under a false origin at once, as arrays."""

    def __init__(s, x, e0, zeta, other, false):
        grid = np.indices((G,) * 7 + (G if false else 1,)).reshape(8, -1).astype(np.int8)
        s.n, s.at = grid.shape[1], np.arange(grid.shape[1])
        zs = lambda t: [t[0] + t[1], -t[0] + t[2], -t[1] - t[2]]        # the edges 01, 02 and 12
        s.u, s.z = np.array([(a + b) % Q for a, b in zip([x - sum(X12), *X12], zs(e0))]), np.array(zeta)
        s.edge = {1: grid[0:3], other: grid[3:6]}
        s.pad = {l: np.array(zs(t)) for l, t in s.edge.items()}
        s.mw, s.false = np.array([grid[6], grid[6] * 0 + MW12[0], grid[6] * 0 + MW12[1]]), grid[7]
        s.first = np.full((3, s.n), -1, np.int8)

    def send(s, i, l, eps, peer=None):
        m = F[l]((s.u[i] + eps) % Q, s.z[i]) + s.pad[l][i, s.at]
        if l == 1:
            m = m - s.mw[i, s.at]
            s.first[i, s.at] = np.where(s.first[i, s.at] < 0, eps, s.first[i, s.at])
        if peer is not None:                      # another value in place of the edge to this peer
            m = m + np.where(i < peer, 1, -1) * (s.false - s.edge[l][i + peer - 1, s.at])
        return m % G

    def hit(s, i): pass
    def opened(s): return sum(F[1]((s.u[i] + s.first[i]) % Q, s.z[i]) for i in range(3)) % G


class Sim:
    """mode: pool; free (no condition at the closing of input 2); no shift (the sums leave out the versions of first senders); no term (rule 3 left out);
    inside (m_i is the message as sent, with the term of rule 3); named (parties 1 and 2 hold the list, and party 0 the virtual element); shown (the last hit shows the virtual element)."""

    def __init__(s, x, lst, zv, spare, r, mode):
        s.lst, s.virt, s.spare = list(lst), ((x - sum(u for u, _ in lst)) % Q, zv), spare
        s.r, s.el, s.m, s.first, s.D, s.mode, s.holder = list(r), {}, {}, {}, {}, mode, None
        if mode == "named":
            s.el, s.lst = {1: s.lst[0], 2: s.lst[1]}, []

    def hit(s, i):
        if i not in s.el:
            if s.lst:
                s.el[i] = s.lst.pop(0)
            else:                                 # nothing is left to show: a fresh element of the true law stands in
                s.el[i], s.holder = (s.virt if s.mode == "shown" else s.spare), i

    def f(s, l, e, eps): return F[l]((e[0] + eps) % Q, e[1])

    def total(s, l):
        t = sum(s.f(l, e, s.first[i, l] * (s.mode != "no shift")) for i, e in s.el.items() if i != s.holder)
        return t + sum(s.f(l, e, 0) for e in s.lst) + s.f(l, s.virt, s.first.get((s.holder, l), 0))

    def send(s, i, l, eps, peer=None):
        if (i, l) not in s.m:                     # rule 1; on input 1 the sum at the closing is hidden by mw_0
            s.first[i, l] = eps
            rest = [v for k, v in s.m.items() if k[1] == l]
            s.m[i, l] = (s.total(2) - sum(rest)) % G if l == 2 and len(rest) == 2 and s.mode != "free" else s.r.pop()
        m = s.m[i, l]
        if eps != s.first[i, l]:                  # rule 2
            m += s.f(l, s.el[i], eps) - s.f(l, s.el[i], s.first[i, l])
        if peer is not None and s.mode != "no term":                    # rule 3
            if (i, peer, l) not in s.D:
                s.D[i, peer, l] = s.r.pop()
            m += s.D[i, peer, l]
        if s.mode == "inside":                    # the term moves from processes with the false origin to those with the true one
            m -= sum(d for k, d in s.D.items() if k[::2] == (i, l))
        return m % G

    def opened(s): return s.total(1) % G


code = lambda x, v: sum(np.int64(a) << 2 * k for k, a in enumerate([x, *v]))
coins = lambda n: [([z for z, _ in zs], int(np.prod([w for _, w in zs]))) for zs in itertools.product(ZETA, repeat=n)]


def real(play, hits, nonce_pad=True):
    c = Counter()
    for x, e0, (z, w) in itertools.product(range(Q), itertools.product(range(Q), repeat=3) if nonce_pad else [(0, 0, 0)], coins(3)):
        keys, counts = np.unique(code(x, play(Real(x, e0, z, 3 if play is side else 2, play is origin), hits)), return_counts=True)
        c.update(dict(zip(keys.tolist(), (w * counts).tolist())))
    return c


def sim(play, hits, mode):
    c = Counter()
    spares = range(Q) if mode == "named" or hits == 3 else [0]
    for x, us, u, (z, w) in itertools.product(range(Q), itertools.product(range(Q), repeat=2), spares, coins(4)):
        if len(spares) > 1 or z[3] == 0:
            for r in itertools.product(range(G), repeat=6 if play is origin or mode == "free" else 5):
                c[int(code(x, play(Sim(x, list(zip(us, z)), z[2], (u, z[3]), r, mode), hits)))] += w
    return c


def dist(a, b):
    ta, tb = sum(a.values()), sum(b.values())
    return sum(abs(Fr(a[k], ta) - Fr(b[k], tb)) for k in set(a) | set(b)) / 2


def guess(law):
    """The best chance to name x from the rest of a key."""
    best = Counter()
    for k, w in law.items():
        best[k >> 2] = max(best[k >> 2], w)
    return Fr(sum(best.values()), sum(law.values()))


def job(t): return t[0](*t[1:])


if __name__ == "__main__":
    rows = [("one hit, pool", (real, chain, 1), (sim, chain, 1, "pool"), True),
            ("two hits, pool", (real, chain, 2), (sim, chain, 2, "pool"), True),
            ("two hits and a side branch, pool", (real, side, 2), (sim, side, 2, "pool"), True),
            ("two hits and a false origin, pool", (real, origin, 2), (sim, origin, 2, "pool"), True),
            ("control: no condition at a closing", (real, chain, 2), (sim, chain, 2, "free"), False),
            ("control: sums without the versions of first senders", (real, chain, 2), (sim, chain, 2, "no shift"), False),
            ("control: no term for the false origin", (real, origin, 2), (sim, origin, 2, "no term"), False),
            ("control: the term of the false origin inside the sum at the closing", (real, origin, 2), (sim, origin, 2, "inside"), False),
            ("control: secret kept at party 0", (real, chain, 2), (sim, chain, 2, "named"), False),
            ("control: no pad on u", (real, chain, 2, False), (sim, chain, 2, "pool"), False),
            ("control: all three hit", (real, chain, 3), (sim, chain, 3, "pool"), False),
            ("all three hit, and the last hit shows the virtual element", (real, chain, 3), (sim, chain, 3, "shown"), True)]
    jobs = list(dict.fromkeys(j for _, a, b, _ in rows for j in (a, b)))
    with Pool(4) as p:
        law = dict(zip(jobs, p.map(job, jobs, 1)))
    ok = True
    for name, a, b, want in rows:
        d = dist(law[a], law[b])
        ok &= (d == 0) == want
        print(name + ": statistical distance", d, "=", round(float(d), 4))
    reads = Counter()                             # x beside f1 and f2 of the virtual element, with the list known
    for u, (z, w) in itertools.product(range(Q), ZETA):
        reads[code(u, [F[1](u, z), F[2](u, z)])] += w
    cap = guess(reads)
    got = [guess(law[j]) for j in ((real, chain, 1), (real, chain, 2), (real, side, 2), (real, origin, 2), (real, chain, 2, False), (real, chain, 3))]
    ok &= max(got[:4]) <= cap < min(got[4:])
    print("best guess of x: %s from what the simulator reads; from the view %s, %s, %s and %s in the first four rows" % (cap, *got[:4]))
    print("control: best guess of x with no pad on u %s and with all three hit %s, so each such simulator is off by %s and %s or more" % (*got[4:], got[4] - cap, got[5] - cap))
    print("PASS" if ok else "FAIL")
