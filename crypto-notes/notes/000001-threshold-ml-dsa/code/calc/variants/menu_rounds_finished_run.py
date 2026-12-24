#!/usr/bin/env python3
"""The parties of _menu_rounds_finished_parties.py at full size: points, counters, claims and proofs on real samples with 20 columns, real nonces and scores, and signatures for a stock verifier.
Run: python3 menu_rounds_finished_run.py   (from code/calc/variants; needs numpy, scipy, mpmath, numba and cryptography; about six minutes on two cores)

Store and key are dealt, rests are drawn at the variance of the row, the engine is ideal with an exact exponential, draws are in floating point, the steering is that of the joined form, and masks of proofs lie at chosen places.
The first coin of each of the three lists on a pool is set inside the window, and only these coins are called.
"""
import sys
from multiprocessing import Pool as Workers

import corner_eager_proofs_run as base
from _menu_rounds_finished import ROWS
from _menu_rounds_finished_parties import *

rel, big = base.rel, base.big


class Whole(base.Full):
    deg, cell, cut, kmul = 5, big.Q2 // rel.P, big.CUT[rel.P], staticmethod(rel.kmul)

    def __init__(f, net, r, sets):
        class Drawn(base.Real):
            def deal(a, rng):
                a.omega, key, out = float(r.omega2), a.draw(rng, 1, 100)[0], {}
                for S in a.sets:
                    x, known = (np.rint(2520 * v * a.rho * rng.standard_normal((len(S), len(a.rho)))).astype(np.int64) for v in (r.rest ** .5, 3))
                    known[0] += 2520 * key - (x + known).sum(0)
                    out.update({(i, S): (u + k, u / 2520) for i, u, k in zip(S, x, known)})
                return key, 2520, out
        base.Real, old = Drawn, base.Real
        super().__init__(net, r, sets)
        base.Real = old

    def join(f, t): return big.joined(t)
    def lift(f, parts): return sum(rel.kmul(x, e) for x, e in zip(parts, np.eye(5, dtype=int).astype(object))) % f.P
    def stack(f, xs): return np.array(list(xs), object)
    def serves(f, coin, row): return True


def signs(job):
    no, makers, form, eager, seed = job
    r, rng = ROWS[no], np.random.default_rng(seed)
    L = sorted(int(x) for x in rng.permutation(25)[:makers])
    sets = [tuple(sorted(int(x) for x in rng.permutation(L)[:r.signers])) for _ in range(3)]
    net = Earth(seed, (), lambda net: Whole(net, r, sets))
    f, count = net.form, 3 * r.k
    coins = [f.coin(rng) if k % r.k else round((r.level / 1000 + 1.7) / rel.UNIT) for k in range(count)]
    m, tried, rounds = Make(net, L, form, count, coins), 0, []
    handed = sum(p.sent.get("points, handed", 0) for p in net.ps) / makers / (makers - 1)
    for i, S in enumerate(sets):
        s = Sign(m, S, [range(i * r.k, i * r.k + r.k)], sigma=i)
        if form == "voted":
            s.poll([j for j in L if j not in S] + list(S[:(makers + 18) // 2 - makers + len(S)]), [0])
        msg = net.rng.bytes(16)
        s.bind(0, msg, [0] * eager, [0] * eager)
        if 0 in s.passing(0):
            z, tried = s.call(0, 0), tried + 1
            rounds.append("on an eager attempt" if eager else "after Prove")
            if z and f.real.combine(f.pub, None, f.picks[s.y[0]["pick"][0]], list(z.values()), msg):
                break
    good = m.ok and f.real.taken == [True] and not net.refused and not net.seen.false and not any(p.marks for p in net.ps)
    return good, "row %d, %d makers, %s form, %d signers: %d signature that the stock verifier takes, after %d calls, %s; %.0f bytes handed to a maker on %d points" % (
        no, makers, form, r.signers, len(f.real.taken), tried, rounds[-1] if rounds else "none", handed, count + 5)


def lies(seed):
    """Eighteen makers, one of them a cheater. Each lie must end at the named test."""
    r, out = ROWS[481], []
    net = Earth(seed, (), lambda net: Whole(net, r, [tuple(range(17))]))
    move = lambda at: {"to " + at: lambda m, i, q: dict(q, sums=(q["sums"] + (np.arange(len(q["sums"])) == 0)) % rel.P)}

    def claim(m, i, q):
        m.p[17].bend = O([1, 0, 0, 0, 0])
        return q
    for text, hook, rule, marks in (("a moved difference", move("lasts"), "K10", set()), ("a moved last opening", move("weigh"), "the check", set()), ("a moved claim under a valid tag", {"to weigh": claim}, "digit test", {17})):
        net.ps, net.refused = None, []
        m = Make(net, range(18), "plain", 3, bad=(17,), **hook)
        out.append((not m.ok and {x[2] for x in net.refused} == {rule} and all(p.marks == marks for p in net.ps[:17]), "control, %s: refused at %s" % (text, rule)))
    return out


if __name__ == "__main__":
    with Workers(2) as workers:
        a, b = workers.map_async(signs, [(485, 25, "plain", 1, 5), (481, 21, "voted", 0, 6)], 1), workers.apply_async(lies, (3,))
        lines = a.get() + b.get()
    for ok, text in lines:
        print("ok  " if ok else "FAIL", text)
    print("all checks and controls hold" if all(x[0] for x in lines) else "FAILED")
    sys.exit(0 if all(x[0] for x in lines) else 1)
