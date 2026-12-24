"""Rules 1, 2 and 6 of a stateless MPC, and the ends in a tag, on the Gyre circuit at full size (security/randomness-stateless.md; ideas/test-opened/stateless.md).

Run:  python3 randomness-stateless-replies.py   (about six minutes on four cores)

Four parties sign at ML-DSA-65's sizes, and one of them is corrupt and coordinates. Each event drops one rule. A control is the move under all rules, or with the change that its line names.
The plays on the short mask take the view of security/randomness-stateless.md, which holds the signer set, so that an attempt has several true views. The view of proofs/stateless.md gives it one.
Checks run in a field of degree 16, and of degree 2 in the plays on the short mask, where all replies are true.
"The key" means that the s1 of the play equals the true one and signs a message that nobody approved for a stock verifier. The play on tags is that of variants/stateless_gyre_inputs.py,
whose judge tests equality alone. _stateless_full.py says what is ideal.
"""
from itertools import product
from multiprocessing import Pool

from _stateless_full import *

LOW, HIGH = np.arange(13), np.arange(13, 23)


def scaled(r, weights, upto):
    """A run on false squares. The root for bit i of each slot of the first pool is divided by weights[i], so a bit (1 + e)/2 with sign e becomes (1 + u e)/2 for a public u."""
    n, g = r.n, r.o(1).copy()
    keep = np.flatnonzero(g)[:23 * n.p.sy].reshape(-1, 23)
    for i, w in weights.items():
        g[keep[:, i]] = g[keep[:, i]] * pow(int(w), -2, Q) % Q
    s = r.fork(0)
    root = lambda v: roots()[v[keep]].astype(np.int64)
    return s if s.to(upto, {1: dict(values=lambda o: g)}) else None, root(r.o(1)) * inv(root(g)) % Q


def signs_in(v, u):
    """The signs e with v = sum of (u_i - 1) e_i, for u_i = 32 * 2^i up to a known sign, and where they fit."""
    k = u.shape[1]
    e = (2 * (((centre(v) + 16) // 32 + 2 ** k - 1)[:, None] // 2 >> np.arange(k) & 1) - 1) * np.sign(centre(u))
    return e, ((u - 1) * e).sum(1) % Q == v % Q


def two_replies(n):
    """Rule 1. The products of a slot's scale come again on false squares, and two differences give all signs of the slot up to one common sign, which the true test fixes."""
    r, p = run(n), n.p
    (s, u), (t, w) = scaled(r, {13: 3} | {i: 32 << i for i in LOW}, 2), scaled(r, {i: 32 << (i - 13) for i in HIGH}, 2)
    gap = lambda x, k: (x.o(2) - r.o(2))[k * p.ns:][:p.sy] % Q
    scale = 2 * gap(s, 0) * inv(u[:, 13] - 1) % Q      # the scale times the sign of bit 13
    (low, fit), (high, fit2) = signs_in(2 * (gap(s, 0) - gap(s, 1)) * inv(scale) % Q, u[:, LOW]), signs_in(2 * gap(t, 0) * inv(scale) % Q, w[:, HIGH])
    bits = (1 + np.concatenate([low, high], 1)) // 2
    test = lambda b: scale ** 2 % Q * (296 + b[:, HIGH].sum(1)) % Q * (941794 + b[:, HIGH].sum(1) - b[:, LOW].sum(1)) % Q == r.o(4)[p.sw:][:p.sy]
    found = fit & fit2 & (test(bits) ^ test(1 - bits))
    print("        | slots whose 23 bits fit: %d of %d" % (found.sum(), p.sy))
    return key_by_nonce(r, np.where(test(bits)[:, None], bits, 1 - bits))


def unchecked(n):
    """Rule 2. The tests of the slots open on false squares. Their ratios to the true tests give the low bits and then the high bits."""
    r, p = run(n), n.p
    (s, u), (t, w) = scaled(r, {i: 32 << i for i in LOW}, 4), scaled(r, {i: 32 << (i - 13) for i in HIGH}, 4)
    if not (s and t):
        return None
    ratio = lambda x: (x.o(4) * inv(r.o(4)))[p.sw:][:p.sy] % Q
    every = np.arange(1024)[:, None] >> np.arange(10) & 1
    moved, bits, count = ((w[:, HIGH] - 1) @ (2 * every - 1).T) % Q * HALF % Q, zeros(p.sy, 23), zeros(p.sy)
    for Y in range(941781, 941805):
        low, fit = signs_in(2 * Y * (1 - ratio(s)) % Q, u[:, LOW])
        for k in np.flatnonzero(fit):
            X = 296 + every.sum(1)
            hit = np.flatnonzero((X - 296 == Y - 941794 + (1 + low[k]).sum() // 2) & ((X + moved[k]) * (Y + moved[k]) % Q == ratio(t)[k] * X % Q * Y % Q))
            if len(hit):
                bits[k], count[k] = np.append((1 + low[k]) // 2, every[hit[0]]), count[k] + len(hit)
    print("        | slots whose 23 bits fit: %d of %d" % ((count == 1).sum(), p.sy))
    return key_by_nonce(r, bits)


def blamed(n, order):
    """Rule 6. A false reply makes check A fail, parties vote, and party 1 shows what its seeds give. The true run goes first on the parties 2 to 4, or last on all, and order says whether memories are lost between."""
    r = run(n, 12)
    s, names, C = r.fork(1), dict(kd=n.key["kd"], ctx=b"", msg=M, a=r.a), r.ctx_()
    s.to(3, {2: dict(values=first)})
    if order != "votes first":
        r = Path_(n, r.a, S=(2, 3, 4))
        r.to(14)
    if order == "rewind":
        n.P[2].restart()
    votes = {j: n.P[j].vote(**names, rounds=s.back[j]) for j in (1, 2)} | {r.c: n.P[r.c].tags(C, "failed", None, C["mu"], r.a)}
    shown = n.P[1].disclose(**names, votes={j: x[1] for j, x in votes.items() if x and j != 1})
    print("        | the disclosure %s, and psi %s" % ("came" if shown else "did not come", "opened" if r.to(14) else "did not open"))
    if not shown or r.at < 14:
        return None
    mine = {B: vals(k, n.p.inputs, ("input", n.P[r.c].names(C, "label", r.a))) for B, k in C["seeds"].items()}
    return key_by_nonce(r, slot_bits(r, sum((mine | shown).values()) % Q))


SETS = ((1, 2, 4), (1, 3, 4), (2, 3, 4), (1, 2, 3, 4))


def many_views(seed):
    """Rule 1. Attempts run on true values. If the opened psi' lies near the edge of a cell, the attempt runs again under three other signer sets.
    Gives the attempts and the runs up to two challenges on one nonce, and the verdict of the judge."""
    n, runs = Full(seed, ["short mask label"], degree=2, sets=True).born(), 0
    for a in range(400):
        [x.restart() for x in n.P.values()]
        r, runs = Path_(n, a, S=SETS[0]), runs + 1
        if r.to(14) and np.abs(((st := r.state())["psi2"] + st["w1"]) // 16 - V0).max() > G2 - 70:
            for S in SETS[1:]:
                x, runs = Path_(n, a, S=S), runs + 1
                if x.to(13) and (x.state()["c"] != st["c"]).any() and x.to(14):
                    return a + 1, runs, n.wins(eighth(n, st["c"] - x.state()["c"], st["psi"] - x.state()["psi"]))


def moved(job):
    """The number of opened values of w1, psi and psi' that differ between the four signer sets, on three attempts."""
    n, count = Full(15, job[0], degree=2, sets=job[1]).born(), zeros(3)
    for a in range(3):
        seen = [x.state() for S in SETS for x in [Path_(n, a, S=S)] if x.to(14)]
        count += [sum((x[k] != seen[0][k]).sum() for x in seen[1:]) for k in ("w1", "psi", "psi2")]
    return count, len(seen)


def spread(k):
    """The mean of the largest less the smallest of k draws of a coefficient of m', a sum of four parts on [-4, 4]."""
    below = np.cumsum(np.convolve(np.convolve(np.ones(9), np.ones(9)), np.convolve(np.ones(9), np.ones(9)))) / 9 ** 4
    return float((1 - below ** k - (1 - below) ** k).sum())


if __name__ == "__main__":
    with Pool(4) as pool:
        long_, same = pool.map_async(many_views, range(6), 1), pool.map_async(moved, [(["short mask label"], True), ([], True), (["short mask label"], False)], 1)
        for kind, drop in (("event", ["product mask view"]), ("control", [])):
            n = Full(11, drop).born()
            report(kind, "rule 1, masks of products %s the view, two false replies" % ("omit" if drop else "read"), n, n.wins(two_replies(n)))
        for kind, drop in (("event", ["check A"]), ("control", [])):
            n = Full(12, drop).born()
            report(kind, "rule 2, the tests of the slots open %s check A, two false replies" % ("without" if drop else "after"), n, n.wins(unchecked(n)))
        for kind, drop, order, text in (("event", 1, "rewind", "the true run, a rewind of one party, votes and a disclosure"), ("control", 1, "none", "the same with no rewind"),
                                        ("control", 1, "votes first", "votes and disclosure first, then the true run, with no rewind"), ("control", 0, "rewind", "no step that discloses")):
            n = Full(13, ["no disclosure"] * drop).born()
            report(kind, "rule 6, " + text, n, n.wins(blamed(n, order)))
        for kind, drop in (("event", ["tag ends"]), ("control", [])):
            n = Full(14, drop)
            report(kind, "tags %s sender and receiver, a party gets its own points and tag back at the opening of w1" % ("omit" if drop else "name"), n, falsely(n, "ends"))
        out, (on_view, on_label, one_view) = long_.get(), same.get()
    chance = lambda k: 1 - (1 - 16 * spread(k) / Q) ** 1536
    print("        | by formula an attempt meets two challenges with chance %.4f under two true views and %.4f under four" % (chance(2), chance(4)))
    ml.report("event", "rule 1, the short mask m' reads the view, six keys, after %s attempts (%s runs)" % tuple(", ".join(str(x[k]) for x in out) for k in (0, 1)), all(x[2] for x in out), ("the key each time", "no key"))
    ml.report("event", "the same rule dropped, three attempts under four views", on_view[0][2] > 0 and on_view[1] == 4, ("%d values of w1, %d of psi and %d of psi' differ" % tuple(on_view[0]), "none differs"))
    ml.report("control", "m' reads message and attempt, three attempts under four views", on_label[0].any() or on_label[1] != 4, ("values differ", "no opened value differs"))
    ml.report("control", "m' reads a view that does not hold the signer set", one_view[0].any() or one_view[1] != 4, ("values differ", "no opened value differs"))
