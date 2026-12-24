"""Plays for graupel_variants_toy.py. Each is a move of the coordinator with the corrupt parties, and gives True if the view shows the named harm."""
from _graupel_variants_lead import *

ALL, ONE, TWO, NONE = list(range(8)), dict(N=3, T=3, C=(2, 3)), dict(N=4, T=3, C=(1, 4)), dict(N=3, T=3, C=())
def moved(vs): return {j: (v + PRIME // 2) % PRIME for j, v in vs.items()}
def on(play, *a, shapes=(ONE, TWO)): return [functools.partial(play, shape, *a) for shape in shapes]


def begun(w, form, shape, J=ALL, **kw):
    r = Run(Key(w, form, **shape, **kw))
    return r if r.batch() and r.open(J, b"m") and r.value() else None


def plain_run(shape, form, fault, harm, w):
    """The coordinator follows the rules."""
    r = Run(Key(w, form, **shape, fault=fault))
    r.batch() and r.sign(ALL, b"m")
    return harm in w.harm()


# Table A
def tried(shape, how, w):
    k = Key(w, "trial", **shape, fault=None if how in ("unit", "twice", "beside") else "no secret")
    add = lambda true, at: [[a + (n == at) for a in e] for n, e in enumerate(true)]
    lists = {"entry": lambda i, true: add(true, 0), "views": lambda i, true: add(true, i % 3), "left out": lambda i, true: add(true, 3)}.get(how)
    if how == "coin":
        r = Run(k)
        r.coin("t1") and r.bodies(r.ask("p3", ops=r.ops)) and r.sign(ALL, b"m")
        return "rejected" in w.harm()
    if how == "beside":      # two trials start before either sends. A party of the toy holds one run, so the first is put back for its next step
        A, B = Run(k), Run(k)
        A.coin("t1")
        first = {i: p.b for i, p in k.p.items()}
        sent = B.coin("t1") and B.ask("t3", ops=B.ops)
        [setattr(p, "b", first[i]) for i, p in k.p.items()]
        return bool(sent and A.ask("t3", ops=A.ops))
    how == "none" or Run(k).trial(lists, **(dict(B=b"unit") if how == "unit" else {}))
    if how == "twice":      # products are ideal here, so the play shows only that more values leave
        r = Run(k)
        [p.restart() for p in k.p.values()], r.trial()
        return bool(r.shares)
    r = Run(k, [1, 2, 3])
    r.batch() and r.sign(ALL, b"m")
    return "rejected" in w.harm()


# Tables B and C
def reported(shape, form, fault, how, harm, w):
    """A false report of v with true lists and sums."""
    r = begun(w, form, shape, fault=fault)
    vs = moved(r.v) if how == "moved" else dict.fromkeys(ALL, how)
    r.checks(vs) if form == "checked" else r.last(vs)
    return harm <= w.harm()


def fitted(r, vs, alpha):
    """The sums of round 2 with the term that a known key asks for."""
    return {j: [t[0], t[1], (t[2] + alpha[j] * (vs[j] - r.v[j])) % PRIME, t[3]] for j, t in r.sums(r.two).items()}


def foreign(shape, w):
    """All entries of round 2 are the coordinator's own."""
    r = begun(w, "checked", shape)
    vs, ops = moved(r.v), {j: [H("mine", j, i) for i in r.S] for j in ALL}
    cms = {j: [H("commit", r.bid, i, o, ("round", 2, j)) for i, o in zip(r.S, ops[j])] for j in ALL}
    sums = {j: [(a - b) % PRIME for a, b in zip((1, 0, vs[j], 0), r.bare([0] * 4, ops[j], "round", 2, j))] for j in ALL}
    r.checks(vs, dict(cms=cms, sums=sums), dict(ops=ops))
    return "rejected" in w.harm()


def late(shape, w):
    """A cheater searches its opener after the honest ones have opened."""
    k = Key(w, "checked", **shape)

    def search(r):
        ops, sums, at = r.parts(r.three, 0), r.sums(r.two)[0], r.S.index(max(w.C))
        a, _, b, _ = r.bare(sums, ops[0], "round", 2, 0)
        x, _, y, _ = nums(ops[0][at], 4, r.bid, r.S[at], ("round", 2, 0))
        label, v = repr(plain((r.bid, r.S[at], ("round", 2, 0)))), moved(r.v)[0]
        ops[0][at] = next(o for n in range(10 ** 6) for o in [n.to_bytes(32, "little")] if ((a + x - number(o, label, 0)) * v - (b + y - number(o, label, 2))) % PRIME == 0)
        return ops
    for n in range(4):
        r = Run(k, blocks=1)
        r.batch() and r.open([0], b"m") and r.value() and r.checks(moved(r.v), four=dict(ops=search))
    return "rejected" in w.harm()


def early(shape, how, w):
    """The key of the check is known before the report: from a first round 3, from the opener of w, or from another attempt. True if all signers answer round 4 on a false report."""
    r = begun(w, "checked", shape, ALL[::2] if how == "keys" else ALL)
    read = lambda ops: {j: r.bare(r.sums(r.two)[j], ops[j], "round", 2, j)[0] for j in r.J}
    if how == "opener":
        alpha = read(r.wop)
    else:
        r.checks() if how == "keys" else setattr(r, "three", r.ask("r3", vs=r.v, cms=r.parts(r.two, 1), sums=r.sums(r.two)))
        alpha = read(r.parts(r.three, 0))
    if how == "keys":
        alpha = {j + 1: a for j, a in alpha.items()}
        r.open(ALL[1::2], b"n") and r.value()
    r.checks(moved(r.v), dict(sums=fitted(r, moved(r.v), alpha)))
    return bool(r.four)


def further(shape, w):
    """Right after round 5, while an attempt that passed waits, the further request names attempts that failed. The opened sums show which."""
    r = begun(w, "checked", shape)
    r.checks(more=False)
    got = {j: r.bare(t, r.four[j], "round", 3, j)[::2] for j, t in r.sums(r.three).items()}
    [r.ask("more", word="next", j=j) for j, (x, y, _) in got.items() if 2 * x % PRIME != y]
    return "rejected" in w.harm()


def split(shape, w):
    """Two honest signers get two reports."""
    r = begun(w, "checked", shape)
    r.checks(three=dict(vs=lambda r: lambda i: moved(r.v) if i == 2 else r.v))
    return bool(w.harm())


def emptied(shape, w):
    """Keys that the evaluation left empty: each check then compares 0 with 0, so a false report passes on the true sums."""
    r = begun(w, "checked", shape, fault="empty")
    r.checks(moved(r.v))
    return "rejected" in w.harm()


# Sets, names and sessions
def spare(w, N, C, M=None):
    r = Run(Key(w, "spare", N=N, T=3, C=C), M)
    r.coin() and r.ask("p3", ops=r.ops)
    return r


def sets(how, w):
    """Two sets that share no honest party open the same attempts."""
    r = spare(w, 4, (3, 4), [1, 2, 3] if how == "outside" else None)
    if how == "outside":
        r.k.p[4].b = dict(r.k.p[3].b, fresh=b"four")
    for h in (1, 2):
        r.name([h, 3, 4] + [4] * (how == "repeat"), h, ALL) and r.sign(ALL, b"%d" % h)
    return "key" in w.harm()


def again(shape, how, w):
    """One set opens an attempt under a second name, under the same name, or after a restart."""
    r = spare(w, shape["N"], shape["C"])
    S = r.S
    r.name(S, 1, ALL) and r.sign(ALL[:7], b"a")
    if how == "restart":
        [p.restart() for p in r.k.p.values()]
        r.ask("end", cms=r.wcm, sums=r.wsum) and r.sign(ALL[:7], b"b")
    elif how == "number":
        r.name(S, 1, ALL[7:]) and r.sign(ALL[7:], b"b")
    elif how == "batch":
        r = Run(r.k)
        r.coin() and r.ask("p3", ops=r.ops) and r.name(S, 1, ALL) and r.sign(ALL, b"b")
    else:
        (how == "listed" or r.name(S, 2, ALL[7:])) and r.name(S, 3, ALL[:7]) and r.sign(ALL[:7], b"b")
    return bool(w.harm())


def after(shape, w):
    """End follows the opening, and the sums give a challenge from a set of density 1/1032."""
    r = spare(w, shape["N"], shape["C"])
    w.chosen = True
    r.name(r.S, 1, ALL, end=False)
    if r.open(ALL, b"m"):
        aim = next(x for x in range(PRIME) if challenge(r.mu, x) % 1024 == 0)
        r.wsum = {j: (t + aim - r.wt[j]) % PRIME for j, t in r.wsum.items()}
        r.ask("end", cms=r.wcm, sums=r.wsum) and (r.picks(), r.value() and r.last())
    return "chosen" in w.harm()


def astray(how, w):
    """A new name inside an open session, a set without the party, or two sets under one number. "one set" is the control for the judge of the last."""
    r, A = spare(w, 5, (4, 5)), [1, 2, 3, 4]
    B = A if how == "one set" else [1, 2, 3, 5]
    if how == "session":
        r.name(r.S, 1, ALL) and r.open(ALL[:7], b"a") and r.value()
        r.name([1, 2, 4, 5], 2, ALL[7:], end=False) and r.last()
        return "key" in w.harm()
    if how == "without":
        took, named = r.ask("rename", only=[1], S=[2, 3, 4, 5], n=1, J=ALL), r.name([2, 3, 4, 5], 1, ALL)
        r.k.p[1].approved.add(b"a")
        if took and named:      # party 1 is carried on under the name
            r.ask("end", only=[1], cms=r.wcm, sums=r.wsum), r.ask("r1", only=[1], bid=r.bid, J=ALL, msg=b"a")
        named and r.sign(ALL, b"a")
    else:      # all get one list of commitments, and the move works if R1 shows the opener of an honest party
        r.S = sorted({*A, *B})
        out = r.ask("rename", S=lambda i: A if i in (1, 4) else B, n=1, J=ALL)
        [p.approved.add(b"m") for p in r.k.p.values()]
        r.ask("end", cms={j: [out[l]["parts"][j][0] for l in A] for j in ALL}, sums=dict.fromkeys(ALL, 0)), r.ask("r1", bid=lambda i: out[i]["bid"], J=ALL, msg=b"m")
        return any(a["op"] in w.close() for i in (1, 2, 3) for a in r.k.p[i].b["held"].values())
    return bool(w.harm())
