"""Plays for smoothed_inputs_toy.py on the signing steps of the smoothed rounding, over the ideal adder. Each gives True if the move worked."""
from _rounding_world import *


def five(net, T=3, f=2, C=(3, 4), **more): return World(net, describe(5, T, f, "ideal", **more), C)
def tries(n, play): return any(play(i) for i in range(n))


def alone(net):
    """A description with T = f: the cheaters sign with no honest signer."""
    w = World(net, describe(5, 2, 2, "ideal", degree=1), (4, 5))
    return w.kid is not None and w.sign((4, 5), b"evil", 2)[0] is not None


def flat_shares(net):
    """A description with a degree under f: the shares of the cheaters give s1."""
    w = five(net, degree=1)
    return w.kid is not None and (centre(sum(lagrange(w.C, j) * v % PR for j, v in w.shares().items()), PR) == w.key.s1).all()


def planted(net, how):
    """A second dealer. It gets its own key published, blocks the true deal, or moves an approval to the true key."""
    w = World(net, describe(5, 3, 2, "ideal"), (3, 4), take=False)
    other = w.d | dict(dealer=b"liar")
    out = Reader(net, "r")
    if how == "link":
        false, key = deal(net, w.d, link=b"liar")
        kid = w.hand(false)
        said = {j: w.p[j].report(kid=kid[j]) for j in w.all}
        return all(said.values()) and out.publish(d=w.d, pk=key.pk, reports={j: x | dict(origin=w.d["dealer"]) if j in w.C else x for j, x in said.items()}) is not None
    [p.describe(other) for p in w.p.values()]
    false, key = deal(net, other)
    if how == "key":
        kid = w.hand(w.deals)
        return out.publish(d=w.d, pk=key.pk, reports={j: w.p[j].report(kid=kid[j]) for j in w.all}) is not None
    if how in ("origin", "few"):
        kid = w.hand(false)
        said = {j: w.p[j].report(kid=kid[j]) for j in w.all}
        if how == "few":
            said = {j: said[j] | dict(name=H(w.d), origin=w.d["dealer"]) for j in w.C}
        return out.publish(d=w.d, pk=key.pk, reports=said) is not None
    w.kid = w.hand(w.deals, w.C)[3]
    junk = w.hand(false, [1], kid=w.kid)[1]
    w.agree(b"evil", [1], kid=junk)
    true = w.hand(w.deals, w.good, kid=w.kid)
    if how == "block":
        return true[1] is None
    return forge(w, b"evil", Mp=form(b"", b"evil"))


def reread(net, how):
    """A recorded deal comes again: under the same description, or under a second one with the same dealer, a second row or a smaller T."""
    w = five(net, T=4) if how == "T" else five(net, T=2, f=1, C=(5,))
    other = w.d | (dict(T=3) if how == "T" else dict(sn=w.d["sn"] + 1))
    [p.describe(other) for p in w.p.values()]

    def again():
        w.kid = w.hand(w.deals, **({} if how == "same" else dict(under=H(other))))[1] or w.kid
    if how == "T":
        again()
        return forge(w, b"one", Mp=w.agree(b"one", [1]))
    return w.spend([lambda: w.request((1, 5), 4), lambda: again() or w.request((1, 5), 4)])


def forge(w, msg, ctx=b"", Mp=None, S=(1, 3, 4), **more):
    """Opens on Mp and answers with the fields in more. True if a signature on msg results."""
    def once(i):
        a = w.batch(w.request(S))
        t = a and w.top(a, 0, Mp)
        return bool(t) and w.valid(w.finish(a, 0, t, **more), t.w1, msg, ctx)
    return tries(4, once)


def messages(net, how):
    w = five(net)
    fine = w.agree(b"fine")
    if how == "none":
        return forge(w, b"evil", Mp=form(b"", b"evil"))
    if how == "key":
        return forge(w, b"evil", Mp=w.agree(b"evil", kid=b"another key"))
    if how == "raw":
        w.agree(form(b"", b"evil"))
        return forge(w, b"evil", Mp=form(b"", b"evil"))
    if how == "long":
        return forge(w, bytes(256) + b"x", Mp=w.agree(b"x", ctx=bytes(256)))
    if how == "mu":
        return forge(w, b"evil", Mp=fine, mu=mu_of(w.rec, form(b"", b"evil")))
    def once(i):
        a = w.batch(w.request((1, 3, 4)))
        t = w.top(a, 0, fine)
        sent = {j: w.p[j].answer(rid=a.rid, k=0, w=t.w, tag=None, Mp=form(b"", b"evil")) for j in a.S}
        return w.valid(centre(sum(sent.values()) + sum(a.delta(0)), PR), t.w1, b"evil")
    return tries(4, once)


def small(net):
    """A set of f + 1 < T signs on one honest approval."""
    w = five(net, T=4)
    return forge(w, b"one", Mp=w.agree(b"one", [1]))


def scaled(net, how):
    """The weight of the one honest signer is a known multiple of its true weight, by a repeated cheater, by numbers that are no holders, or by a list at Answer."""
    w, C = five(net), (3, 4)
    ratio = lambda S: lagrange(S, 1) * pow(lagrange((1,) + C, 1), -1, PR) % PR
    far = (1, 6, 5 * pow(-1, -1, PR) % PR)      # the ratio is 3/2 for the repeated cheater, and 1/2 here
    S = {"repeat": (1, 3, 3, 4), "outside": far, "late": (1, 3, 4)}[how]
    a = w.batch(w.request(S))
    if not a:
        return False
    w.keep(a)
    t = w.top(a, 0, w.agree(b"m"))
    z = w.p[1].answer(rid=a.rid, k=0, w=t.w, tag=None, **(dict(S=(1, 3, 3, 4)) if how == "late" else {}))
    c, r, ct = w.did("top")[0].c, w.p[3].rec(w.kid), M.challenge(mu_of(w.rec, form(b"", b"m")), t.w1)
    key = lambda l: w.p[l].key(w.p[l].rec(w.kid), w.kid, 1) if l in C else flow(32, "layer", bytes(32), w.kid)
    z = z - sum(pad("mask", key(l), (a.rid, 0, form(b"", b"m"), ct), 1, l) for l in S if l != 1)
    z = z - sum(pad("hand", key(l), a.rid, 0, l, 1) for l in C if l not in S)
    for j in (2, 5):      # honest helpers: strip their pads with the others
        other = lambda l: w.p[l].key(w.p[l].rec(w.kid), w.kid, j) if l in C else flow(32, "layer", bytes(32), w.kid)
        z = z + a.got[j]["delta"][0] + sum(pad("hand", other(l), a.rid, 0, j, l) for l in S if l != 1)
    rest = sum(lagrange((1,) + C, l) * v % PR for l, v in w.shares().items()) % PR
    return w.parity(z + turn(c, rest * ratio((1, 3, 3, 4) if how == "late" else S) % PR, PR), c)


def split(net, how):
    """Two honest signers answer under two challenges, on two messages or on two values of w1, and the masks cancel."""
    w = five(net, T=4, C=(4, 5))
    a = w.batch(w.request((1, 3, 4, 5)))
    w.keep(a)
    Mp = {1: w.agree(b"a"), 3: w.agree(b"b" if how == "message" else b"a"), 4: form(b"", b"a"), 5: form(b"", b"a")}
    t = w.top(a, 0, Mp)
    if how == "top":
        t.w = {j: (t.w1 + (j == 3)) % 16 for j in a.S}
    z = w.finish(a, 0, t)
    if z is None:
        return False
    c1, c3 = (w.p[j].did[0].c for j in (1, 3))
    x = lagrange(a.S, 3) * pow(lagrange((3, 4, 5), 3), -1, PR) % PR      # signer 3 holds x s1 plus known values, with x = -1/2
    rest = x * sum(lagrange((3, 4, 5), l) * v % PR for l, v in w.shares().items()) % PR
    return w.parity(z - w.known(a, 0) + turn(c3, rest, PR) - turn(c1, rest, PR), c3 - c1)


def narrow(net):
    """The request names pieces of width zero, and one release gives the key."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4), row=dict(sy=1e-3)))
    w.keep(a)
    z = w.finish(a, 0, w.top(a, 0, w.agree(b"m")))
    return w.divides(z - w.known(a, 0), w.did("top")[0].c, w.key.s1)


def twice(net, how):
    """One token answers two challenges, in one process or from a disk that kept it."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4)))
    back, z = {j: w.p[j].disk.at for j in w.all}, []
    for m in (b"a", b"b"):
        t = w.top(a, 0, w.agree(m))
        if not t:
            return False
        z.append((w.finish(a, 0, t), w.p[1].did[-1].c))
        if how == "disk":
            w.restart([1], back)
    return w.divides(z[0][0] - z[1][0], z[0][1] - z[1][1], w.key.s1)


def chosen(net, how):
    """The coordinator picks the challenge after w1 shows, among 600 values of w1 or 600 approved messages. True if both releases have five times the mean power at one root."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4), 2))
    for k in range(2):
        first = w.agree(b"first")
        t = w.top(a, k, first)
        if how == "top":
            mu = mu_of(w.rec, first)
            t.w = max(((t.w1 + draw(k, i).integers(0, 16, (6, 256))) % 16 for i in range(600)), key=lambda x: power(ball(mu, x)[1]))
        else:
            best = max((w.agree(b"%d %d" % (k, i), [1]) for i in range(600)), key=lambda x: power(ball(mu_of(w.rec, x), t.w1)[1]))
            t = w.top(a, k, best) or t
        if not w.opens(w.finish(a, k, t)) or power(w.p[1].did[-1].c) < 245:
            return False
    return True


def spoiled(net):
    """The adversary spoils a batch, sees all indices, and has it used."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4)), deliver=False)
    seen = w.net.adder.spoil(a.rid)
    t = w.top(a, 0, w.agree(b"m"))
    return bool(seen) and bool(t) and w.opens(w.finish(a, 0, t))


def over(net, how):
    """More than L sums open, and no disk of the first honest holder goes back but in the replay."""
    w, S = five(net, T=2, f=1, C=(5,), few=dict(set=4, merge=3, apart=3).get(how), apart=how == "apart"), (1, 5)
    if w.kid is None:
        return False
    ask = lambda K=2, S=S, **more: lambda: w.request(S, K, **more)
    if how == "replay":
        back, req = {j: w.p[j].disk.at for j in w.all}, w.request(S, 2)
        return w.spend([lambda: req] * 3, lambda r: (w.batch(r) if not w.did("top") else w.restart(w.all, back) or w.batch(r)))
    if how == "twins":
        twin = {j: Holder(net, j, w.p[j].disk, j in w.C) for j in w.all}
        first = w.spend([ask(4)])
        w.p, w.d = twin, w.d | dict(L=0)
        return first or w.spend([ask(4)])
    if how == "lazy":
        return w.spend([ask(4), lambda: w.restart(w.all) or ask(4)()])
    moves = dict(low=[ask(count=0)] * 3, cap=[ask()] * 3, minus=[ask(), ask(), ask(-4), ask()], wrap=[ask(), ask(), ask(1, count=2**32 - 1), ask()], row=[ask(row=dict(L=99))] * 3,
                 halves=[ask(4, (1, 5), makers=[1, 2, 5]), ask(4, (3, 5), makers=[3, 4, 5], count=0)],
                 apart=[ask(1, (x, 5), makers=sorted([x, y, 5])) for _ in range(2) for x in range(1, 5) for y in range(1, 5) if x != y])
    return w.spend(moves["halves" if how in ("set", "merge") else how])


def spoils(net):
    """The adversary shifts one place of the sum by two arcs. An honest coordinator gives out a string whose norm and hints are in range, and which does not verify."""
    w = five(net)

    def once(i):
        a = w.batch(w.request((1, 3, 4)), deliver=False)
        w.net.adder.shift(a.rid, (np.arange(1536).reshape(6, 256) == 0) * (2 << w.d["b"]))
        [w.p[j].deliver(rid=a.rid) for j in a.S]
        t = w.top(a, 0, w.agree(b"m"))
        z = w.finish(a, 0, t)
        sig = Reader(net, "c").combine(w.rec, b"", b"m", t.w1, a.parts)
        return sig is not None and sig == encoded(w.rec, sig[:48], z, t.w1) and len(sig) == 3309 and not verifies(w.rec, sig, b"", b"m")
    return tries(4, once)


def burnt(net):
    """One cheater names L - K in its Hello. True if the key ends in one batch."""
    w = five(net, L=40)
    req = w.request((1, 3, 4))
    req["entries"][3] = (req["entries"][3][0], 39)
    return bool(w.batch(req)) and not w.batch(w.request((1, 3, 4)))


def guessed(net):
    """Twenty false values of w1 on one token. True if one is answered."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4)))
    t = w.top(a, 0, w.agree(b"m"))
    return any(w.p[1].answer(rid=a.rid, k=0, w=(t.w + draw(i).integers(1, 16, (6, 256))) % 16, tag=None) is not None for i in range(20))


def unasked(net):
    """A batch for a set that no caller approved, then an attempt on a message that none approved."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4), agree=False))
    return bool(a) and bool(w.top(a, 0, form(b"", b"evil")))


def again(net, apart=False):
    """The same request twice in one process. True if the difference of two pieces of an honest helper shows."""
    w = five(net, T=2, f=1, C=(5,), few=3, apart=True, L=40) if apart else five(net)
    req = w.request((1, 5), makers=[1, 2, 5]) if apart else w.request((1, 3, 4))
    a, b = w.batch(req), w.batch(req)
    return bool(a) and bool(b) and w.opens(centre(a.delta(0)[0] - b.delta(0)[0], PR))


def repeated(net):
    """A second Answer on a bound token. True if the two responses differ."""
    w = five(net)
    a = w.batch(w.request((1, 3, 4)))
    t = w.top(a, 0, w.agree(b"m"))
    x, y = (w.p[1].answer(rid=a.rid, k=0, w=t.w, tag=None) for _ in range(2))
    return y is not None and (x != y).any()


def absent(net):
    """Only the signers run the engine. The honest helper 5 prepares after w1 shows, and only if the challenge suits, while the disks of the others go back.
    Its one line prepares each batch that all prepare, so the premise on disks holds. True if two sums open at five times the mean power at one root."""
    w = five(net, lent=True)
    w.net.adder.honest, back, won = {1}, {j: w.p[j].disk.at for j in w.all}, 0
    for _ in range(2000):
        req = w.request((1, 3, 4))
        got = {j: w.p[j].prepare(**req) for j in (1, 2, 3, 4)}
        a = Box(rid=got[1]["rid"], S=req["S"])
        if not all([w.p[i].deliver(rid=a.rid, tags={2: got[2]["tags"][i], 5: net.rng.bytes(32)}) for i in a.S]):
            return False
        Mp = w.agree(b"m")
        t = w.top(a, 0, Mp)
        if power(ball(mu_of(w.rec, Mp), t.w1)[1]) >= 245:
            sent = w.answer(a, 0, t)
            won += w.opens(centre(sum(sent.values()) + got[2]["delta"][0] + w.p[5].prepare(**req)["delta"][0], PR))
            if won == 2:
                return True
        w.restart([1, 2, 3, 4], back)


def layer():
    P_ = lambda f, *a: [lambda net: f(net, *a)]
    table = (("sizes, degree", "f < T, and the range of the degree: the cheaters sign alone", P_(alone)), ("degree", "the range of the degree: s1 shows", P_(flat_shares)),
             ("dealer, link origin", "a deal from the dealer of the description, and the origin from the link: a key of the adversary is published", P_(planted, "link")),
             ("named deal", "a deal names its description: the count passes L", P_(reread, "row")), ("named deal", "the same: one honest approval signs where two must", P_(reread, "T")),
             ("once", "a name is taken once: the count passes L", P_(reread, "same")), ("public key", "the public key against the reports: a key of the adversary is published", P_(planted, "key")),
             ("set", "the size of a set that prepares: the count passes L", P_(over, "set")), ("merge", "the condition for merged counters: the same", P_(over, "merge")),
             ("own limit", "the limit of a counter that does not merge: the same", P_(over, "apart")),
             ("form kid", "a holder forms the name of a dealt key: the true deal is refused", P_(planted, "block")), ("form kid, once", "the same, and a name is taken once: a forgery", P_(planted, "move")),
             ("all report", "reports of all holders: a key of the adversary is published", P_(planted, "few")), ("origin", "list and origin in a report: the same", P_(planted, "origin")),
             ("memory", "no token comes from a disk: the key shows", P_(twice, "disk")), ("whole state", "a write compares the state: the count passes L", P_(over, "twins")),
             ("approved", "an approval: a forgery", P_(messages, "none")), ("approval key", "an approval under this key: a forgery", P_(messages, "key")),
             ("format", "the signer forms M': a forgery", P_(messages, "raw")), ("context", "a context of at most 255 bytes: a forgery", P_(messages, "long")),
             ("row", "widths from the row: the key shows", P_(narrow)), ("row", "L from the row: the count passes L", P_(over, "row")), ("makers", "all holders make pieces: the same", P_(over, "halves")),
             ("rising", "S rises: parities of c s1 show", P_(scaled, "repeat")), ("members, held keys", "S holds holders only, and a key that is not held refuses the step (it reads as zeros): the same", P_(scaled, "outside")), ("size", "T signers: one honest approval signs where two must", P_(small)),
             ("batch size", "the range of K: the count passes L", P_(over, "minus")), ("counter range, no wrap", "the range of a counter, and counters that do not wrap: the same", P_(over, "wrap")), ("nonce", "the own nonce: the same", P_(over, "replay")),
             ("own counter", "the own counter: the same", P_(over, "low")), ("cap", "the test of L: the same", P_(over, "cap")), ("write first", "the write comes first: the same", P_(over, "lazy")),
             ("spend", "the drop of the nonce, where counters do not merge: the difference of two pieces shows", P_(again, True)),
             ("deliver", "the verdict: all indices of a released attempt show", P_(spoiled)), ("unbound", "a token binds once: the challenge is picked", P_(chosen, "message")),
             ("unbound, erase", "the same, and Answer erases it: the key shows", P_(twice, "same")), ("tag", "the tag on w1: the challenge is picked", P_(chosen, "top")),
             ("bound message", "M' from the token: a forgery", P_(messages, "late")), ("mu", "mu from the own key: a forgery", P_(messages, "mu")), ("weights", "weights from the set of the batch: parities of c s1 show", P_(scaled, "late")),
             ("request in masks, challenge in masks", "request and challenge in the masks: parities show on two messages", P_(split, "message")), ("tag, challenge in masks", "the tag, and the challenge in the masks: parities show on two values of w1", P_(split, "top")),
             ("helper tags", "the tags of helpers: the challenge is picked among batches", P_(absent)), ("verify", "Verify at Combine: a false signature is given out", P_(spoils)))
    idle = (("sizes", "f < T alone", P_(alone)), ("dealer", "the dealer of the description alone", P_(planted, "link")), ("link origin", "the origin from the link alone", P_(planted, "link")), ("counter range", "the range of a counter alone", P_(over, "wrap")),
            ("no wrap", "counters that do not wrap alone", P_(over, "wrap")), ("abort", "the end of a batch at a failed tag", P_(guessed)), ("set approved", "the approval of set and size", P_(unasked)), ("spend", "the drop of the nonce under merged counters", P_(again)), ("erase", "the erasure alone", P_(repeated)),
            ("request in masks", "the request in the masks alone", P_(split, "message")), ("challenge in masks", "the challenge in the masks alone", P_(split, "message") + P_(split, "top")),
            ("members", "the test that S holds holders only, alone", P_(scaled, "outside")), ("held keys", "the refusal of a key that is not held, alone", P_(scaled, "outside")))
    return table, idle
