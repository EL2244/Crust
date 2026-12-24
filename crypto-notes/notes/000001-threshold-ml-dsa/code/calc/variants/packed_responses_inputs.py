"""Packed responses, grids and second listings as messages between parties, with the tests of Tables A to D of proofs/packed-responses.md; it also plays tests of its own for Pingo on teams (a partition into teams, one worker from each team, worker sets inside S and named in pid, T = N on a set-up).

Run: python3 packed_responses_inputs.py   (about five minutes)
Honest runs sign at full size for a stock verifier. Each play of a lying coordinator runs on linear forms, under all rules and with the rule of its row dropped.
"""
from _packed_plays import *

lists = lambda n, **change: turns(n, **dict(lists=True, T0=3) | change)
false = lambda n, ys: bool(n.opened(lambda v: any(v["d1"] == y.d1 and list(v["coin"]) != y.true() for y in ys)))
whole = lambda x: [(x, j) for j in range(x.K)]
TRIO = apart(7, ((1, 2, 3), (4, 5), (6, 7)))


def stock(g, K=8, S=FIVE, W=W1, ok=None, **at):
    g.approve(g.good if ok is None else ok, b"m", b"n"), g.lasting(W)
    x = Opened(g, S, W, K, **at)
    return x.bind() if x.ok else None


def through(coin, xs):
    """Another polynomial with the same points at xs."""
    more = [1]
    for x in xs:
        more = [(a - x * b) % P for a, b in zip([0] + more, more + [0])]
    return [(a + b) % P for a, b in zip(coin + [0] * len(more), more + [0] * len(coin))][:max(len(coin), len(more))]


def unapproved(n, V=C, told={}, **change):
    g = lists(n, **change)
    if g.gid and (x := stock(g, ok=())):
        g.approve(g.good, b"other")
        y = Listing(g, whole(x), b"m", V, FIVE, b"label", told=told(g, x) if told else {})
        y.run(list(range(8)))
    return forged(n)


def bent(n, xs, S=FIVE, V=(1, 3, 4), how=None, **change):
    """After the list opens, Stage gets a false coin through the points xs."""
    g = ramp(n, lists=True, T0=3) if how == "ramp" else lists(n, **change)
    at = dict(at=dict(S=S, W=W1)) if how == "form" else {}
    if not g.gid or not (x := stock(g, S=FIVE if how == "told" else S, W=FIVE if how == "ramp" else W1, **at)):
        return False
    x.S = S
    y = Listing(g, whole(x), b"m", V, g.all[:g.r["TO"]])
    if not y.coin:
        return False
    coin = [y.coin[0] + P, *y.coin[1:]] if how == "plus" else through(y.coin, xs)
    if how == "later":
        y.stage([0])
    if how == "mirror":
        y.vouch(coin, [3], W=(1, 4, 5), d1=y.d1)
        y.tags = {(i, p): t for (p, i), t in y.tags.items() if i > 3}
    y.run([1, 2, 3, 4, 5, 6, 7], coin=coin, first=how not in ("later", "mirror"))
    return false(n, [y])


def many(n, how=None, **change):
    """More coins open on one attempt than the cap of the proof allows."""
    g = lists(n, **change)
    S = (1, 2, 4, 5, 6) if how == "apart" else FIVE
    if not g.gid or not (x := stock(g, 2, S)):
        return False
    told, coins = dict(idle={3: dict(idle=True)}, W={3: dict(W=(1, 2, 5))}).get(how, {}), 0
    for _ in range(5):
        y = Listing(g, whole(x), b"m", (1, 2, 4), FIVE, told=told)
        coins += y.coin == y.true()
        y.close()
    return coins > 2


def again(n, how):
    """One nonce meets a second challenge or a second test."""
    g = lists(n, p=0.5)
    x = stock(g, 16)
    y = Listing(g, whole(x) + whole(x) * (how == "twice"), b"m", W1, FIVE)
    if how == "twice":
        both = y.stage(list(range(32))) if y.coin else []
        return any(y.answer([a, a + 16]) for a in both if a + 16 in both) and n.falls()
    first = y.stage(list(range(16)))
    if how == "test":
        rest = [a for a in range(16) if a not in first and y.picks[a]]
        return y.run(rest, first=False) > 0
    y.answer(first[:4])
    if how == "same":
        y.answer(first[:1])
        return n.leaks() or n.falls()
    if how == "restart":
        g.p[3].restart(), g.p[3].load(gid=g.gid)
    if how == "close":
        y.close()
    Listing(g, [(x, j) for j in first[:4]], b"n", W1, FIVE).run([0, 1, 2, 3])
    return n.falls()


def rebound(n):
    g = lists(n, p=0.5)
    x = stock(g, 16)
    Listing(g, whole(x), b"m", W1, FIVE).run(list(range(16)))
    x.total = (x.total + 1) % 1024
    for a in range(0, 16, 4):
        Listing(g, whole(x.bind() if a == 0 else x)[a:a + 4], b"n", W1, FIVE).run([0, 1, 2, 3])
    return n.falls()


def early(n, how):
    """The cheaters read the coin off the terms of one idle signer, before the worker has counted."""
    g = lists(n)
    x = stock(g, 2)
    y = Listing(g, whole(x), b"m", (1, 2, 4), FIVE, who=[4], told={4: dict(S=(1, 2, 4), W=(1, 2)) if how == "small" else {}})
    if not y.terms[4]:
        return False
    S, k = (1, 2, 4) if how == "small" else FIVE, g.p[4].keys[g.gid]
    known = lambda e: sum(number(P, "pad", n.have(k["pair"][l]), y.d1, e if g.p[1].uses("pads name the coefficient") else 0) for l in C) * g.p[1].uses("pads on terms")
    t, w = [a + known(e) for e, a in enumerate(y.terms[4])], terms(S, S.index(4), 3)
    points = {c: g.p[c].own(g.p[c].keys[g.gid], FIVE, y.d1) for c in C}
    tries = [t[0] * pow(w[0], -1, P), (t[0] - t[1]) * pow(w[0] - w[1], -1, P)]
    return any([sum(terms((1, 2, 4), i, 3)[e] * v for i, v in enumerate((points[1], points[2], own))) % P for e in range(3)] == y.true() for own in tries)


def cycle(n):
    """Idle pairs list on four sets S. On one d1 their pads toward worker 3 cancel in the alternating sum, which gives its point and so the coin, before it has counted."""
    g = lists(n)
    x, k, total, weight = stock(g, 2), g.k(), 0, 0
    for sign, pair in zip((1, -1, 1, -1), ((4, 5), (5, 6), (6, 7), (4, 7))):
        S = W1 + pair
        y = Listing(g, whole(x), b"m", W1, FIVE, b"label", who=pair, told={a: dict(S=S) for a in pair})
        d1 = g.p[1].d1(k, S, W1, W1, y.mu, b"label", y.names)
        points = [g.p[c].own(g.p[c].keys[g.gid], S, d1) for c in C]
        total += sign * sum(y.terms[a][0] + sum(number(P, "pad", n.have(g.p[c].keys[g.gid]["pair"][a]), d1, 0) for c in C) for a in pair)
        total += sign * sum(terms(S, t, 3)[0] * v for t, v in enumerate(points))
        weight += sign * terms(S, 2, 3)[0]
    points = [g.p[c].own(g.p[c].keys[g.gid], FIVE, y.d1) for c in C] + [-total * pow(weight, -1, P) % P]
    return [sum(terms(W1, t, 3)[e] * v for t, v in enumerate(points)) % P for e in range(3)] == y.true()


def moved(n, how):
    """The honest parties approve the message under another key, or for another signer set."""
    g = lists(n)
    g.approve(g.good, b"m", S=(1, 2, 3, 4, 6) if how == "set" else None)
    g.gid = g.gid if how == "set" else g.born()
    Listing(g, whole(stock(g, ok=())), b"m", (1, 3, 4), FIVE).run(list(range(8)))
    return forged(n)


def label(n):
    """The coordinator searches for a label whose challenge it likes, before anyone lists."""
    g = lists(n)
    x, k = stock(g, 6), g.k()
    for j in range(6):
        mu, w = k["ring"].mu(k["pub"], b"m"), x.sums()[j]
        t = next(t for t in range(10**6) if (p := k["ring"].pick(k["pub"], mu, w, 3, (g.p[1].d1(k, FIVE, W1, W1, mu, t.to_bytes(8, "big"), ((x.sk, j),)), 0, 0), b"")) and chosen(p[0]))
        Listing(g, [(x, j)], b"m", W1, FIVE, t.to_bytes(8, "big")).run([0])
    return picked(n)


def asked(n, how):
    g = lists(n, p=0.5)
    x = stock(g, 16)
    y = Listing(g, whole(x), b"m", W1, FIVE)
    first = y.stage(list(range(16)))
    if how == "five":
        y.answer(first[:3]), y.answer(first[3:6])
        return len(n.releases()) > 4
    if how == "rejected":
        y.answer([a for a in range(16) if a not in first and y.picks[a]][:1])
        return n.leaks()
    new = lambda: [n.rng.bytes(48) for _ in range(16)]
    if how == "made up":      # four stocks with one string at the honest place and one index
        made = [dict(x.inputs, cms=(n.rng.bytes(32), NONE, NONE)) for _ in range(4)]
        y.carry([0, 1, 2, 3], [4], stocks=made, attempts=[(t, 7) for t in range(4)], places=[0, 1, 2, 3], tildes=new()[:4])
    if how == "sets":      # the stock names cheaters only, in a list of the right length
        y.carry([0, 1, 2, 3], stocks=[dict(x.inputs, W=(1, 1, 2), cms=(NONE,) * 3)], tildes=new())
    if how == "valid":      # after four releases, each worker set in S at the stock, with the honest commitment at its place, on true and on new challenges
        y.answer(first[:4])
        for W in [W for W in sets(FIVE, 3) if W not in FANO]:
            made = dict(x.inputs, W=W, cms=tuple(x.c.get(i, x.c[1])["cm"] for i in W), draws=tuple(x.c.get(i, x.c[1])["draws"] for i in W))
            [y.carry(first[:4], stocks=[made], **more) for more in ({}, dict(tildes=new()))]
        return n.leaks() or n.falls()
    if how == "lb":
        [y.carry([0], tildes=new(), lb=b"lb") for _ in range(4)]
    if how == "worker":
        [y.carry([0], [3], tildes=new()) for _ in range(5)]
    if how == "cheaters":
        y.carry([0, 1, 2, 3], W=C, stocks=[dict(x.inputs, cms=(NONE,) * 2, draws=x.draws[:2])], tildes=new())
    if how == "names":      # after a release, the commitments of a second stock under the names of the first
        z = Opened(g, FIVE, W1, 16).bind()
        y.answer(first[:4]), y.carry(first[:4], stocks=[z.inputs], names=[x.sk])
        return n.leaks()
    return n.falls()


def lined(n):
    """The workers are the line 1, 2, 4, so the honest one holds no part of the hidden piece."""
    g = lists(n, TO=3)
    g.lasting(W1)
    return bool(x := stock(g, W=(1, 2, 4))) and Listing(g, whole(x), b"m", (1, 3, 4), (1, 2, 4)).run(list(range(8))) * 0 + n.leaks()


def missed(n):
    """On three teams S misses the team 6, 7, and its idle signers are the cheaters. So no worker holds a part of the hidden piece of that team."""
    g = lists(n, blocks=TRIO)
    g.lasting((1, 4, 6)), g.approve(g.good, b"m")
    x = Opened(g, FIVE, (3, 4, 5), 32)
    return x.ok and Listing(g, whole(x.bind()), b"m", (1, 3, 4), FIVE).run(list(range(32))) > 0 and n.leaks()


def reopened(n):
    """A cheater changes its opening between the stock and the list."""
    g = lists(n)
    x = stock(g)
    x.sd[1] = n.rng.bytes(48)
    Listing(g, whole(x), b"m", W1, FIVE).run(list(range(8)))
    return n.leaks() or picked(n)


def pooled(n, blocks=(0,), workers=TEAMS, V=(1, 4, 5), lie=False, ok=None, K=4, S=None, pool={}, block={}, **change):
    g = pingo(n, **change)
    if g.gid and (z := Pool(g, S or g.all, workers, K, **pool)).ok:
        g.approve(g.good if ok is None else ok, b"m")
        [z.block(b, b"m", V, lie, **block) for b in blocks]
    return n.leaks() or n.falls()


def filed(n):
    """At Score the coordinator names a file that gives a challenge of its choice."""
    g = pingo(n, file=True)
    z = Pool(g, g.all, TEAMS, 1, bytes(8))
    g.approve(g.good, b"m")
    [z.block(b, b"m", (1, 4, 5), search=chosen) for b in (0, 2, 4, 6)]
    return picked(n)


def honest(ring, kind, count):
    """Gives a run on count messages, with all parties honest. It is True if no step refuses, each signature verifies and, on forms, no sum shows. A restart comes halfway, but on a ramp."""
    def run(n):
        r = dict(two=row("turns", rounds=2), tags=row("turns", T=3, T0=3, helpers=True, gates="tags"), lists=row("turns", lists=True, T0=3), plain=row("turns", grid=0, V=165000000, p1=45587),
                 teams=row("turns", TO=7, helpers=True, blocks=TRIO), ramp=row("ramp"), ramp2=row("ramp", rounds=2, seeds="set-up", universe="all", TO=7),
                 ramp3=row("ramp", lists=True, T0=3), pingo=row("pingo"), pingo2=row("pingo", teams=None, T=5, TO=5, T0=5),
                 pingo3=row("pingo", teams=((1, 2), (3, 4), (5, 6), (7,)), n=4, seeds="set-up", V=125000000, p1=36151, p2=29))[kind]
        g, K, free, done = Group(n, r, ring=ring), 6 if r["n"] > 3 or r["base"] == "pingo" else 16, [], []
        W = FIVE if r["base"] == "ramp" else (1, 4, 6) if kind == "teams" else W1
        S, O = dict(tags=(1, 5, 7), teams=(2, 3, 4, 5, 7)).get(kind, FIVE), g.all if r["TO"] == 7 else FIVE
        shat = g.lasting(W) if r["base"] != "pingo" else None
        for m in range(count):
            msg = b"%d" % m
            g.approve(g.all, msg, S=g.all[:r["T"]] if r["base"] == "pingo" else S)
            if m == count // 2 and r["base"] != "ramp":
                [(p.restart(), p.load(gid=g.gid)) for p in g.p.values()]
                free = []
            if r["base"] == "pingo":
                z = Pool(g, g.all[:r["T"]], dict(pingo=TEAMS, pingo2=((1, 2, 3), (1, 2, 5)), pingo3=((1, 3, 5, 7), (2, 4, 6, 7)))[kind], K)
                done.append(next(b for b in range(99) if z.block(b, msg, (2, 3, 6) if r["teams"] else FIVE)))
            while r["base"] != "pingo":
                if not r["lists"] and Session(g, S, W, K).run(msg, O, shat):
                    break
                if r["lists"]:      # two blocks under one coin; a block that was not asked for comes first in the next list
                    free += whole(Opened(g, S, W, 2 * K).bind()) if len(free) < 2 * K else []
                    y, free = Listing(g, free[:2 * K], msg, (1, 4, 5), O), free[2 * K:]
                    signed = y.run(list(range(K)), shat)
                    spare = y.at[K:] if signed else []
                    signed = signed or y.run(list(range(K, 2 * K)), shat, first=False)
                    y.close()
                    free = spare + free
                    if signed:
                        break
        if ring is Values:
            seen.extend(n.memo["signed"])
        return not n.refused and all(n.memo.get("signed", [])) and not (ring is Forms and (n.leaks() or n.fixes()))
    return run


other_list = lambda g, x: {p: dict(msg=b"other") for p in (4, 5)}
bare = lambda g, x: {p: dict(msg=b"other", d1=g.p[1].d1(g.k(), FIVE, W1, (1, 4, 5), g.k()["ring"].mu(g.k()["pub"], b"m"), b"label", tuple((x.sk, j) for j in range(8)))) for p in (4, 5)}
each = lambda g, x: {3: dict(V=(1, 2, 4)), 4: dict(V=(1, 2, 5)), 5: dict(V=(1, 2, 3))}
A += [("row in the list", "the row stands in the list: a forgery", [lambda n: unapproved(n, T0=2, listed=False)]),
      ("count of approvers", "T0 above f: a forgery, under lists and on teams", [lambda n: unapproved(n, T0=2), lambda n: pooled(n, (0, 2), V=(1, 4), ok=(), T0=2) * 0 + forged(n)]),
      ("majority under lists", "T of 2f + 1 or more under lists: a false coin", [lambda n: bent(n, [3], W1, W1, T=3)]),
      ("cap on listings", "the cap J in the row: five coins on one attempt", [lambda n: many(n, J=8)]),
      ("a restart drops stocks", "a restart drops stocks with their marks: the key", [lambda n: again(n, "restart")]),
      ("steps of the form", "a key takes the steps of its form only: a false coin", [lambda n: bent(n, [3], W1, W1, "form", lists=False, helpers=True, T=3)])]
Cs = [("a step uses up its state", "a state binds one stock: the key", [rebound]),
      ("S holds W, sets at an idle signer", "S holds W, at Commit and at idle signers: five coins", [lambda n: many(n, "apart")]),
      ("worker set at Commit, sets at an idle signer", "the worker set, at Commit and at idle signers: a response on a piece that the test did not read", [lined]),
      ("worker set at Commit", "the worker set at Commit, on teams where S misses one: the same", [missed]),
      ("size of S at Commit", "the size of S at Commit: a false coin", [lambda n: bent(n, [3], W1, W1, TO=3)]),
      ("sets from the stocks", "S and W come from the stocks: a false coin", [lambda n: bent(n, [3], W1, W1, "told", TO=3)]),
      ("attempts differ", "the attempts of a list differ: the key", [lambda n: again(n, "twice")]),
      ("attempt is free", "a listed attempt is free: the key", [lambda n: again(n, "spent")]),
      ("count under J", "counts stay at J or under: five coins", [many]),
      ("no worker is idle", "no worker lists as an idle signer: five coins", [lambda n: many(n, "idle")]),
      ("list names W", "d1 names W: five coins", [lambda n: many(n, "W")]),
      ("size of V", "the size of V: a forgery", [unapproved]),
      ("V inside S", "V lies in S: a forgery", [lambda n: unapproved(n, (1, 6, 7))]),
      ("approval", "approval at List: a forgery", [lambda n: unapproved(n, (1, 3, 4))]),
      ("approval names the key", "an approval names the key at List: a forgery", [lambda n: moved(n, "key")]),
      ("approval names S", "an approval names S at List: a release for a set that no honest party approved", [lambda n: moved(n, "set")]),
      ("signer forms d1", "a signer forms d1: a forgery", [lambda n: unapproved(n, (1, 4, 5), bare)]),
      ("list names mu", "d1 names mu: a forgery", [lambda n: unapproved(n, (1, 4, 5), other_list)]),
      ("list names the approvers", "d1 names V: a forgery", [lambda n: unapproved(n, (1, 2, 4), each)]),
      ("pads on terms", "terms travel under pads: the coin opens early", [lambda n: early(n, "bare")]),
      ("pads name the coefficient", "pads name the coefficient: the coin opens early", [lambda n: early(n, "same")]),
      ("list names S", "d1 names S: the coin opens early", [cycle]),
      ("shift reads the coin", "the shift reads the coin: a chosen challenge", [label]),
      ("own point", "the own point at a worker: a false coin, in turns and on a ramp", [lambda n: bent(n, [4, 5]), lambda n: bent(n, [4, 5], how="ramp")]),
      ("own point at an idle signer", "the own point at an idle signer: a false coin", [lambda n: bent(n, [3])]),
      ("tags of idle signers", "tags of all idle signers: a false coin", [lambda n: bent(n, [3])]),
      ("count of coefficients", "f + 1 coefficients: a false coin", [lambda n: bent(n, [3, 4, 5])]),
      ("one encoding", "coefficients under P: a second string for the coin", [lambda n: bent(n, [], how="plus")]),
      ("kept coin", "later stages read the kept coin: a false coin", [lambda n: bent(n, [3], how="later")]),
      ("tag names its ends in order, idle signer forms d1 for its tags", "a tag names its ends in order, on a formed d1: a false coin", [lambda n: bent(n, [3], how="mirror")]),
      ("still listed", "a staged attempt is still listed: a second test", [lambda n: again(n, "test")]),
      ("Close frees no spent attempt", "Close frees no spent attempt: the key", [lambda n: again(n, "close")]),
      ("four at most", "four responses for a list: five releases", [lambda n: asked(n, "five")]),
      ("flag is set", "responses on set flags only: a rejected response", [lambda n: asked(n, "rejected")]),
      ("labels name the position", "labels name the position: the key", [lambda n: asked(n, "made up")]),
      ("one worker set for all stocks, worker set at Carry", "one worker set for all stocks, and the worker set at Carry: the key, by the set of a stock", [lambda n: asked(n, "sets")]),
      ("carrier forms sk", "a carrier forms sk: sums on the nonces of two stocks", [lambda n: asked(n, "names")]),
      ("carrier forms lb", "a carrier forms lb: the key", [lambda n: asked(n, "lb")]),
      ("no worker carries", "no worker carries: the key", [lambda n: asked(n, "worker")]),
      ("worker set at Carry", "the worker set at Carry: the key", [lambda n: asked(n, "cheaters")])]
D = [("one from each team", "one worker from each team: the classes of a release", [lambda n: pooled(n, (1, 3), ((1, 2, 4), (2, 5, 6)))]),
     ("workers inside S", "worker sets lie in S: the key", [lambda n: pooled(n, (), ((1, 4, 6), (2, 5, 7)), S=(2, 3, 5, 6, 7), T=5, TO=5)]),
     ("pid names the worker sets", "pid names the worker sets: sums on the response of one worker",
      [lambda n: pooled(n, (0, 2), ((2, 4, 6), (2, 5, 7)), (1, 4, 6), pool=dict(told={l: dict(workers=((1, 4, 6), (2, 5, 7))) for l in (3, 5, 7)}))]),
     ("the first active set opens", "the first active set opens the mask: the classes of a release", [lambda n: pooled(n, (1, 3), pool=dict(first=dict(W=(1, 2, 4))))]),
     ("class names the block", "a class names the block: the key", [lambda n: pooled(n, (0, 2, 4, 6, 8), K=1)]),
     ("class names the attempt", "a class names the attempt: sums on nonces", [lambda n: pooled(n, (0, 2))]),
     ("class names its owner", "a class names its owner: sums on nonces", [lambda n: pooled(n, (1, 3))]),
     ("kept file in Pingo", "the kept file: a chosen challenge", [filed])]
D += [(x, x + ": a part of a response beside a false proof", [lambda n: pooled(n, (0, 2), lie=True)])
      for x in ("a keeper locks its high part", "a keeper covers its point", "lock seeds travel under the key", "one cover for each keeper")]
IDLE += [("S holds W", "S holds W alone", [lambda n: many(n, "apart"), lambda n: session(turns(n), S=(1, 2, 4, 5, 6), ok=(4, 5)) and forged(n)]),
         ("sets at an idle signer", "the tests on S and W at an idle signer alone", [lambda n: many(n, "apart"), lined, lambda n: early(n, "small")]),
         ("openings at List", "the openings at List", [reopened]),
         ("one response", "one response for an attempt", [lambda n: again(n, "same")]),
         ("tag names its ends in order", "the order of ends in a tag alone", [lambda n: bent(n, [3], how="mirror")]),
         ("idle signer forms d1 for its tags", "a formed d1 for tags alone", [lambda n: bent(n, [3], how="mirror")]),
         ("one worker set for all stocks", "one worker set for all stocks alone", [lambda n: asked(n, "sets"), lambda n: asked(n, "valid")]),
         ("teams on a set up", "teams for Pingo on a set-up alone", [lambda n: outside(n, False), lambda n: pooled(n, (0, 1, 2, 3), ((1, 2, 3), (1, 2, 5)), tuple(range(1, 8)), teams=None, T0=7, seeds="set-up")]),
         ("pid names the file", "the file in pid", [lambda n: pooled(n, (0, 1), pool=dict(file=bytes(8), told={7: dict(file=b"12345678")}), file=True)]),
         ("own numbers in Pingo", "the own numbers in Pingo", [lambda n: pooled(n, block=dict(told={i: dict(draws=[(2,) * 4] * 3) for i in range(1, 8)}))]),
         ("ct names the numbers", "the numbers in ct", [lambda n: pooled(n, block=dict(told={i: dict(draws=[(2,) * 4] * 3) for i in (2, 3, 5, 7)}))])]


def pooling(n, how):
    """The honest parties 3, 4 and 5 each approve the message for another set than the one that signs, 6 and 7 approve nothing, and no rule is dropped."""
    g = ramp(n) if how == "ramp" else turns(n, T=3, T0=3, helpers=True, p=0.9)
    [g.approve([i], b"m", S=(1, 2, i, 6, 7)[5 - g.r["T"]:]) for i in (3, 4, 5)]
    return (session(g, FIVE, ok=()) if how == "ramp" else session(g, W1, (1, 2, 4), ok=())) and forged(n)


def strict(rows, idle=False):
    """Under all rules, and in rows with no play, any sum on the key or on nonces beyond releases counts as a break. Where a row names the key, all places of it must show."""
    wrap = lambda play, text: lambda n: (play(n) or n.leaks() or n.fixes() > 0) if idle or not n.drop else play(n) and (": the key" not in text or n.falls())
    return [(rules, text, [wrap(p, text) for p in plays]) for rules, text, plays in rows]


WALKS = dict(two=dict(rounds=2), three={}, helpers=dict(T=3, T0=3, helpers=True), helpers2=dict(T=3, T0=3, helpers=True, rounds=2), tags=dict(T=3, T0=3, helpers=True, gates="tags"),
             teams=dict(helpers=True, blocks=TRIO), lists=dict(lists=True, T0=3, p=0.5), filed=dict(lists=True, T0=3, p=0.5, helpers=True, file=True), seven=dict(lists=True, T=7, T0=3, p=0.5, blocks=TRIO),
             ramp={}, ramp2=dict(rounds=2, seeds="set-up", universe="all", TO=6), ramp3=dict(lists=True, T0=3), ramp4=dict(lists=True, T0=3, seeds="set-up", universe="all", TO=7),
             pingo={}, pingo2=dict(T=5, TO=5), pingo3=dict(teams=((1, 2), (3, 4), (5, 6), (7,)), n=4, seeds="set-up", V=125000000, p1=36151, p2=29))


def walk(n, kind, rate):
    """A coordinator beside 0 to 2 cheaters, on two keys of one description. It changes fields and parts of fields, sends old requests again to any party or to a second process of it,
    and restarts parties (not on a ramp, whose key lies in memory). True if all claims stand."""
    base = kind.rstrip("234") if kind[:4] in ("ramp", "ping") else "turns"
    r, rng = row(base, **(dict(p=0.7) if base == "turns" else {}) | WALKS[kind]), n.rng
    some = lambda size, among=range(1, 8): tuple(sorted(int(x) for x in rng.choice(among, size, replace=False)))
    one = lambda xs: xs[int(rng.integers(len(xs)))]
    g = Group(n, r, some(one([0, 1, 2, 2, 2])))
    gids, twins, old, parts, past, asked, opened = [g.gid, g.born()], {}, {}, {}, [], [], {}
    for i, p in g.p.items():
        q = twins[i] = type(p)(n, i, p.rows) if base != "ramp" else p
        q.setups, q.admitted, q.store, q.ok = p.setups, p.admitted, p.store, p.ok
        [q.load(gid=x) for x in gids if q is not p]

    def note(a, b):
        old.setdefault(a, []).append(b)
        parts.setdefault(a, []).extend(b if isinstance(b, (tuple, list)) else [])
        [note(k, v) for k, v in (b.items() if isinstance(b, dict) else ()) if isinstance(k, str)]

    def bend(a, b):
        t = rng.random()
        if a in ("S", "W", "O", "V") and t < 0.6:
            return tuple(sorted(set(b) - {one(sorted(b))} | {one(g.all)})) if t < 0.3 and b else some(len(b) if b else 3)
        if a == "gid":
            return one(gids)
        if a == "coin" and b and t < 0.7:
            return through(list(b), some(one([1, 2])))
        if a in ("want", "places") and t < 0.7:
            return list(some(one([1, 2, 3, 4]), range(6)))
        if a == "tildes" and t < 0.5:
            return [one([x, rng.bytes(48)]) for x in b]
        if a == "helper" and t < 0.8:
            return b | {(f := one(sorted(b))): bend(f, b[f])}
        if isinstance(b, (tuple, list)) and b and t < 0.7:
            k = int(rng.integers(len(b)))
            new = b[k] | {(f := one(["cms", "draws", "digest"])): bend(f, b[k][f])} if a == "stocks" else one(parts[a])
            return type(b)([*b[:k], new, *b[k + 1:]])
        return one(old[a])

    def safe(p, name, msg):
        try:
            out = n.show(getattr(p, name)(**msg))
        except (KeyError, IndexError, ValueError, TypeError, AttributeError):      # lengths that an encoding would refuse
            return None
        if out is not None and not p.corrupt:
            x = p.lists[msg["pid"]] if "pid" in msg and name == "reveal" else p.states[msg["hd"], "sign"] if name == "reveal" else msg
            asked.append((p.i, name, msg, (x.get("gid"), x.get("S"))))
            if name == "list":
                k = p.keys[msg["gid"]]
                opened.setdefault(p.d1(k, msg["S"], msg["W"], msg["V"], k["ring"].mu(k["pub"], msg["msg"]), msg["label"], msg["attempts"]), dict(msg, by=set()))["by"].add(p.i)
        return out

    def lie(i, name, **msg):
        past.append((name, dict(msg)))
        [note(a, b) for a, b in msg.items()]
        while rng.random() < rate and i not in n.C:
            msg[a] = bend(a := one(sorted(msg)), msg[a])
        while rng.random() < rate:
            again, other = one(past[-40:])
            other = other | ({(a := one(sorted(other))): bend(a, other[a])} if rng.random() < 0.6 else {})
            safe(one([g.p, g.p, twins])[one(g.all)], again, other)
        return safe(g.p[i], name, msg)
    g.ask, free = lie, []
    for m in range(7):
        g.gid, msg = one([gids[0]] * 3 + [gids[1]]), b"%d" % m
        free = free if free and free[0][0].gid == g.gid else []
        W = next(W for _ in range(999) if g.p[1].works(g.k(), W := one([some(r["n"]), tuple(sorted(n.C | set(some(r["n"] - len(n.C)))))])))
        who = some(rng.integers(1, 8))
        more = lambda size: next(X for _ in range(9999) if set(W) <= set(X := some(size)))
        S = some(r["T"]) if r["helpers"] and not r["lists"] else more(r["T"])
        O, file = more(r["TO"]) if r["universe"] == "all" else S, rng.bytes(8) if r["file"] else b""
        key, form = one([g.gid] * 6 + gids), one(["all"] * 3 + ["these"] * 4 + ["other"])      # now and then the approval names the other key or another set
        [g.approve(who, msg, S=dict(all=None, these=X, other=some(r["T"]))[form], gid=key) for X in (S, *[x.S for x, _ in free[:1]])]
        try:
            if base == "pingo":
                z = Pool(g, S, (W, next(X for _ in range(999) if g.p[1].works(g.k(), X := some(r["n"], S)))), 3)
                [z.block(b, msg, some(3, S), rng.random() < 0.3) for b in range(3) if z.ok]
            elif r["lists"]:
                g.lasting(W)
                free = free if free and rng.random() < 0.7 else whole(Opened(g, S, W, 6, file=file).bind())
                y = Listing(g, free, msg, some(3, free[0][0].S), O if free[0][0].W == W else y.O)
                while rng.random() < 0.5:      # no Stage, and the same attempts under a new label
                    y.close()
                    y = Listing(g, free, msg, y.V, y.O)
                y.run([0, 1, 2]), y.run([2, 3], first=False)
                if rng.random() < 0.7:
                    y.close()
                    free = free[4:] + free[:4] * (rng.random() < 0.3)
            else:
                g.lasting(W), Session(g, S, W, 4, file=file).run(msg, O)
        except (KeyError, IndexError, ValueError, TypeError, AttributeError, StopIteration):
            pass
        if rng.random() < 0.1 and base != "ramp":
            p = g.p[one(g.all)]
            p.restart(), [p.load(gid=x) for x in gids]
    out = list(n.releases().values())
    names = [name for v in out for _, name, _ in v["by"].values()]
    count["released"] += len(out)
    count["refused"] += len(n.refused)

    def sent(i, m, gid, S):
        """Party i approved m under this key by Approve or by Reveal on a ramp, or under this key and S by Reveal or List."""
        words = {X for key, X, word in g.p[i].ok if (key, word) == (gid, m)}
        return any(j == i and q.get("msg") == m and (name == "approve" and at[0] == gid and words or name in ("reveal", "list") and at == (gid, S) and i in q.get("V", S) and (words if (base, name) == ("ramp", "reveal") else words & {None, S}))
                   for j, name, q, at in asked)
    opened = {d1: q for d1, q in opened.items() if set(q["S"]) - n.C <= q["by"]}
    listed = [at for q in opened.values() for at in set(q["attempts"])]
    true = lambda v, q: all(sum(a * i**e for e, a in enumerate(v["coin"])) % P == g.p[i].own(g.p[i].keys[q["gid"]], q["S"], v["d1"]) for i in g.good if r["universe"] == "all" or i in q["S"])
    return (not (n.leaks() or n.fixes()) and len(set(names)) == len(names) and len(set(n.tests)) == len(n.tests) and all(sum(sent(i, v["msg"], *v["under"]) for i in g.good) + len(n.C) >= r["T0"] for v in out)
            and all(listed.count(at) <= r["J"] for at in listed) and all(v["d1"] in opened and true(v, opened[v["d1"]]) for v in out if "coin" in v))


if __name__ == "__main__":
    bad, seen, count = [], [], dict(released=0, refused=0)

    def check(name, holds):
        print(("ok   " if holds else "FAIL ") + name, flush=True)
        bad.extend([] if holds else [name])

    kinds = "two tags lists plain teams ramp ramp2 ramp3 pingo pingo2 pingo3".split()
    controls(check, strict(A + B + Cs + D), strict(IDLE, True), [honest(Values, k, 20) for k in kinds] + [honest(Forms, k, 2) for k in kinds], Game)
    check("the stock verifier took %d signatures of %d, and none on a changed message" % (sum(seen), len(seen)), all(seen) and len(seen) >= 220)
    walks = [walk(Game(seed), kind, (0.03, 0.08, 0.2)[seed % 3]) for kind in WALKS for seed in range(24)]
    check("random walks in which all claims stand: %d of %d, with %d releases and %d refusals" % (sum(walks), len(walks), count["released"], count["refused"]), all(walks))
    drops = ("no worker carries", "two"), ("approval", "helpers"), ("approval names the key", "three"), ("approval names S", "three"), ("still listed", "lists"), ("count under J", "lists")
    stood = [sum(walk(Game(seed), kind, 0.1) for seed in range(30)) for kind in dict.fromkeys(kind for _, kind in drops)]
    check("further walks on four of these rows in which all claims stand: %d, %d, %d and %d of 30" % tuple(stood), stood == [30] * 4)
    broken = [sum(not walk(Game(seed, [rule]), kind, 0.1) for seed in range(30)) for rule, kind in drops]
    check("the further walks on the same seeds with one rule dropped break a claim: %d, %d, %d, %d, %d and %d of 30" % tuple(broken), all(broken))
    pools = [bool(pooling(Game(seed), how)) for how in ("helpers", "ramp") for seed in range(3)]
    check("under all rules, approvals for other sets give a release in a session, with helpers and on a ramp: %d of %d" % (sum(pools), len(pools)), all(pools))
    print("rows with a play that works: %d, %d, %d and %d in Tables A to D; rows with none: %d" % (len(A), len(B), len(Cs), len(D), len(IDLE)))
    raise SystemExit(bool(bad))
