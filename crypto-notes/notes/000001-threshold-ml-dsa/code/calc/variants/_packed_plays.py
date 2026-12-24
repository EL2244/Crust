"""Plays for packed_responses_inputs.py on Tables A and B. Parties 1 and 2 cheat on the Fano plane, unless a play says otherwise, and they miss the piece of the line 1, 2, 4."""
from _packed_drive import *

C, W1, W2, FIVE = (1, 2), (1, 2, 3), (1, 3, 5), (1, 2, 3, 4, 5)
TEAMS, chosen = ((1, 4, 6), (2, 5, 7)), lambda tilde: tilde[0] == 0 and tilde[1] < 16
turns = lambda net, up=None, listed=True, C=C, origin="own run", **change: Group(net, row("turns", **change), C, up=up, listed=listed, origin=origin)
ramp = lambda net, C=C, **change: Group(net, row("ramp", **change), C)
pingo = lambda net, C=(1, 4), **change: Group(net, row("pingo", **change), C)
forged = lambda n: bool(n.opened(lambda v: v["msg"] == b"m"))
picked = lambda n: bool(n.opened(lambda v: chosen(v["tilde"])))


def opens(g, *sets, **more):
    """The lasting mask on these sets. True if the view fixes as many sums on the key as a vector has places."""
    if g.gid:
        [g.lasting(W, **more) for W in sets]
    return g.n.falls()


def session(g, W=W1, S=FIVE, O=FIVE, K=8, msg=b"m", ok=None, **how):
    """The mask opens, the named parties approve, and one session runs."""
    g.approve(g.good if ok is None else ok, msg)
    g.lasting(W)
    x = Session(g, S, W, K, **how.pop("at", {}))
    x.done = x.run(msg, O, **how)
    return x


def small(n, N=3):
    g = turns(n, C=(1,), N=N, T=3, T0=3, TO=3, blocks=tuple(sets(range(1, N + 1), 2)), p=0.9)
    return g.gid and session(g, S=W1, O=W1, K=4) and n.leaks()


def plane(n):
    """Seeds from common pieces on the affine plane, for a signer set beside cheaters that hold all its hidden seeds."""
    common = lambda G: [b for b in AFFINE if not set(G) & set(b)]
    S = next(S for S in sets(range(1, 10), 5) if all(common(set(S) - set(u)) for u in sets(S, 2))
             and not any(set(C) <= set(b) for u in sets(S, 2) if set(C) & set(S) <= set(u) for b in common(set(S) - set(u))))
    return opens(turns(n, N=9, blocks=AFFINE, seeds="pieces", universe="signers"), next(W for W in sets(S, 3) if W not in AFFINE), S=S)


def hashed(n):
    """All holders are the universe, and the seeds come from common pieces. The cover adds a block for each single party, so each list of seeds has two entries, and each cheater holds the one that the other lacks."""
    return opens(turns(n, seeds="pieces", blocks=FANO + tuple(sets(range(1, 8), 1))), W1)


def family(n):
    gone = [set(G) | {x} for G in sets((2, 3, 4, 5), 3) for x in (6, 7)] + [{2, 3, 4, 5}]
    return opens(ramp(n, (1, 8), N=8, blocks=apart(8, [h for h in sets(range(1, 9), 4) if set(h) not in gone])), FIVE)


def outside(n, teams=True):
    """The seeds of a signer set come from the set-up on all holders, so a cheater outside the set holds them all."""
    if not teams:
        g = pingo(n, (6, 7), teams=None, T=5, TO=5, T0=5, seeds="set-up")
        return g.gid and Pool(g, FIVE, ()) and n.falls()
    g = pingo(n, (1, 6), teams=((1, 2), (3, 4), (5, 6), (7,)), n=4, T=5, TO=5, seeds="set-up")
    return g.gid and Pool(g, (2, 3, 4, 5, 7), ((2, 3, 5, 7), (2, 4, 5, 7))) and n.falls()


def other(n, how, origin="own run"):
    """The description names another set-up, or a store is filled from outside. An honest dealer may have dealt for another list of holders."""
    def up(g):
        name, ps = n.rng.bytes(32), g.p.values()
        if how == "liar":
            setup(n, [g.p[3]], g.all, 2, "liar", name)
        held = dict(place=(3, 2, 1, 4, 5, 6, 7), stranger=(*g.all, "stranger"), twice=(*g.all, 1), absent=(*g.all[:-1], "stranger")).get(how, g.all)
        return setup(n, [p for p in ps if p.i in held], held, 1 if how == "f" else 2, origin, name)
    g = turns(n, up, origin=origin)
    if how == "lost":
        g.p[3].restart()
        seeds = g.p[3].setups.pop(g.desc["setup"])
        g.p[3].load(gid=g.gid, seeds=n.show(seeds | dict(seeds={u: n.rng.bytes(32) for u in seeds["seeds"]})))
    return opens(g, W1)


def twin(n):
    g = turns(n)
    return g.lasting(W1, g.born()) is not None and opens(g, W1)


def twice(n):
    g = turns(n)
    x = session(g, K=12)
    g.approve(g.good, b"n")
    x.run(b"n", FIVE)
    return n.falls()


def kept(n, short):
    """Commit names another set than Reveal: one of f parties, or another one of T."""
    other = lambda i: dict(S=(1, max(i, 2)) if short else tuple(sorted({i, 3, 4, 6, 7} if i not in (3, 4) else {3, 4, 5, 6, 7})))
    return session(ramp(n), FIVE, at=dict(at=other), K=3) and n.leaks()


def double(n):
    """A second state of party 3 is told the list of the first. With no grid all numbers of draws are 1, so both states form one label."""
    g = turns(n, rounds=2, grid=0)
    g.approve(g.good, b"m")
    x, y = Session(g, FIVE, W1, 8), Session(g, FIVE, W1, 8)
    x.run(b"m", FIVE)
    y.cms, y.total = x.cms, x.total
    y.reveal(b"m", FIVE)
    y.sd = x.sd
    return y.sign() and n.leaks()


def told(n, **change):
    """Two honest workers, or one, get a changed field at Reveal."""
    g = turns(n, rounds=2, file="file" in change)
    x = session(g, W2, told={5: change}, at=dict(file=bytes(8)) if "file" in change else {})
    return n.leaks() or n.falls()


def line(n):
    """The workers are the line 1, 2, 4. Approval keys name no worker set, so true ones serve to draw them."""
    g = turns(n, rounds=2, TO=3)
    g.approve(g.good, b"m")
    [g.ask(p, "approve", gid=g.gid, W=W, msg=b"m") for p, W in ((3, (1, 4, 5)), (5, (1, 3, 4)))]
    return g.lasting(W1) is not None and session(g, (1, 2, 4), O=(1, 2, 4), approvers=()) and n.leaks()


def summed(n):
    g = turns(n, rounds=2)
    g.approve(g.good, b"m"), g.lasting(W2)
    x = Session(g, FIVE, W2, 8)
    x.run(b"m", FIVE, told={5: dict(total=x.total * 0, digest=H(x.total))})
    return n.leaks()


def numbers(n):
    g = turns(n, rounds=2)
    g.approve(g.good, b"m"), g.lasting(W1)
    x = Session(g, FIVE, W1, 8)
    x.draws = (*x.draws[:2], tuple(e + 1 for e in x.draws[2]))
    x.run(b"m", FIVE)
    return n.leaks()


def helped(n, how):
    g = turns(n, T=3, T0=3, TO=3 if how == "short" else 5, helpers=True, gates="tags" if how == "tags" else "gates", p=0.9)
    if how == "each":
        session(g, W2, (1, 2, 3), ok=(), told={3: dict(S=(1, 2, 5))})
    else:
        session(g, W1, dict(short=(1, 2), tags=(1, 2, 4), asked=(1, 2, 4), works=(1, 2, 3))[how], W1 if how == "short" else FIVE, ok=())
    return forged(n)


def elsewhere(n, how):
    """The honest parties approve the message for another signer set, or under another key. With helpers at T = 3, party 3 approves by Reveal or party 4 by Approve."""
    if how == "set":      # no helpers: with them Approve, which reads no set, gives this release under all rules
        g = turns(n, p=0.9)
        g.approve(g.good, b"m", S=(1, 2, 3, 4, 6))
        return session(g, ok=()) and forged(n)
    g = turns(n, T=3, T0=3, helpers=True, p=0.9)
    g.approve(g.good, b"m")
    g.gid = g.born()
    session(g, W1, (1, 2, 4) if how == "asked" else W1, ok=())
    return forged(n)


def late(n, how):
    """After the honest pad opens, a cheater searches for an opening, or the coordinator for a file, that gives a challenge of its choice."""
    g = turns(n, rounds=2, file=how == "file")
    g.approve(g.good, b"m"), g.lasting(W1)
    for _ in range(6):
        x, k = Session(g, FIVE, W1, 1, file=bytes(8 * (how == "file"))).reveal(b"m", FIVE), g.k()
        for t in range(10**6):
            more = dict(file=t.to_bytes(8, "big")) if how == "file" else {}
            x.sd |= {} if more else {1: t.to_bytes(48, "big")}
            if (p := k["ring"].pick(k["pub"], x.mu, x.sums()[0], 3, None, more.get("file", b""))) and chosen(p[0]):
                break
        x.sign(**more).carry([0])
    return picked(n)


def wanted(n, how):
    g = turns(n, p=0.9 if how == "five" else 0.5)
    g.approve(g.good, b"m"), g.lasting(W1)
    x = Session(g, FIVE, W1, 8).reveal(b"m", FIVE).sign()
    want = x.passed[:5] if how == "five" else [j for j in range(8) if x.picks[j] and j not in x.passed][:1]
    x.respond(want).carry(want)
    return len(n.releases()) > 4 if how == "five" else n.leaks()


def carried(n, who, times=5, base=turns, true=False, fixed=(), vary=None, **change):
    """Carry is asked several times on one attempt, each time with new challenges. fixed names copies that stay those of the session, and true lets the workers respond first."""
    g = base(n)
    W = W1 if g.r["base"] == "turns" else FIVE
    O = FIVE if g.r["TO"] == 5 else g.all
    x = session(g, W, O=O, most=4 * true)
    names = dict(ssid=x.label()["ssid"], lb=H("challenges", x.label()["ssid"], x.tildes))
    for t in range(times):
        x.carry([x.passed[0]], who, **{a: names[a] for a in fixed} | (vary(x, t) if vary else dict(tildes=[n.rng.bytes(48) for _ in x.tildes])) | change)
    return n.falls() or n.leaks()


def swapped(n):
    """After a release the carriers are asked under its name with the commitment of another state, which then signs too."""
    g = turns(n, p=0.9)
    x, y = session(g, K=2), Session(g, FIVE, W1, 2)
    x.carry(x.passed, ssid=x.label()["ssid"], cms=y.cms, draws=y.draws)
    y.run(b"m", FIVE)
    return n.fixes() > 0


def plain_run(n, W, sessions=1, **change):
    g = turns(n, rounds=2, **change)
    [session(g, W) for _ in range(sessions)]
    return n.leaks() or n.falls()


large, six = lambda n: opens(ramp(n, N=6), FIVE), lambda n: opens(ramp(n), (1, 2, 3, 4, 5, 6))      # groups that are too large to hold a common piece
wide = lambda n: ramp(n, seeds="set-up", universe="all", TO=7)
A = [("size of the universe, majority in the set up", "a universe of f + 2 or more, and a set-up of 2f + 1: sums on the nonces of one worker", [small]),
     ("universe in turns", "all holders as the universe in turns, on a set-up: the key", [lambda n: opens(turns(n, C=(1, 6), universe="signers"), (2, 3, 4), S=FIVE)]),
     ("set up in turns", "seeds from the set-up in turns, on all holders: the key, on a cover with small blocks", [hashed]),
     ("universe in turns, set up in turns", "both, for a signer set on common pieces of the affine plane: the key", [plane]),
     ("no family", "no seeds from pieces on a family: the key", [family]),
     ("groups fit, size of a group, no empty list", "T - f at most g, with the size of a group and no empty list of seeds: the key", [large]),
     ("source fits the universe", "a ramp takes a set-up on all holders only: the key", [lambda n: opens(ramp(n, (1, 6), seeds="set-up"), FIVE)]),
     ("all sign on a set up", "T = N for Pingo on a set-up, on teams: the key", [outside]),
     ("all sign on a set up, teams on a set up", "the same with the test for teams, on the Fano plane: the key", [lambda n: outside(n, False)]),
     ("partition", "teams are a partition into more than f: no piece is hidden", [lambda n, t=t: pingo(n, C, teams=t, n=len(t)).gid and not n.keyvars for t in (((1, 2, 3), (1, 4, 5), (2, 6, 7)), ((1, 3, 4, 5), (2, 6, 7)))]),
     ("admitted", "admitted by origin and name: the key", [lambda n: other(n, "liar")]),
     ("f of the set up", "the f of the set-up: the key", [lambda n: other(n, "f")]),
     ("count of holders", "the count of holders of a dealt set-up: the key", [lambda n: other(n, "stranger", "dealer")]),
     ("count of holders, only holders at admission", "the count of holders of an own set-up, and only holders at admission: the key", [lambda n: other(n, "stranger")]),
     ("count of holders, numbers at admission", "the count of holders of an own set-up, and the numbers at admission: the key", [lambda n: other(n, "twice")]),
     ("own place in the set up, numbers at admission", "the own place in an own or a dealt set-up, and the numbers at admission: the key", [lambda n: other(n, "place"), lambda n: other(n, "place", "dealer")]),
     ("seeds from the store", "a load reads seeds from the store: the key", [lambda n: other(n, "lost")]),
     ("worker set at Open", "the set of Open: the key in turns, a sum of hidden pieces on a ramp", [lambda n: opens(turns(n), W1, (1, 2, 4)), lambda n: opens(ramp(n), (1, 3))]),
     ("worker set at Open, size of a group, no empty list", "the same at T + 1 names, with the size of a group and no empty list: the key", [six]),
     ("labels name the key", "the lasting mask names the key: the difference of two keys", [twin]),
     ("masks name the worker set", "the masks of Open name the set: the key", [lambda n: opens(turns(n), *[W for W in sets(range(1, 8), 3) if W not in FANO])])]
B = [("a step uses up its state", "a step uses up its state: the key", [twice]),
     ("size of S at Commit, kept S", "the size of S at Commit, and the kept S: a known class", [lambda n: kept(n, True)]),
     ("worker set at Reveal", "the worker set at Reveal: a response on a piece that the test did not read", [line]),
     ("own cm", "the own cm: two nonces answer under one label", [double]),
     ("size of S", "the size of S at Reveal: a forgery", [lambda n: helped(n, "short")]),
     ("approval", "approval at Reveal and at Approve: a forgery", [lambda n: helped(n, "works"), lambda n: helped(n, "asked")]),
     ("approval names the key", "an approval names the key, at Reveal and at Approve: a forgery", [lambda n: elsewhere(n, "works"), lambda n: elsewhere(n, "asked")]),
     ("approval names S", "an approval names S at Reveal, with no helpers: a release for a set that no honest party approved", [lambda n: elsewhere(n, "set")]),
     ("ssid names S", "ssid names S: a forgery", [lambda n: helped(n, "each")]),
     ("tags of approvers", "tags of approvers: a forgery", [lambda n: helped(n, "tags")]),
     ("openings", "openings at Sign: a chosen challenge", [lambda n: late(n, "sd")]),
     ("kept file", "the kept file: a chosen challenge", [lambda n: late(n, "file")]),
     ("four at most", "four responses at most: five releases", [lambda n: wanted(n, "five")]),
     ("flag is set", "responses on set flags only: a rejected response", [lambda n: wanted(n, "rejected")]),
     ("worker set at Carry", "the worker set at Carry: the key, in turns and on a ramp", [lambda n, b=b, who=who: carried(n, who, base=b, W=C, cms=(NONE,) * 2, draws=((1,) * 8,) * 2) for b, who in ((turns, (4, 5)), (wide, (6, 7)))]),
     ("no worker carries", "no worker carries: the key", [lambda n: carried(n, (3,))]),
     ("carrier forms lb", "a carrier forms lb: the key", [lambda n: carried(n, None, fixed=("lb",))]),
     ("carrier forms ssid", "a carrier forms ssid: sums on the key", [swapped]),
     ("locks", "points travel under locks: the key", [lambda n: carried(n, None)]),
     ("lock names lb", "a lock seed names lb: the key, after one true call", [lambda n: carried(n, None, true=True)]),
     ("lock names the attempt", "a lock seed names the attempt: a rejected response", [lambda n: plain_run(n, W1)]),
     ("lock names its ends in order", "a lock seed names its ends in order: a point before the release", [lambda n: plain_run(n, W2)]),
     ("mask names the attempt", "a mask names the attempt: sums on the responses of one worker", [lambda n: plain_run(n, W2)]),
     ("class over all sets", "a class sums over all sets: the key", [lambda n: plain_run(n, W1)]),
     ("class names the attempt", "a class names the attempt: the key", [lambda n: plain_run(n, W1)]),
     ("class names cm", "a class names cm: the key", [lambda n: plain_run(n, W1, 2, grid=0)])]
IDLE = [("size of the universe", "the size of the universe alone", [small]),
        ("majority in the set up", "the size of a set-up alone", [small, lambda n: small(n, 4)]),
        ("groups fit, size of a group", "T - f at most g and the size of a group", [large]),
        ("groups fit, no empty list", "T - f at most g and the refusal of an empty list", [large]),
        ("size of a group, no empty list", "the size of a group and the refusal of an empty list", [large, six]),
        ("worker set at Open, size of a group", "the set of Open and the size of a group, at T + 1 names", [six]),
        ("worker set at Open, no empty list", "the set of Open and the refusal of an empty list, at T + 1 names", [six]),
        ("count of holders", "the count of holders of an own set-up alone", [lambda n: other(n, "stranger"), lambda n: other(n, "twice")]),
        ("own place in the set up", "the own place in the set-up alone", [lambda n: other(n, "place"), lambda n: other(n, "place", "dealer")]),
        ("only holders at admission, numbers at admission", "both tests on holders at admission", [lambda n, how=how, by=by: other(n, how, by) for how in ("stranger", "twice", "place", "absent") for by in ("own run", "dealer")]),
        ("own place at Open", "the own place at Open", [lambda n: (g := turns(n), g.ask(5, "open", gid=g.gid, W=W1), opens(g, W1))[2]]),
        ("size of S at Commit", "the size of S at Commit alone", [lambda n: kept(n, True)]),
        ("kept S", "the kept S alone", [lambda n: kept(n, True), lambda n: kept(n, False)]),
        ("senders", "the tests on O at a worker", [lambda n, O=O: session(turns(n, rounds=2), W2, O=O) and n.leaks() for O in ((1, 2, 3, 4, 5, 6, 7), (1, 2, 4, 6, 7))]),
        ("own numbers", "the own numbers of draws", [numbers]),
        ("digest of the sum", "the own digest of the sum", [summed]),
        ("ssid names O", "O in ssid", [lambda n: told(n, O=(1, 3, 5, 6, 7)), lambda n: carried(n, (4,), true=True, vary=lambda x, t: dict(O=(1, 2, 3, 4, 6 + t % 2)))]),
        ("ssid names the numbers", "the numbers in ssid", [lambda n, b=b: carried(n, None, true=b, vary=lambda x, t: dict(draws=((1 + t,) * 8,) * 3)) for b in (False, True)]),
        ("ssid names the file", "the file in ssid", [lambda n: told(n, file=b"12345678")]),
        ("sets at a carrier", "the tests on S and O at a carrier", [lambda n: carried(n, (4, 6), S=C, O=W1)]),
        ("wanted has a pick", "a pick for each wanted attempt", [lambda n: carried(n, None, vary=lambda x, t: dict(tildes=[NONE] * 8))]),
        ("class names its owner", "the owner in a class in turns", [lambda n: plain_run(n, W2, 2, grid=0, p=0.9)])]
