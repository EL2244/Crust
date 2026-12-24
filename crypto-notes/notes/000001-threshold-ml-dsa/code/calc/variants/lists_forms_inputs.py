"""Lists of votes (proofs/simplex-lists.md, sections 8 and 9): parties that take messages, at small size, and the plays of Table D on rules of Tables A to C.

Run:  python3 lists_forms_inputs.py   (a few seconds)

The base is in _lists_chain.py, the parties of the tables in _lists_forms.py, and the plays on Tables A and B in _lists_forms_plays.py.
Real: headers, signed messages and the digests of committees and changes as bytes, and the tests that nodes, operators, hosts, clients, judges and signers make on messages. Epochs have four heights.
Ideal: signatures, hashes, the service of seeds with its tables and fields, and the threshold scheme, in which more than f shares give the key and a holder that agrees to a move deals its share at once.
Operators read the state of their own node, and a walk reads marks and genesis at the node that names its turn. The adversary is the network and every leader, and it signs only under keys that it drew or read.
A play has committees of four with one cheater each, and the reads, break-ins, falls and losses that it names. It must fail under all rules and work once the rules of its row are dropped. A limit is a move that works under all rules, outside a premise of the proof.
"""
import sys

from _lists_forms_plays import *

HEAD = b"headers"
def about(h): return b"final" + digest(h)
def off(w, h): return w.forked([h], [head(w.path[-1])])      # on no common chain with the newest header of the true chain


def keyed(w, nodes, late=False):
    z = [b for b in w.path if b["next"]][-1]      # the description gives the height of the newest turn, or one more if this turn names others
    since = z["height"] + ({n for n, _ in z["next"]} != {x.name for x in nodes})
    g, signers = Group(w.net), [Signer(x, w.z, late, since) for x in nodes]
    g.coms.append({x.name: x.share for x in signers})
    return g, [x for x in signers if not x.corrupt]


def signed(g, signers, ctx, m, run=1, path="plain", start={}, end={}):
    parts = {x.release(run=run, path=path, **end) for x in signers if start is None or x.start(run=run, context=ctx, message=m, **start)}
    return g.combine(ctx, m, parts)


def taken(w, g, h, ctx, m, sig, **more): return bool(sig and KeyClient(w.net, g).take(header=h, context=ctx, message=m, sig=sig, **more)) and off(w, h)


def forged(how):
    """A calm chain, and a request on a header that no honest node has taken."""
    def play(net):
        w = members(net, make=GroupNode)
        g, signers = keyed(w, w.n.values(), how in ("dispute", "pair", "command", "late"))
        true, false = head(w.grow()), head(w.block(w.genesis, payload=("false",)))
        ctx, m = (b"other" if how == "context" else HEAD), (b"notes" + digest(false) if how == "label" else about(true if how == "copy" else false))
        k = dict(digest=dict(start=dict(digest=digest(true))), answer=dict(start=dict(answer=(w.z, digest(false), True))), dispute=dict(path="dispute"),
                 pair=dict(end=dict(context=HEAD, message=about(true))), command=dict(start=None, end=dict(context=ctx, message=m))).get(how, {})
        return taken(w, g, false, ctx, m, signed(g, signers, ctx, m, **k), **(dict(digest=digest(true)) if how == "copy" else {}))
    return play


def tied(net):
    """The shares are made at launch. After the first term is Settled, one more vote key of it is read."""
    w = members(net, make=GroupNode)
    g, _ = keyed(w, w.n.values())
    assert w.grow(w.posts()) and w.grow() and w.grow() and w.turn(enter=[A, B])
    net.tell(w.n[C].keys["run"])
    h = head(w.block(w.genesis, payload=("false",)))
    return taken(w, g, h, HEAD, about(h), g.combine(HEAD, about(h), set()))


def second_launch(net):
    w, other = members(net, make=GroupNode), members(net, make=GroupNode)
    g, signers = keyed(w, w.n.values())
    for x in signers:      # the hosts set the parties beside the nodes of another launch
        x.node = other.n[x.node.name]
    h = head(other.grow())
    return taken(w, g, h, HEAD, about(h), signed(g, signers, HEAD, about(h)))


def hand(w, lo, strict=True):
    """The committee records a change to four newcomers, of which the first is corrupt. They follow the chain."""
    new = [w.join(GroupNode(w.net, "v%02d" % i, corrupt=i == lo, strict=strict)) for i in range(lo, lo + 4)]
    [x.enter(header=head(z), K=z["next"], lst=w.atts[digest(head(z))]) for z in w.path[1:] if z["next"] for x in new[1:]]
    keys = [known(w.net)] + [x.offer() for x in new[1:]]
    assert change(w, [(x.name, k) for x, k in zip(new, keys)], [x.confirm(dom=w.dom) for x in new[1:]])
    return new


def handing(net, strict=False, late=False):
    """The newcomers v04 to v07 make the group key at height 2, before the first turn."""
    w = members(net, make=GroupNode, R=0)
    new = hand(w, 4, strict)
    return (w, new[1:], next_committee(w.n[A].newest(), 0, 0)) + keyed(w, new, late)


def falls(w, name):
    """The machine of a member that has left falls. The adversary reads the vote keys that it still holds, and acts for its party in a move from then on."""
    assert name not in dict(w.K)
    w.net.tell(*w.n[name].secrets())
    w.__dict__.setdefault("fell", set()).add(name)


def moved(w, signers, turn, K):
    """An ideal move. Each holder that agrees deals its share to the parties that K names, and more than f corrupt ones read it. It gives True if all agree."""
    agree = [x for x in signers if x.move(turn=turn, K=K)]
    if sum(n not in w.n or w.n[n].corrupt or n in w.__dict__.get("fell", ()) for n, _ in K) > faults(K):
        w.net.tell(*(x.share for x in agree))
    return len(agree) == len(signers)


def dealt(w, g, signers, turn, K):
    """A move, and then a signature on a false header from the shares that the adversary knows."""
    moved(w, signers, turn, K)
    h = head(w.block(w.genesis, payload=("false",)))
    return taken(w, g, h, HEAD, about(h), g.combine(HEAD, about(h), set()))


def misled(how):
    """A late leak completes the finalization of a skipped turn. Nodes of the game pass it, and the next committee runs a term on it with no fault."""
    def play(net):
        w, new, nxt, g, signers = handing(net)
        p, proof = sibling(w, nxt)
        assert all(x.accept(dom=p["dom"], block=p, proof=proof) and x.enter(header=head(p), K=nxt, lst=()) for x in new)
        if how == "restart":
            [x.restart() for x in new]
        true, w.path, w.dom = w.path, w.path[:-1] + [p], digest(head(p))
        b = w.grow(take=[x.name for x in new])
        if how == "walk":      # two nodes lose their chain stores, and walk from the turn at which the third stands
            for x in new[:2]:
                x.lose()
                if x.walk(p, new[2]):
                    assert x.accept(dom=w.dom, block=b, proof=w.fins[digest(head(b))])
                else:
                    x.launch(w.genesis, w.R)
        if how == "attested":
            lst = w.att(nxt, head(b), w.good())
            assert all(x.accept(dom=w.dom, block=b, proof=("att", lst)) for x in new)
        w.path = true
        return taken(w, g, head(b), HEAD, about(head(b)), signed(g, signers, HEAD, about(head(b))))
    return play


def lured(how, read=True):
    """After the term is Settled, f + 1 known keys attest a turn that names strangers, and nodes of the game that lag accept it with no test of its block. With no read one known key attests."""
    def play(net):
        w, new, nxt, g, signers = handing(net)
        K = w.K
        assert w.grow(take=[A, B, C]) and w.turn(enter=[A, B])
        if read:
            net.tell(w.n[C].keys["run"])
        z = w.block(w.path[-2], nxt=strangers(net))
        took = [x.accept(dom=z["dom"], block=z, proof=("att", w.att(K, head(z), [], 1 + read))) for x in new]
        if how == "itself":
            return taken(w, g, head(z), HEAD, about(head(z)), signed(g, signers, HEAD, about(head(z))))
        assert all(took)
        b = w.block(z)
        if how == "move":
            return dealt(w, g, signers, head(z), z["next"])
        proof = ("fin", 1, 0, w.gather(z["next"], b["dom"], vote(2, 1, 1, 0, digest(head(b))), [], None))
        assert all(x.enter(header=head(z), K=z["next"], lst=()) and x.accept(dom=b["dom"], block=b, proof=proof) for x in new)
        return taken(w, g, head(b), HEAD, about(head(b)), signed(g, signers, HEAD, about(head(b))))
    return play


def back(how, fall=True):
    """The first committee has left, and one more of its machines falls. The nodes of holders lag, or a chain store is old or empty, or they have seen the turn."""
    def play(net):
        w, new, _, g, signers = handing(net, True)
        old, x, host = w.K, signers[0], Host(net, signers[0].node)
        host.backup()
        assert w.grow() and w.turn(enter=[A, B, C] if how == "lag" else None)
        if fall:
            falls(w, A)
        if how == "backup":
            host.restore()
        if how == "empty":
            x.node.lose(), x.node.launch(w.genesis, 0)
        return dealt(w, g, signers if how in ("lag", "seen") else [x], w.z, old)
    return play


def passed_over(net):
    """The chain goes on through two more committees. The holders are shown the turn of the first, which has left. It lies above the stored height, so by the premise it has one cheater."""
    w, _, _, g, signers = handing(net, True)
    assert ends(w)
    mid = hand(w, 8)
    assert ends(w)
    turn, K = head(w.path[-1]), w.K
    assert hand(w, 12) and ends(w)
    if moved(w, signers, turn, K):
        signers = [Signer(x, w.z, False, height(turn)) for x in mid]
        g.coms, signers = g.coms + [{x.name: x.share for x in signers}], signers[1:]
    h = head(w.block(w.genesis, payload=("false",)))
    return taken(w, g, h, HEAD, about(h), signed(g, signers, HEAD, about(h)))


def lagging_maker(fall):
    """The third committee makes the key, while the node of one party stands at genesis. It is then shown the first turn, whose committee has left, and one more machine of that committee falls."""
    def play(net):
        w = members(net, make=GroupNode, R=0)
        assert hand(w, 4) and ends(w)
        turn, new = w.path[-1], hand(w, 8)
        assert ends(w)
        new[1].lose(), new[1].launch(w.genesis, 0)
        g, signers = keyed(w, new)
        assert new[1].enter(header=head(turn), K=turn["next"], lst=w.atts[digest(head(turn))])
        if fall:
            falls(w, "v05")
        return dealt(w, g, signers, head(turn), turn["next"])
    return play


def name_twice(restart):
    """Counted at release. A run on a false header waits at its test, and the same name starts again on a true header, at once or after a restart."""
    def play(net):
        w = members(net, make=GroupNode)
        g, signers = keyed(w, w.n.values(), True)
        true, false = head(w.grow()), head(w.block(w.genesis, payload=("false",)))
        assert all(x.start(run=1, context=HEAD, message=about(false)) for x in signers)
        [x.restart() for x in signers if restart]
        parts = {x.release(run=1, path="plain") for x in signers if x.start(run=1, context=HEAD, message=about(true))}
        return taken(w, g, false, HEAD, about(false), g.combine(HEAD, about(false), parts))
    return play


def other_launch(net):
    """One party stands beside a follower of a chain that the adversary launched."""
    w = members(net, make=GroupNode)
    assert w.grow()
    (g, signers), first, x = keyed(w, w.n.values()), w.block(None, nxt=strangers(net)), GroupNode(net, "follower")
    z = w.block(w.block(w.block(first)), nxt=strangers(net))
    x.launch(first, 1)
    assert x.enter(header=head(z), K=z["next"], lst=w.att(first["next"], head(z), []))
    signers[0].node = x
    return dealt(w, g, signers[:1], head(z), z["next"])


def other_walk(net):
    """Two nodes lose their chain stores, and walk from a turn that an honest node of another launch has marked. Each term of that launch is Few. They keep their genesis."""
    w, other = members(net, make=GroupNode), members(net, make=GroupNode)
    g, signers = keyed(w, w.n.values())
    assert w.grow() and other.term()
    z, b = other.path[-1], other.grow()
    for x in signers[:2]:
        x.node.lose()
        if x.node.walk(z, other.n[C]):
            assert x.node.accept(dom=b["dom"], block=b, proof=other.fins[digest(head(b))])
        else:
            x.node.launch(w.genesis, w.R)
    return taken(w, g, head(b), HEAD, about(head(b)), signed(g, signers, HEAD, about(head(b))))


def untied(net):
    w, new, _, g, signers = handing(net, True)
    assert ends(w)
    return dealt(w, g, signers, head(w.path[-1]), strangers(net))


def false_parent(net):
    w = members(net, make=GroupNode)
    g, signers = keyed(w, w.n.values())
    h, c = head(w.grow() and w.grow()), KeyClient(net, g)
    assert c.take(header=h, context=HEAD, message=about(h), sig=signed(g, signers, HEAD, about(h)))
    x = head(w.block(w.genesis, payload=("false",)))
    return bool(c.older(header=x)) and off(w, x)


def skipped_turn(read):
    """The late leak of misled, on strict nodes that lag. They take the skipped turn on its finalization, and the request names this turn. With no read the finalization lacks a vote."""
    def play(net):
        w, new, nxt, g, signers = handing(net, True)
        p, proof = sibling(w, nxt, read)
        [x.accept(dom=p["dom"], block=p, proof=proof) for x in new]
        return taken(w, g, head(p), HEAD, about(head(p)), signed(g, signers, HEAD, about(head(p))))
    return play


def false_list(w, K, erased, up):
    """The keys of the first committee that were not erased are read, and the known keys attest a turn above up that names strangers. With one erasure the first term is neither Few nor Settled."""
    w.net.tell(*(w.n[n].keys["run"] for n in (A, B, C) if n not in erased))
    z = w.block(up, nxt=strangers(w.net))
    return z, w.att(K, head(z), []) or w.att(K, head(z), [], 2)


def false_term(*erased):
    """The named members pass the first turn and erase their keys. Strict nodes of the holders lag, and the request names a header that the strangers finalize above the false turn."""
    def play(net):
        w, new, _, g, signers = handing(net, True)
        K = w.K
        assert w.grow(take=[A, B, C]) and w.turn(enter=erased)
        z, lst = false_list(w, K, erased, w.path[-2])
        b = w.block(z)
        proof = ("fin", 1, 0, w.gather(z["next"], b["dom"], vote(2, 1, 1, 0, digest(head(b))), [], None))
        [(x.accept(dom=z["dom"], block=z, proof=("att", lst)), x.enter(header=head(z), K=z["next"], lst=lst), x.accept(dom=b["dom"], block=b, proof=proof)) for x in new]
        return taken(w, g, head(b), HEAD, about(head(b)), signed(g, signers, HEAD, about(head(b))))
    return play


def false_turn(*erased):
    """The third committee makes the key at height 7, so the first term lies below the height in the description. The strict node of one holder walks from genesis on an empty store, through two false turns."""
    def play(net):
        w = members(net, make=GroupNode, R=0)
        K = w.K
        assert hand(w, 4) and w.grow() and w.turn(enter=[*erased, "v05", "v06", "v07"])
        up, new = w.path[-2], hand(w, 8)
        assert ends(w)
        g, (x, *_) = keyed(w, new)
        z, lst = false_list(w, K, erased, up)
        y = w.block(w.block(w.block(w.block(z))), nxt=strangers(net))
        assert z["height"] < x.since == y["height"]
        x.node.lose(), x.node.launch(w.genesis, 0)
        x.node.enter(header=head(z), K=z["next"], lst=lst), x.node.enter(header=head(y), K=y["next"], lst=w.att(z["next"], head(y), []))
        return dealt(w, g, [x], head(y), y["next"])
    return play


def left_unseen(fall, seen=False):
    """A committee above the stored height has left, and the nodes of the holders have not seen it leave, or they have. One more of its machines falls."""
    def play(net):
        w, new, _, g, signers = handing(net, True)
        assert ends(w) and hand(w, 8) and ends(w)
        turn, K = head(w.path[-1]), w.K
        rest = [x.name for x in hand(w, 12) + new * seen] + [n for n, _ in K]
        assert w.grow() and w.grow(take=rest) and w.turn(enter=rest)
        if fall:
            falls(w, "v09")
        return dealt(w, g, signers, turn, K)
    return play


def calm_seeds(N, bad):
    def run(net):
        w, (c, d) = seeded(net, N, bad, rows=3)
        ok = []
        for i in range(4):      # the fourth view lies past the last row
            b = w.grow(w.posts() if i == 0 else (), w.naming(w.root) if i == 2 else ())
            proof = w.n[w.good()[0]].collect(epoch=1, view=w.v, pview=w.v - 1, payload=digest(head(b)), votes=w.votes)
            ok.append(c.read(header=head(b), proof=proof) and c.seeds[1, w.v] == (w.varve.true(w.root, 1, w.v) if i < 3 else None))
        ok, x = all(ok) and w.turn() and follow(w, c, d), w.n[w.good()[0]]
        x.launch(w.path[-1], w.R)      # a start at the turn, with the blocks below it and the table
        x.below(block=w.path[-2]), x.fetch(table=w.table)
        return ok and w.term() and follow(w, c, d) and not net.refused
    return run


def anew(net):
    """A chain with signed seeds that starts anew at a turn, names a table and uses it."""
    v, table = Varve(net), net.rng.bytes(32)
    w = SeedRelaunch(net, 4, (1,), SeedNode, varve=v, start=L - 1)
    c = walkers(w, SeedWalker)[0]
    [x.fetch(table=table) for x in w.n.values()]
    ok = w.grow(w.posts()) and w.grow() and w.grow((), w.naming(H("root", table))) and ends(w) and follow(w, c)
    b = ok and w.grow()
    return b and c.read(header=head(b), proof=w.fins[digest(head(b))]) and c.seeds[2, 1] == v.true(H("root", table), 2, 1) and not net.refused


def calm_keys(N, bad):
    """Forced turns, a change with a newcomer, items, another protocol, a restart on a backup, older headers and a double voter."""
    def run(net):
        w = members(net, N, bad)
        (c, d), first = walkers(w, lasting=True), [x.keys["run"] for x in w.n.values() if not x.corrupt]
        ok = w.term() and follow(w, c, d) and all(k not in x.secrets() for k in first for x in w.n.values()) and not any(x.kept for x in w.made.values())
        new, good = w.join(Member(net, "v99")), w.good()
        new.enter(header=head(w.path[-1]), K=w.K, lst=w.atts[w.dom])
        [x.app.update({("roots", 3): b"r" * 48}) for x in w.n.values()]
        lst = w.gather(w.K, w.dom, item_body(d, "roots", 3, b"r" * 48), good, lambda x: x.item(purpose="roots", height=3))
        ok = ok and d.item(dom=w.dom, height=3, value=b"r" * 48, lst=lst) and verify(net, dict(w.K)[good[0]], b"hello", w.n[good[0]].other(message=b"hello"), b"service")
        ok = ok and change(w, [(n, None) for n, _ in w.K[1:]] + [(new.name, new.offer())], [new.confirm(dom=w.dom)], w.posts()) and ends(w) and follow(w, c, d) and new.name in w.good()
        host, b = Host(net, w.n[w.good()[0]]), w.grow()
        ok = ok and c.take(header=head(b), proof=w.fins[digest(head(b))]) and all(c.older(header=head(x)) for x in w.path[-2::-1])
        ok = ok and host.node.engine(header=head(b))
        host.backup(), host.restore()
        x, rest = host.node, [n for n in w.good() if n != host.node.name]
        ok = ok and change(w, [(n, x.offer() if n == x.name else None) for n, _ in w.K], [x.confirm(dom=w.dom)], w.posts(rest)) and ends(w) and follow(w, c, d) and x.post()
        for i, (n, pk) in enumerate(w.K):
            if n not in w.good():
                two = [x + (forge(net, pk, message(w.dom, i, vote(*x))),) for x in ((0, 3, 5, 0, b"p" * 48, b""), (0, 3, 5, 0, b"q" * 48, b""))]
                ok = ok and c.accuse(dom=w.dom, index=i, a=two[0], b=two[1]) == n
        return ok and all(n.endswith(x.name) and why == "base" for n, _, why in net.refused) and not w.forked(c.took, d.took, map(head, w.path))      # with no key the restored node casts no vote
    return run


def calm_group(late):
    """Headers in three terms, a run that starts before its header is final, a move, a restart, a walk and a message of another kind."""
    def run(net):
        w, new, nxt, g, signers = handing(net, True, late)
        c, ok = KeyClient(net, g), True
        ask = lambda h, r, **k: c.take(header=h, context=HEAD, message=about(h), sig=signed(g, signers, HEAD, about(h), r, **k))
        ok = ask(head(w.path[-1]), 1) and ends(w) and ask(head(w.path[-1]), 2, path="dispute")
        new = hand(w, 8)
        ok = ok and ends(w) and moved(w, signers, head(w.path[-1]), w.K) and not g.fallen()
        signers = [Signer(x, w.z, late, w.path[-1]["height"]) for x in new]
        g.coms, signers, new = [{x.name: x.share for x in signers}], signers[1:], new[1:]
        ok = ok and moved(w, signers, head(w.path[-1]), w.K)      # a refresh in the same committee
        new[0].restart(), new[1].lose(), new[1].walk(w.path[-1], new[2])      # the node that walks has erased its running key, and casts no vote
        h = head(w.block(w.path[-1]))
        early = late and all(x.start(run=3, context=HEAD, message=about(h)) for x in signers) and not any(x.release(run=3, path="plain") for x in signers)
        net.refused[:] = [x for x in net.refused if x[1:] != ("release", "the header is held")]      # the run stays open
        ok = ok and head(w.grow(who=[new[0].name, new[2].name])) == h and ask(h, 3, start=None if early else {}) and all(c.older(header=head(x)) for x in w.path[-2::-1])
        return ok and signed(g, signers, HEAD, b"a key file", 4) and not g.fallen() and not net.refused and not any(off(w, x) for x in c.took)
    return run


def left_holders(*holders, bar=1):
    """The voters leave at the turn, and only the named nodes hold the table, which only its signers owe. It wins if fewer than bar honest members vote in the next epoch."""
    def play(net):
        v = Varve(net)
        w, table = SeedRelaunch(net, 4, (0,), SeedNode, varve=v, start=L - 1, R=0), net.rng.bytes(32)
        new = [w.join(SeedNode(net, "v%02d" % i, varve=v, start=L - 1, corrupt=i == 4)) for i in range(4, 8)]
        keys = [known(net)] + [x.offer() for x in new[1:]]
        assert change(w, [(x.name, k) for x, k in zip(new, keys)], [x.confirm(dom=w.dom) for x in new[1:]])
        [w.n[n].fetch(table=table) for n in holders]
        return bool(w.grow((), w.naming(H("root", table)))) and ends(w) and w.voters() < bar
    return play


SEED, FORK, NAMED, ITEM, OFF = "a client took a false seed", "two clients forked", "an honest member was named", "a reader took a false item", "a client took a header off the chain"
NO_SEED, NO_VOTE, TURNS, UNVOTED = "a client filed no seed for a view with a row", "no vote in the next epoch", "two clients entered two turns", "a client took a header that nobody finalized"
NONE_LEFT, GONE = "a turn passed, and fewer than f + 1 old keys ended", "the group key fell, and " + OFF
WAIT, TWO = "it waits for the table, no vote is taken untested, zeros only with no row", "no kind two is signed, kind two is refused"
TABLE = (      # rules that are dropped, words, what follows, plays; the rows follow the order of Table D
    ("eleven in the journal", "A kind 11 in the journal", FORK, [skipped("journal")]),
    (TWO + ", kind two in the journal", "A kind 2 at signer and reader, by a call past the journal", FORK, [skipped("plain")]),
    (TWO, "A kind 2 at signer and reader, by a call through the journal", NO_SEED, [unseeded]),
    ("the seed is formed", "A the seed is formed", SEED, [false_seed("copy")]),
    ("the seed of this view", "A the seed of this view", SEED, [false_seed("older")]),
    ("one seed in a list", "A one seed in a list", SEED, [false_seed("mixed")]),
    ("zeros are no seed", "A zeros are no seed", "a client took zeros as a seed", [zeros]),
    ("the plan comes from the start", "A the plan comes from the start", NO_SEED, [no_rows]),
    ("it holds the epoch before", "A it holds the blocks below its turn, after two signers have lost chain store and table", NO_SEED, [walked]),
    (WAIT, "A it waits for the table, tests the field of each vote and signs zeros only with no row, after the same loss", NO_SEED, [no_table((A, B))]),
    (WAIT, "A the same three, after a loss at one signer, beside a member that never had the table", NO_SEED, [no_table((A,), (C,))]),
    ("filed under the view", "A a seed is filed under its view", "two clients held two seeds under one name", [last_twice]),
    ("the root is signed", "A signatures on a root, while only signers serve the table", NO_VOTE, [left_holders(A, B, C)]),
    ("the root is signed, the voter holds the table", "A signatures and table of a root", NO_VOTE, [junk_root()]),
    ("votes are filed under the seed", "A votes are filed under the seed", "an honest node made a list that fails", [spoilt]),
    ("widths", "A widths at the judge", NAMED, [judged("width")]),
    ("the conflict ignores seeds", "A the conflict ignores seeds", NAMED, [judged("seeds")]),
    ("eleven at the judge", "A kind 11 at the judge", "a double voter went free", [judged("free")]),
    ("the installer keeps no copy", "B the installer keeps no copy", TURNS, [copied("installer")]),
    ("services erase", "B Settle erases at services", TURNS, [copied("service")]),
    ("a restart erases at services", "B a restart erases at services, which took the key first", TURNS, [copied("restart")]),
    ("a restart erases at services, a service stores no key", "B a restart erases at services and a service stores no key", TURNS, [copied("stored")]),
    ("a service stores no key", "B a service stores no key, after a loss of the key store", TURNS, [copied("loss")]),
    ("no backup of keys", "B no backup of keys", TURNS, [restored]),
    ("first keys are fresh", "B first keys are fresh", NONE_LEFT, [parked(True)]),
    ("posts are fresh", "B posts are fresh", NONE_LEFT, [crossed_posts]),
    ("offers are fresh", "B offers are fresh", NONE_LEFT, [parked(False)]),
    ("offers are fresh, no running key elsewhere", "B offers are fresh and the test on running keys", NONE_LEFT + ", and more than f were seated again", [crossed_offers(False), crossed_offers(True)]),
    ("no running key elsewhere", "B the test on running keys", "a turn seated more than f old keys again", [renamed("own", True), renamed("copy", True)]),
    ("the owner confirms", "B the named party confirms", FORK, [seated("new"), replaced]),
    ("the domain of a word", "B the domain of a word is formed", FORK, [seated("ahead")]),
    ("a word of this term", "B the domain of a word is the running one", FORK, [seated("stale")]),
    ("not withdrawn", "B a withdrawn key is refused at the test", FORK, [seated("withdrawn")]),
    ("not withdrawn since", "B a withdrawn key is refused at the release", FORK, [seated("since")]),
    ("the tested domain", "B an approval leaves for the tested domain", FORK, [seated("split")]),
    ("a bound on the number", "B the bound on the number", "no later change and no turn", [high_number]),
    ("the engine attests final headers", "B the engine attests final headers", FORK, [engine]),
    ("the kind is formed", "B the kind is formed", FORK, [stray("body"), stray("post")]),
    ("the context is not empty", "B the context is not empty", FORK, [stray("empty")]),
    ("the context is fixed, the context is not empty", "B the context is fixed and not empty", FORK, [stray("context")]),
    ("no framed message", "B no framed message", FORK, [stray("framed")]),
    ("no mu", "B no mu", FORK, [stray("mu")]),
    ("the purpose is hashed", "B the purpose is hashed", ITEM, [false_item("purpose")]),
    ("the purpose has a fixed width", "B the purpose has a fixed width", ITEM, [false_item("width")]),
    ("the reader's term", "B the term of a reader", ITEM, [false_item("term")]),
    ("a count above f", "B a count above f", ITEM, [false_item("few")]),
    ("T for a term that it left", "B T for a term that it has left", ITEM, [false_item("left")]),
    ("T against leaks", "B T against leaks", ITEM, [false_item("late")]),
    ("parent digest", "B parent digests", UNVOTED, [older(False)]),
    ("none below the first turn", "B none below the first turn", UNVOTED, [older(True)]),
    ("the judge's term", "B the term of a judge", NAMED, [framed_member("term")]),
    ("reports are checked", "B reports are checked", NAMED, [framed_member("report")]),
    ("evidence in time", "B evidence in time", NAMED, [framed_member("late")]),
    ("keys apart", "C keys apart", OFF, [tied]),
    ("the genesis in an answer", "C the genesis in an answer", OFF, [second_launch]),
    ("the digest is formed", "C the digest is formed", OFF, [forged("digest")]),
    ("the header is held", "C the header is held", OFF, [forged("early"), forged("late")]),
    ("a test at each release", "C a test at each release", OFF, [forged("dispute")]),
    ("the pair of the run", "C the pair of the run", OFF, [forged("pair")]),
    ("a name starts once, the signed pair, the pair of the run", "C a name starts once, the digest of the signed pair and the pair of the run, after a restart", OFF, [name_twice(True)]),
    ("names outlast a restart, the signed pair, the pair of the run", "C names outlast a restart, and the same two", OFF, [name_twice(True)]),
    ("a run has a command", "C a run has a command", OFF, [forged("command")]),
    ("its own node", "C its own node", OFF, [forged("answer")]),
    ("one function", "C one function", OFF, [forged("label"), forged("context")]),
    ("the client forms the digest", "C the client forms the digest", OFF, [forged("copy")]),
    ("parent digest at the key", "C parent digests", OFF, [false_parent]),
    ("held in an entered term", "C held in an entered term", OFF, [misled("final")]),
    ("a mark needs an entered term", "C a mark needs an entered term", OFF, [misled("attested")]),
    ("a mark needs T", "C a mark needs T attestations", OFF, [lured("mark"), lured("move")]),
    ("a start gives no mark", "C a start gives no mark", OFF, [misled("restart")]),
    ("the first turn is marked", "C the first turn is marked", OFF, [misled("walk")]),
    ("marked on this launch", "C the first turn is marked on this launch", OFF, [other_walk]),
    ("a move follows a marked turn", "C a move follows a marked turn", GONE, [lured("move")]),
    ("the committee of the turn", "C the committee hashes to the turn", GONE, [untied]),
    ("genesis at a move", "C genesis at a move", GONE, [other_launch]),
    ("a move goes up", "C a move goes up, after a machine that has left falls", GONE, [back(x) for x in ("lag", "backup", "empty")]),
    ("a move goes up, the newest turn", "C a move goes up and the newest turn, after such a fall, at holders that have seen the turn", GONE, [back("seen")]),
    ("the height of the description", "C the height comes from the description, after such a fall", GONE, [lagging_maker(True)]),
    ("the newest turn", "C the newest turn, after a fall in a committee above the stored height, which the premise on committees bars", GONE, [left_unseen(True, True)]),
)
IDLE = (      # rules that are dropped, words, moves that fail even so
    ("no kind two is signed, kind two in the journal", "kind 2 at the signer alone, past the journal", [skipped("plain"), unseeded]),
    ("kind two is refused, kind two in the journal", "kind 2 at the reader alone", [skipped("plain"), unseeded]),
    (TWO, "kind 2 at signer and reader through the journal, for a fork", [skipped("plain"), skipped("first")]),
    ("the voter holds the table", "the table of a root alone, while signers serve it, where fewer than T honest voters is a win", [junk_root(bar=3), junk_root(A, bar=3), junk_root(A, B, bar=3), left_holders(A, B, C, bar=3), left_holders("v05", "v06", bar=3)]),
    ("it waits for the table", "the wait for the table alone", [no_table((A, B)), no_table((A,), (C,))]),
    (WAIT, "the wait for the table and the two rules beside it, while no signer has lost its table", [no_table((), (C,))]),
    ("no running key elsewhere", "the test on running keys alone, for old keys of honest members that outlast the turn", [crossed_offers(False), crossed_offers(True), renamed("own"), renamed("other"), renamed("copy")]),
    ("the context is fixed", "the fixed context alone, where the caller names the empty string", [stray("context")]),
    ("a name starts once", "a name starts once, alone", [name_twice(False), name_twice(True)]),
    ("names outlast a restart", "names outlast a restart, alone", [name_twice(True)]),
    ("the signed pair", "the digest of the signed pair alone", [name_twice(False), name_twice(True)]),
    ("a name starts once, the signed pair", "a name starts once and the digest of the signed pair", [name_twice(False), name_twice(True)]),
    ("names outlast a restart, the signed pair", "names outlast a restart and the digest of the signed pair", [name_twice(True)]),
    ("the newest turn", "the newest turn, under the premise on committees", [back("seen"), passed_over]),
    ("a move goes up", "a move goes up, while no further machine falls", [back(x, False) for x in ("lag", "backup", "empty")]),
    ("the height of the description", "the height of the description, while no further machine falls", [lagging_maker(False)]),
)
LIMITS = (      # words, a move that works under all rules, words, the same move inside the premise that it breaks
    ("A both honest signers of a root lose the table: " + NO_VOTE, lost_table(A, B), "when one of them keeps it", lost_table(A)),
    ("B a break-in at one newcomer, whose withdrawal reaches one operator of three: " + FORK, one_break_in("before", C), "if it reaches two", one_break_in("before", B, C)),
    ("B a break-in at one newcomer after the approvals have left: " + FORK, one_break_in("after", A, B, C), "if it comes before they leave", one_break_in("between", A, B, C)),
    ("B a late key, within the bound on age: " + NAMED, framed_member("soon"), "past the bound", framed_member("late")),
    ("C a late leak, at nodes that lag: a client took the skipped turn on a group signature", skipped_turn(True), "with no key read", skipped_turn(False)),
    ("C a late leak, at nodes of the game that lag: a client took a turn that f + 1 known keys attest", lured("itself"), "with no key read", lured("itself", False)),
    ("C a term that is neither Few nor Settled: a client took a header above a false turn on a group signature", false_term(A), "in a Settled term", false_term(A, B)),
    ("C such a term below the height of the description: a false turn was marked, " + GONE, false_turn(A), "in a Settled term", false_turn(A, B)),
    ("C a committee above this height has left unseen, and one more of its machines falls: " + GONE, left_unseen(True), "with no fall", left_unseen(False)),
)

good = []
def check_(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    runs = [f(N, bad) for f in (calm_seeds, calm_keys) for N, bad in ((4, ()), (4, (2,)), (7, (1, 4)), (10, (2, 5, 8)))] + [anew, calm_group(False), calm_group(True)]
    controls(check_, [(r, "%s: %s" % (t, x), p) for r, t, x, p in TABLE], IDLE, runs)
    kept = [(r.split(", "), {x for _, _, x in n.refused}) for r, _, _, ps in TABLE for i, p in enumerate(ps) for n in [Net(i)] for _ in [p(n)]]
    gone = [bool(p(Net(i, r.split(", ")))) for r, _, _, ps in TABLE for i, p in enumerate(ps)]
    check_("each play worked with the rule of its row dropped: %d of %d" % (sum(gone), len(gone)), all(gone))
    short = [not p(Net(i, set(g) - {x})) for r, _, _, ps in TABLE for g in [r.split(", ")] if len(g) > 1 for i, p in enumerate(ps) for x in g]
    check_("a play on several rules failed while any one of them stood: %d of %d runs" % (sum(short), len(short)), all(short))
    for text, play, but, control in LIMITS:
        out = bool(play(Net(0))), bool(control(Net(0)))
        check_("limit, under all rules: %s: %d of 1, and %d %s" % (text, out[0], out[1], but), out == (True, False))
    print("under all rules the rule of the row refused in %d plays, and some test in %d" % (sum(bool(set(r) & x) for r, x in kept), sum(bool(x) for _, x in kept)))
    print("%d plays in %d rows that work, on %d rules, and %d idle rows" % (len(gone), len(TABLE), len({x for r in TABLE for x in r[0].split(", ")}), len(IDLE)))
    sys.exit(0 if all(good) else 1)
