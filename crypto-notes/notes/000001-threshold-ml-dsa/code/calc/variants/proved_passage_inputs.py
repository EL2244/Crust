"""Proved lists (proofs/simplex-lists.md, section 10): parties that take messages, at small size, and the plays of Table F on rules of Table E and on the row of Table B on older headers.

Run:  python3 proved_passage_inputs.py   (a few seconds)

The parties are in _proved_passage.py, on the chain of _lists_chain.py, with epochs of four heights. Steps, tests and stores are played as code, and signatures, hashes, Register and both aggregates are ideal.
A play has four validators with one cheater, and the plays on evidence have two. In a late play two members have erased their keys of a term, and then one more key of this term is read.
The adversary is the network, each leader and the launcher. It signs only under keys that it drew or read, and it can restart a client. The lines marked "limit" play moves that work under all rules.
"""
import sys

from _proved_passage import *


def strangers(net):
    out = []
    for i in range(4):
        sk, pk = net.pair("sig")
        net.tell(sk)
        out.append(("x%d" % i, pk))
    return tuple(out)


def false(w, dom, n, **more): return w.block(w.genesis, payload=("false",), height=n, dom=dom, **more)
def fresh(net, n=48): return net.rng.bytes(n)


def on_few(w, c, K, dom, n, lists=False, **more):
    """A false header of the term dom on f + 1 attestations under known keys."""
    h = head(false(w, dom, n, **more))
    lst = w.known(K, dom, attest(h), faults(K) + 1)
    return bool(c.list_step(header=h, proof=("att", lst)) if lists else c.take(header=h, proof=("att", len(lst), claim_on(w.net, K, dom, attest(h), lst)))) and w.off(h)


def false_turn(how):
    """A turn with the label of zeros that names strangers."""
    def play(net):
        w, S = Labelled(net), strangers(net)
        c, K, dom, more = w.client(), w.K, w.dom, {}
        if how == "late":
            w.epoch(short=True, late=True)
        b = false(w, fresh(net) if how == "domain" else dom, L - 1, nxt=S, label=ZEROS)
        h = head(b)
        if how == "domain":
            claim = claim_on(net, K, dom, attest(h), w.gather(K, dom, attest(h), w.good(), lambda x: x.abroad(header=h)))
        elif how == "late":
            claim = claim_on(net, K, dom, attest(h), w.known(K, dom, attest(h), 2))
        elif how == "description":
            claim, more = claim_on(net, S, dom, attest(h), w.known(S, dom, attest(h), 3)), dict(description=net.register(S)[1])
        else:
            claim = u(4, 2) + bitmap(4, [0, 1, 2]) + fresh(net)
        return bool(c.passage(header=h, label=ZEROS, rest=rest(b), claim=claim, K=S, **more)) and w.off(h)
    return play


def moved(zeros):
    """A true turn with a label, at which the server moves the client to lists."""
    def play(net):
        w = Labelled(net)
        c, t = w.client(), w.epoch()
        return bool(w.across(c, t, **(dict(label=ZEROS) if zeros else {}))) and t[0]["label"] != ZEROS and c.d["proofs"] is None
    return play


def length(back):
    """The message of a passage or a return names another L, and then a true finalization comes."""
    def play(net):
        if back:
            w, c, t = walk(net)
            assert c.back(turn=head(t), opening=w.opening(t), length=2)
        else:
            w = Labelled(net)
            c = w.client()
            assert w.across(c, w.epoch(short=True), length=2)
        b = w.grow()
        return not (c.take(header=head(b), proof=w.fin_claim(w.K, b)) if back else c.list_step(header=head(b), proof=w.fins[digest(head(b))]))
    return play


def stuck(at):
    """A message that is refused, and then the true one."""
    def play(net):
        w = Labelled(net)
        c, t = w.client(), w.epoch(short=True)
        if at == "passage":
            assert not w.across(c, t, K=strangers(net))
            return not w.across(c, t)
        assert w.across(c, t)
        b, _, lst = w.epoch()
        assert c.list_turn(header=head(b), lst=lst, K=b["next"]) and not c.back(turn=head(b), opening=(b["label"], fresh(net), w.opening(b)[2]))
        x = w.grow()
        return not c.list_step(header=head(x), proof=w.fins[digest(head(x))])
    return play


def left(how):
    """Late. After the passage the server feeds the term that the client has left."""
    def play(net):
        w = Labelled(net)
        c, dom = w.client(), w.dom
        t = w.epoch(short=True, late=True)
        assert w.across(c, t)
        if how == "crash":
            c.restart()
        return on_few(w, c, t[1], dom, 2)
    return play


def forgot(lists, turn):
    """A crash right after a turn (late) or a step, on lists or on proofs."""
    def play(net):
        w = Labelled(net)
        c, dom = Both(net, "client", w.z, K=w.K) if lists else w.client(), w.dom
        if turn:
            b, K, lst = w.epoch(late=True)
            assert c.list_turn(header=head(b), lst=lst, K=b["next"]) if lists else c.turn(header=head(b), claim=claim_on(net, K, dom, attest(head(b)), lst), opening=w.opening(b))
            c.restart()
            return on_few(w, c, K, dom, 2, lists)
        take = lambda x: c.list_step(header=head(x), proof=w.fins[digest(head(x))]) if lists else c.take(header=head(x), proof=w.fin_claim(w.K, x))
        one, two = w.grow(), w.grow()
        assert take(two)
        c.restart()
        return bool(take(one)) and height(c.out[-1]) < height(c.out[-2])
    return play


def walk(net, world=Labelled):
    """A passage at the first turn, and a Turn on lists at the second."""
    w = world(net)
    c = w.client()
    assert w.across(c, w.epoch(short=True))
    b, _, lst = w.epoch()
    assert c.list_turn(header=head(b), lst=lst, K=b["next"])
    return w, c, b


def old_turn(net):
    w, c, b = walk(net)
    x, K, lst = w.epoch(late=True)
    assert c.list_turn(header=head(x), lst=lst, K=x["next"])
    return bool(c.back(turn=head(b), opening=w.opening(b))) and on_few(w, c, K, digest(head(b)), x["height"] + 1)


def both_live(crash):
    def play(net):
        w, c, b = walk(net)
        assert c.back(turn=head(b), opening=w.opening(b))
        if crash:
            c.restart()
        x, K, lst = w.epoch(late=True)
        assert c.turn(header=head(x), claim=claim_on(net, K, x["dom"], attest(head(x)), lst), opening=w.opening(x)) or c.list_turn(header=head(x), lst=lst, K=x["next"])
        return on_few(w, c, K, x["dom"], x["height"] + 1, lists=True)
    return play


def lower(net):
    w, c, b = walk(net)
    one, two = w.grow(), w.grow()
    assert c.list_step(header=head(two), proof=w.fins[digest(head(two))]) and c.back(turn=head(b), opening=w.opening(b))
    return bool(c.take(header=head(one), proof=w.fin_claim(w.K, one))) and height(c.out[-1]) < height(c.out[-2])


def under(w, c, S, dom, n):
    """A false header on finalize votes of the strangers."""
    h = head(false(w, dom, n))
    bod = vote(2, n // L, 1, 0, digest(h))
    return bool(c.take(header=h, proof=("fin", 1, 0, claim_on(w.net, S, dom, bod, w.known(S, dom, bod, 3))))) and w.off(h)


def false_genesis(how):
    """The launcher lists honest keys and writes the label of its own, so no node starts. A client starts on lists, or on proofs with the label that it forms from K or that a false source gives."""
    def play(net):
        S = strangers(net)
        label, text = net.register(S)
        w = Labelled(net, lie=label)
        opening = label, rest(w.genesis), text
        assert not any(x.d for x in w.n.values())
        c = Both(net, "client", w.z, K=w.K) if how == "lists" else Both(net, "client", w.z, opening, label=label if how == "source" else net.register(w.K)[0])
        return bool(how != "lists" or c.back(turn=w.z, opening=opening)) and under(w, c, S, w.dom, 2)
    return play


def false_launch(net):
    """A launch at a turn, with the label of strangers. The nodes that start vote on the next block."""
    w = Above(net, lie=net.register(strangers(net))[0])
    started = [n for n in (A, B, C) if w.n[n].d]
    b = w.grow(who=started, take=started)
    return bool(b) and all(w.n[n].top() == head(b) for n in started) and w.genesis["label"] != net.register(w.K)[0]


def unread(true):
    """On a chain whose nodes test no label, a turn carries that of strangers. A node is sent a claim on the next height, and prunes at the end of the epoch.
    With the true claim the play works if the node then holds no list, and a client that starts at the turn takes the claim neither under the label of the turn nor under the true one.
    With a claim of the strangers, sent with their description, it works if the node holds neither a list nor a claim that passes under the keys of the committee."""
    def play(net):
        w, S = Labelled(net), strangers(net)
        for x in w.n.values():
            x.lax = True
        label, text = net.register(S)
        z, x = w.epoch(lie=label)[0], w.n[A]
        b = w.grow()
        assert w.grow() and w.grow() and w.grow()
        h, p = head(b), w.fin_claim(w.K, b)
        bod = said(h, p)
        x.store(header=h, proof=p) if true else x.store(header=h, proof=p[:3] + (claim_on(net, S, w.dom, bod, w.known(S, w.dom, bod, 3)),), description=text)
        x.prune()
        lst, kept = x.serve(digest=digest(h), kind="fin")
        if not true:
            return not lst and not check_claim(net, net.register(w.K)[1], w.dom, bod, quorum(w.K), kept[-1])
        readers = [Both(net, "client", head(z), (l, rest(z), d), label=l) for l, d in ((label, text), net.register(w.K))]
        return not lst and not any(c.take(header=h, proof=kept) for c in readers)
    return play


def false_label(word):
    """A leader writes the label of strangers into a turn. With no word on rule 1, the chain is one whose nodes test no label."""
    def play(net):
        w, S = Labelled(net), strangers(net)
        c, (label, text) = Both(net, "client", w.z, K=w.K, word=word), net.register(S)
        for x in w.n.values():
            x.lax = not word
        t = w.epoch(lie=label)
        if not t:
            return False
        b, _, lst = t
        assert c.list_turn(header=head(b), lst=lst, K=b["next"])
        return bool(c.back(turn=head(b), opening=(label, rest(b), text))) and under(w, c, S, digest(head(b)), b["height"] + 1)
    return play


def again(gain):
    """The first turn comes again, as the parent of the first block above it, and then the header that it names as its parent."""
    def play(net):
        w = Above(net)
        c, b = Both(net, "client", w.z, K=w.K), w.grow()
        assert c.list_step(header=head(b), proof=w.fins[digest(head(b))])
        twice = c.older(header=w.z)
        return bool(c.older(header=w.below)) and w.off(w.below) if gain else bool(twice)
    return play


def below(back):
    def play(net):
        if back:      # a start on lists
            w = Above(net)
            c = Both(net, "client", w.z, K=w.K)
            b, _, lst = w.epoch()
            assert c.list_turn(header=head(b), lst=lst, K=b["next"]) and c.back(turn=head(b), opening=w.opening(b))
        else:
            w = Above(net)
            c = w.client()
            assert w.across(c, w.epoch(short=True))
        return bool(c.older(header=w.below)) and w.off(w.below)
    return play


def keyed(how):
    def play(net):
        w = Labelled(net)
        c, K, dom, true = Keyed(net, "client", w.z, w.K), w.K, w.dom, w.grow()
        h = head(false(w, dom, 1))
        bod, view, more = vote(2, 0, 1, 0, digest(h)), 1, {}
        own = w.known(K, dom, bod, 1)
        if how == "keys":
            S = strangers(net)
            claim, more = any_on(net, S, dom, bod, w.known(S, dom, bod, 3)), dict(keys=[pk for _, pk in S])
        elif how == "body":
            p = w.fins[digest(head(true))]
            claim, more = any_on(net, K, dom, said(head(true), p), p[3]), dict(body=said(head(true), p))
        elif how == "context":
            lst = [(0, forge(net, K[0][1], message(dom, 0, bod), b"other"))] + [w.n[n].other(message=message(dom, j, bod)) for j, n in ((1, A), (2, B))]
            claim, more = any_on(net, K, dom, bod, lst, ctx=b"other"), dict(context=b"other")
        else:
            claim = any_on(net, K, dom, bod, own, **dict(N=dict(N=1), padding=dict(marks=[0, 4, 5]), repeats=dict(marks=[0, 1, 2])).get(how, {}))
            more = dict(who=[0, 0, 0]) if how == "repeats" else {}
        return bool(c.take(header=h, proof=("fin", view, 0, claim), **more)) and w.off(h)
    return play


def lost(how):
    """A node is offered a claim for height 1, or none, and prunes at the end of the epoch. The play works if it then holds neither a list nor a claim that a client takes."""
    def play(net):
        w = Labelled(net)
        b, x, K = w.grow(), w.n[A], w.K
        assert w.grow() and w.grow()
        h, p = head(b), w.fins[digest(head(b))]
        bod, more = said(h, p), {}
        if how == "description":
            S = strangers(net)
            claim, more = claim_on(net, S, w.dom, bod, w.known(S, w.dom, bod, 3)), dict(description=net.register(S)[1])
        else:
            claim = dict(junk=u(4, 2) + bitmap(4, [0, 1, 2]) + fresh(net), one=claim_on(net, K, w.dom, bod, p[3][:1]), none=None)[how]
        claim and x.store(header=h, proof=p[:3] + (claim,), **more)
        x.prune()
        lst, kept = x.serve(digest=digest(h), kind="fin")
        return not lst and not (kept and w.client().take(header=h, proof=kept))
    return play


def served(w, who, h, *kinds): return [x for n in who for kind in kinds for x in w.n[n].serve(digest=digest(h), kind=kind)[:1] if x]
def resent(w, who): return [x for n in who for x in [w.n[n].resend()] if x]


def dropped(node):
    """Two turns pass. The cheater sends true claims on the first to the nodes that have passed it, and falls silent. C has missed both turns, and tries all that A and B serve or send again.
    Or all three have passed them, and a client on lists tries what they serve. The keys of the first term that these nodes held are erased."""
    def play(net):
        w = Labelled(net)
        K, c, who = w.K, Client(net, "client", w.z, w.K), [A, B] if node else [A, B, C]
        assert w.grow(w.posts()) and w.grow()
        b = w.grow(take=who)
        h, lst = head(b), w.turn(who=who, enter=who)
        assert w.grow(w.posts(who), who=who, take=who) and all(w.grow(who=who, take=who) for _ in range(L - 1)) and w.turn(who=who, enter=who)
        claims = ("att", claim_on(net, K, b["dom"], attest(h), lst)), w.fin_claim(K, b)
        assert all(w.n[n].store(header=h, proof=x) and w.n[n].prune() for n in who for x in claims)
        got = served(w, who, h, "fin", "att")
        if not node:
            return not any(c.turn(header=h, proof=x, K=b["next"]) for x in got)
        [w.n[C].accept(dom=b["dom"], block=b, proof=x) for x in got + [x for x in resent(w, who) if x[0] == "fin"]]
        return not any(w.n[C].enter(header=h, K=b["next"], lst=x[1]) for x in got if x[0] == "att")
    return play


def cut_off(node):
    """Height 1 is final, and the cheater sends the true claim to the nodes that hold it and falls silent. C has missed it, and tries what A and B serve or send again.
    On a notarization C casts its finalize vote, and A and B repeat theirs. Or all three hold the block, and a client on lists tries what they serve."""
    def play(net):
        w = Labelled(net)
        who = [A, B] if node else [A, B, C]
        b = w.grow(who=who, take=who)
        h = head(b)
        assert all(w.n[n].store(header=h, proof=w.fin_claim(w.K, b)) and w.n[n].prune() for n in who)
        got = served(w, who, h, "fin", "att")
        if not node:
            c = Both(net, "client", w.z, K=w.K)
            return not any(c.list_step(header=h, proof=x) for x in got)
        for x in resent(w, who):
            votes = lambda: tuple(w.n[n].finalize(dom=w.dom, epoch=0, view=x[1], pview=x[2], payload=digest(h), lst=x[3]) for n in (A, B, C))
            got.append(x if x[0] == "fin" else ("fin", x[1], x[2], votes()))
        return not any(w.n[C].accept(dom=w.dom, block=b, proof=x) for x in got)
    return play


def unnamed(acts=True, past=None):
    """Two cheaters of four fork the first view, lead B to the end of the epoch, or this many heights past a turn, and send it the true claim.
    The play works if honest nodes no longer hold both lists. The engine of B has left this view, and its record of it counts as pruned. acts says whether the chain acts on evidence."""
    def play(net):
        w = Labelled(net, bad=(0, 1))
        K, on = w.K, lambda *a: w.grow(*a, who=[B], take=[B])
        for x in w.n.values():
            x.evidence = acts
        q = w.grow(payload=("q",), who=[C], take=[C])
        w.path.pop()
        p = on(() if past is None else w.posts([B]))
        assert p and q and on() and on()
        assert past is None or w.turn(who=[B], enter=[B]) and all(on() for _ in range(past))
        one, two = w.fins[digest(head(p))], w.fins[digest(head(q))]
        assert one[1] == two[1] and len(dict(one[3]).keys() & dict(two[3]).keys()) == 2 and served(w, [B], head(p), "fin") == [one]
        assert w.n[B].store(header=head(p), proof=w.fin_claim(K, p)) and all(w.n[n].prune() for n in (B, C))
        return not (served(w, (B, C), head(p), "fin") and served(w, (B, C), head(q), "fin"))
    return play


def unproved(net):
    """The cheater is first in the order of provers for a turn, and sends junk to all."""
    w = Labelled(net, bad=(3,))
    c, (b, K, _) = w.client(), w.epoch()
    h, nodes = head(b), [x for x in w.n.values() if not x.corrupt]
    for x in nodes:
        x.store(header=h, proof=("att", u(4, 2) + bitmap(4, [0, 1, 2]) + fresh(net)))
    made = [y for m in range(len(K)) for x in nodes for y in [x.prove(digest=digest(h), kind="att", interval=m)] if y]
    return not any(c.turn(header=h, claim=y[-1], opening=w.opening(b)) for y in made)


def rival(net):
    """Late. At the last height p is notarized, A finalizes it, the view is skipped, and q is final."""
    w = Labelled(net)
    assert w.grow(w.posts()) and w.grow()
    up, K, dom = w.path[-1], w.K, w.dom
    nxt, shown = next_committee(w.n[A].newest(), 0, w.R), w.fins[digest(head(up))]
    p, q = w.block(up, nxt=nxt, payload=("p",)), w.block(up, nxt=nxt, payload=("q",))
    old = w.n[A].finalize(dom=dom, epoch=0, view=3, pview=2, payload=digest(head(p)), lst=w.notar(K, p, up, 3, 2, [A, B], shown=shown))
    proof = w.fin(K, q, 4, 2, w.notar(K, q, up, 4, 2, [A, B, C], skips=(w.nul(K, dom, 0, 3, [B, C]),), shown=shown), [A, B, C])
    assert all(w.n[n].accept(dom=dom, block=q, proof=proof) for n in (A, B, C))
    w.path.append(q)
    w.turn(enter=[A, B])
    net.tell(w.n[C].keys["run"])
    bod = vote(2, 0, 3, 2, digest(head(p)))
    claim = claim_on(net, K, dom, bod, w.gather(K, dom, bod, [A], lambda x: old))
    w.n[B].store(header=head(p), proof=("fin", 3, 2, claim))
    return bool(w.n[B].serve(digest=digest(head(p)), kind="fin")[1]) and w.off(head(p))


def standing(lists):
    """Late. The client still stands in the term. It takes a false step above the turn, refuses a false turn under the same keys, and takes the true turn."""
    def play(net):
        w, S = Labelled(net), strangers(net)
        c, dom = Both(net, "client", w.z, K=w.K) if lists else w.client(), w.dom
        b, K, lst = w.epoch(late=True)
        z = false(w, dom, L - 1, nxt=S)
        turn = lambda x, y: c.list_turn(header=head(x), lst=y, K=x["next"]) if lists else c.turn(header=head(x), claim=claim_on(net, K, dom, attest(head(x)), y), opening=w.opening(x))
        assert w.known(K, dom, attest(head(z)), 3) is None
        return on_few(w, c, K, dom, L + 1, lists) and not turn(z, w.known(K, dom, attest(head(z)), 2)) and bool(turn(b, lst))
    return play


def planted(lists):
    """Late. A forged step names as its parent a rival of the first block of the next term. The client takes the true turn and the true block, and then the rival as an older header."""
    def play(net):
        w = Labelled(net)
        c, dom = Both(net, "client", w.z, K=w.K) if lists else w.client(), w.dom
        b, K, lst = w.epoch(late=True)
        h, g = head(b), head(w.block(b, payload=("false",)))
        assert on_few(w, c, K, dom, 2, lists, parent=digest(g))
        assert c.list_turn(header=h, lst=lst, K=b["next"]) if lists else c.turn(header=h, claim=claim_on(net, K, dom, attest(h), lst), opening=w.opening(b))
        x = w.grow(who=[A, B], take=[A, B])
        assert c.list_step(header=head(x), proof=w.fins[digest(head(x))]) if lists else c.take(header=head(x), proof=w.fin_claim(w.K, x))
        return bool(c.older(header=g)) and w.off(g)
    return play


def from_above(net):
    """All honest nodes have passed a turn and dropped the lists below it. A client on lists gets no list and no attestations on these heights, and takes them from the turn by parent digests."""
    w = Labelled(net)
    c, (z, K, _), who = Both(net, "client", w.z, K=w.K), w.epoch(), (A, B, C)
    bs = w.path[1:-1]
    assert all(w.n[n].store(header=head(b), proof=w.fin_claim(K, b)) for n in who for b in bs) and all(w.n[n].prune() for n in who)
    none = not any(served(w, who, head(b), "fin", "att") or w.att(K, head(b), who, faults(K) + 1) for b in bs)
    return none and bool(c.list_turn(header=head(z), lst=served(w, who, head(z), "att")[0][1], K=z["next"])) and all(c.older(header=head(b)) for b in bs[::-1])


def unwritten(net):
    """A crash right after a return. The play gives True if the client stands on lists in the same term and takes the next header there."""
    w, c, b = walk(net)
    assert c.back(turn=head(b), opening=w.opening(b))
    c.restart()
    x = w.grow()
    return c.d["proofs"] is None and c.d["lists"]["dom"] == digest(head(b)) and bool(c.list_step(header=head(x), proof=w.fins[digest(head(x))]))


def calm(N, bad, world):
    """Five terms, of which the second and the fifth have the label of zeros. One client starts on proofs, one on lists, and one holds the keys. Clients on proofs read what nodes have proved and stored."""
    def run(net):
        w = world(net, N, bad)
        c, d, k, ok, turns = w.client(), Both(net, "lists first", w.z, K=w.K), Keyed(net, "keyed", w.z, w.K), True, []
        nodes = [x for x in w.n.values() if not x.corrupt]
        for x in nodes[::2]:
            x.evidence = True

        def stored(K, h, kind):
            m = min((j - height(h)) % N for j, (n, _) in enumerate(K) if not w.n[n].corrupt)
            made = w.n[K[(height(h) + m) % N][0]].prove(digest=digest(h), kind=kind, interval=m)
            assert m <= faults(K) and all(x.store(header=h, proof=made) for x in nodes)
            return nodes[-1].serve(digest=digest(h), kind=kind)[1]

        for short in (True, False, False, True):
            at = len(w.path)
            b, K, lst = w.epoch(short)
            named = net.register(K)[1]
            for x in w.path[at:-1]:
                h, p = head(x), w.fins[digest(head(x))]
                claim = named and stored(K, h, "fin")
                ok &= all(bool(y.take(header=h, proof=claim) if y.d["proofs"] else y.list_step(header=h, proof=p)) for y in (c, d))
                ok &= bool(k.take(header=h, proof=p[:3] + (any_on(net, K, x["dom"], said(h, p), p[3]),)))
            h = head(b)
            turns.append(b)
            claim = named and stored(K, h, "att")[-1]
            ok &= bool(k.turn(header=h, claim=any_on(net, K, b["dom"], attest(h), lst), K=b["next"])) and all(x.prune() for x in nodes)
            for y in (c, d):
                y.restart()
                if y.d["lists"]:
                    ok &= bool(y.list_turn(header=h, lst=lst, K=b["next"])) and bool(short or y.back(turn=h, opening=w.opening(b)))
                elif short:
                    ok &= bool(y.passage(header=h, label=ZEROS, rest=rest(b), claim=claim, K=b["next"]))
                else:
                    ok &= bool(y.turn(header=h, claim=claim, opening=w.opening(b)))
                y.restart()
        x = w.grow()
        few = w.att(w.K, head(x), w.good(), faults(w.K) + 1)
        ok &= all(bool(y.list_step(header=head(x), proof=("att", few))) for y in (c, d)) and bool(k.take(header=head(x), proof=("att", len(few), any_on(net, w.K, w.dom, attest(head(x)), few))))
        ok &= all(c.older(header=head(y)) for y in w.path[-2:0:-1])
        late, first = Client(net, "late", w.z, w.genesis["next"]), (digest(head(w.path[1])), "fin")
        ok &= all(late.turn(header=head(b), proof=nodes[-1].serve(digest=digest(head(b)), kind="att")[0], K=b["next"]) for b in turns) and not any(first in x.d["kept"] for x in nodes)
        return ok and not net.refused and not any(w.off(y) for y in c.out + d.out + k.took)
    return run


OFF, LOST, STALL, LOWER = "a client took a header off the chain", "a node lost the certificate of a height", "a true message was refused", "a client took a lower header as its newest"
TABLE = (
    ("rule one", "rule 1 at the validators (a premise)", OFF, [false_label(True)]),
    ("the word on rule one", "return: the word on rule 1", OFF, [false_label(False)]),
    ("it names the domain", "passage: the header names the domain (nodes of the game)", OFF, [false_turn("domain")]),
    ("the label is zeros", "passage: the label is zeros", "a client left proofs at a turn with a label", [moved(False)]),
    ("the body opens", "passage: the body opens", "a client left proofs at a turn with a label", [moved(True)]),
    ("the description of the record", "passage: the description of the record", OFF, [false_turn("description")]),
    ("T at the passage", "passage: T signers (late)", OFF, [false_turn("late")]),
    ("a claim at the passage", "passage: the claim is tested", OFF, [false_turn("junk")]),
    ("L of the record", "passage and return: L of the record", STALL, [length(False), length(True)]),
    ("tests before the end", "passage and return: all tests come first", STALL, [stuck("passage"), stuck("return")]),
    ("the passage ends proofs", "the passage ends the client on proofs (late)", OFF, [left("live")]),
    ("the passage is stored first", "the passage is stored first (late)", OFF, [left("crash")]),
    ("a turn is stored first", "a turn is stored first (late)", OFF, [forgot(False, True), forgot(True, True)]),
    ("a step is stored first", "a step is stored first", LOWER, [forgot(False, False), forgot(True, False)]),
    ("the first turn stays", "the first turn stays", OFF, [below(False), below(True)]),
    ("from a turn or the term in hand", "older headers: from a turn, or from a header of the term in hand (late)", "a client took a header off the chain after it had left the term of the leak", [planted(False), planted(True)]),
    ("the newest turn", "return: the newest turn (late)", OFF, [old_turn]),
    ("entered by Turn", "return: a turn entered by Turn", OFF, [false_genesis("lists")]),
    ("the label of its source", "start: the label of its source", OFF, [false_genesis("formed")]),
    ("the label of a launch", "start of a node: the label of a launch at a turn", "nodes ran a chain under a false label", [false_launch]),
    ("the turn carries the label", "store: the label on the turn (a chain that tests no label)", LOST, [unread(True)]),
    ("the height is kept", "return and restart: the height is kept", LOWER, [lower, forgot(False, False), forgot(True, False)]),
    ("the return ends lists", "the return ends the client on lists (late)", OFF, [both_live(False)]),
    ("N is that of K, the count from K", "with keys: the test on N and the count from K together", OFF, [keyed("N")]),
    ("no bit from N on, a key for each bit", "with keys: no bit from N on and the refusal of a bit with no key together", OFF, [keyed("padding")]),
    ("enough bits", "with keys: enough bits", OFF, [keyed("one")]),
    ("one entry for each bit", "with keys: one entry for each bit", OFF, [keyed("repeats")]),
    ("keys from K", "with keys: keys from K", OFF, [keyed("keys")]),
    ("the body is formed", "with keys: the body is formed", OFF, [keyed("body")]),
    ("the empty context", "with keys: the empty context", OFF, [keyed("context")]),
    ("a final header", "store: a final header (late)", "a node served a claim on a header off the chain", [rival]),
    ("its own description", "store: its own description (a chain that tests no label)", LOST, [unread(False)]),
    ("its own description, the turn carries the label", "store: its own description and the label on the turn together", LOST, [lost("description")]),
    ("T at the store", "store: T signers", LOST, [lost("one")]),
    ("the claim is checked", "store: the claim is tested", LOST, [lost("junk")]),
    ("a claim is stored", "drop: a claim is stored", LOST, [lost("none")]),
    ("the running epoch stays", "drop: lists of the running epoch stay", "a client on lists got no list below the last height", [cut_off(False)]),
    ("evidence stays", "drop: evidence stays (two cheaters)", "the evidence of a fork was lost", [unnamed(), unnamed(past=BOUND)]),
    ("a result is a stored claim", "prove: a result is a stored claim", "no claim was made, and a client on proofs could not go on", [unproved]),
    ("last heights stay", "drop: lists of last heights stay", "a client on lists, or a node that lags, could not go on", [dropped(False), dropped(True)]),
)
IDLE = (("the return is stored first", "the write at a return", [both_live(True)]), ("N is that of K", "the test on N alone", [keyed("N")]), ("the count from K", "the count from K alone", [keyed("N")]),
        ("no bit from N on", "the test on bits from N on alone", [keyed("padding")]), ("a key for each bit", "the refusal of a bit with no key alone", [keyed("padding")]),
        ("its own description", "the own description alone, on a chain with rule 1", [lost("description")]),
        ("the running epoch stays", "the lists of the running epoch, against a node that lags", [cut_off(True)]),
        ("the running epoch stays, the engine keeps its record", "these lists and the finalization in the record of the engine, against a node that lags", [cut_off(True)]),
        ("the first turn is taken once", "the refusal of a second taking of the first turn", [again(True)]))
LIMITS = (("a late leak forged a step and no turn, at a client that stood in the term", [standing(False), standing(True)]),
          ("a false label from the source of the first turn made a client take a header off the chain", [false_genesis("source")]),
          ("on a chain that does not act on evidence, two double voters sent a true claim, and the evidence was lost", [unnamed(acts=False)]),
          ("on a chain that acts on evidence, two double voters led a node past a turn and the bound, and the evidence was lost", [unnamed(past=BOUND + 1)]),
          ("once lists were dropped, a client on lists reached their heights from the last height alone", [from_above]))
CLAIMS = (("the return is stored first", "without the write at a return, a client that restarts stands on lists in the same term", unwritten),
          ("the first turn is taken once", "without the refusal, the step on older headers takes the first turn again, as the parent of the first block", again(False)))

good = []
def check_(text, ok): print("%s  %s" % ("ok  " if ok else "FAIL", text), flush=True); good.append(ok)
if __name__ == "__main__":
    runs = [calm(N, bad, world) for world in (Labelled, Above) for N, bad in ((4, ()), (4, (2,)), (7, (1, 4)), (10, (2, 5, 8)))]
    controls(check_, [(r, "%s: %s" % (t, x), p) for r, t, x, p in TABLE], IDLE, runs, Ideal)
    kept = [(set(r.split(", ")), {x for _, _, x in n.refused}) for r, _, _, ps in TABLE for i, p in enumerate(ps) for n in [Ideal(i)] for _ in [p(n)]]
    gone = [bool(p(Ideal(i, r.split(", ")))) for r, _, _, ps in TABLE for i, p in enumerate(ps)]
    check_("each play worked with the rule of its row dropped: %d of %d" % (sum(gone), len(gone)), all(gone))
    short = [not p(Ideal(i, set(g) - {x})) for r, _, _, ps in TABLE for g in [r.split(", ")] if len(g) > 1 for i, p in enumerate(ps) for x in g]
    check_("a play on two rules failed while either of them stood: %d of %d runs" % (sum(short), len(short)), all(short))
    for text, ps in LIMITS:
        out = [bool(p(Ideal(i))) for i, p in enumerate(ps)]
        check_("limit, under all rules: %s: %d of %d" % (text, sum(out), len(out)), all(out))
    for rule, text, p in CLAIMS:
        check_(text, p(Ideal(0, [rule])) and not p(Ideal(0)))
    print("under all rules the rule of the row refused in %d plays, and some test in %d" % (sum(bool(r & x) for r, x in kept), sum(bool(x) for _, x in kept)))
    print("%d plays in %d rows that work, and %d idle rows" % (len(gone), len(TABLE), len(IDLE)))
    sys.exit(0 if all(good) else 1)
