"""Plays on Table A (links). Each gives True if the move worked. Used by log_carrier_inputs.py."""
from _log_carrier_world import *


def dealt(n, **k):
    """Four parties, a cheater at the last place, and a dealing of the first party that has reached the cheater."""
    w = World(n, **k).open()
    w.deal(0)
    w.talk(0, 3)
    return w


def close(w): w.write(w.sid, CLOSE)


def weak_form(n):
    w = dealt(n)
    c = w.link(0, 1, tap=lambda s, m: m | dict(form="weak") if s in (1, 4) else m)
    c and w.flow(0, 1, c)
    return w.value()


def skip_admission(n):
    """A stranger dials in the name of the first party, and names a form with no admission."""
    w, c = World(n, admit=True).open(), next(ids)
    w.P[1].take_dial(c=c, frm=w.P[0].vk, kind="frame", extra=w.sid, form="open")
    w.P[1].offer(c=c, nonce=n.rng.bytes(32))
    return w.strangers(w.P[1], w.P[0].vk, [c])


def known_source(n):
    w = dealt(n, known=(0,))
    w.talk(0, 1)
    return w.value()


def ask_for_secret(n):
    w = dealt(n, known=(0,), admit=True)
    c = w.link(0, 1, tap=lambda s, m: dict(ch=b"fixed") if s == 2 else m, stop=3)
    w.cut(0, 1, c), w.talk(0, 1)
    return w.value()


def medium(who):
    def play(n):
        w = dealt(n)
        w.talk(0, 1), close(w), w.P[who].media()
        return w.value()
    return play


def admit_as_capsule(n):
    """A signature of admission, on a challenge that the network makes of label, ciphertext and key, passes as the second signature."""
    w = World(n, admit=True, renew="ratchet").open()
    A, B = w.P[0], w.P[1]
    c = w.link(0, 1, stop=3)
    first = w.next
    A.closed_by_network(c=c)
    d = next(ids)
    m = A.dial(c=d, peer=B.vk, kind="frame", sid=w.sid)
    nonce = m.get("own") or n.rng.bytes(32)
    o = B.offer(c=c, **first | dict(nonce=nonce))
    ct, ss = n.encaps(o["ek"], n.show(n.rng.bytes(32)))
    g = A.greet(c=d, ch=b"\2" + ct + o["ek"])
    g and B.take_capsule(c=c, ct=ct, sig=g["sig"]) and w.forge(B, c, ss, message(1, w.lie(0, 1)))
    return w.false()


def led_to_voter(kind):
    def play(n):
        """A dial for frames is led to the voter that runs under the key of the peer. Its memory is read after the close."""
        w = dealt(n, chain=True, renew="ratchet")
        V = w.make("voter", w.D[1])
        c = w.link(0, V, tap=lambda s, m: m | dict(kind=kind, extra=b"\1" if kind == "side" else b"") if s == 1 else m)
        c and w.P[0].pump(c=c)
        close(w), V.memory()
        return w.value()
    return play


def long_turns(w, a, b, meddle, kind="frame"):
    """Five turns. In each, a message of a begins, meddle runs, and the rest goes if the link still stands at both ends."""
    for _ in range(5):
        c = w.mend(a, b, kind)
        for x, y in ((a, b), (b, a)) if kind == "side" else ((a, b),):
            part = c and w.get(x).begin(c=c)
            part and w.give(y, c, part)
            meddle()
            if part and c in w.get(x).conn and c in w.get(y).conn:
                w.give(y, c, w.get(x).rest(c=c))


def both_dial(n):
    w = World(n).open()
    w.deal(0)
    for _ in range(5):      # both dial, each end opens its own dial first, and a message takes two turns
        got = [(x, y, w.link(x, y, stop=5), w.log.get(5)) for x, y in ((0, 1), (1, 0))]
        part = got[0][2] and w.P[0].begin(c=got[0][2])
        for x, y, c, m in got:
            c and m and w.P[y].take_capsule(c=c, **m)
        c = got[0][2]
        if part and c in w.P[0].conn and c in w.P[1].conn:
            w.give(1, c, part), w.give(1, c, w.P[0].rest(c=c))
        [w.cut(0, 1, g[2]) for g in got if g[2] and not (g[2] in w.P[0].conn and g[2] in w.P[1].conn)]
    return not w.has(1, 0)


def after(what, dealer, other, hide=False, **k):
    """The receiver restarts, erases at a lapse, reads the close, or restarts and reads it. The link is cut once, and a new dial draws what the dealer owes.
    With hide, the receiver never reads the close."""
    def play(n):
        w = World(n, **k).open()
        w.deal(dealer)
        w.talk(dealer, 3)
        a, b = sorted((dealer, other))
        what == "close" or w.talk(a, b, confirm=False)
        w.cut(a, b, w.conn(a, b))
        shut = lambda: w.write(w.sid, CLOSE, to=[other])
        {"restart": lambda: w.restart(other), "lapse": lambda: w.P[other].lapse(w.sid), "close": shut, "both": lambda: (w.restart(other), shut())}[what]()
        c = w.link(a, b)
        c and w.P[dealer].pump(c=c)
        w.write(w.sid, CLOSE, to=[i for i in range(w.N) if i != other or what in ("restart", "lapse") and not hide]), w.P[other].memory()
        return w.value()
    return play


def pending(end):
    def play(n):
        """One message of a handshake is held back over the close."""
        d, o = (0, 1) if end == "H" else (1, 0)
        w = World(n).open()
        w.deal(d), w.talk(d, 3), w.talk(0, 1)
        w.cut(0, 1, w.conn(0, 1))
        c = w.link(0, 1, stop=5 if end == "H" else 4)
        m = w.next
        if end == "H":
            w.P[0].pump(c=c), close(w), w.P[1].take_capsule(c=c, **m)
        else:
            w.write(w.sid, CLOSE, to=[0])
            m = w.P[0].take_key(c=c, **m)
            m and w.P[1].take_capsule(c=c, **m) and w.P[1].pump(c=c)
            close(w)
        w.P[o].memory()
        return w.value()
    return play


def pending_key(n):
    """Under a ratchet the last message of a handshake never comes, and the dialer has sent what it owes."""
    w = dealt(n, renew="ratchet")
    w.P[0].pump(c=w.link(0, 1, stop=5)), close(w), w.P[1].memory()
    return w.value()


def unjoined_steps(n):
    """A cheating log opens and closes a session that nobody joins between each record and its arrival. A span has five turns."""
    w = World(n, renew="ratchet").open()
    w.deal(0)
    for t in range(40):
        t % 5 or w.P[1].new_span()
        c = w.mend(0, 1)
        r, d = w.P[0].pump(c=c), w.data([n.rng.bytes(8) for _ in range(4)])
        w.write(sid_of(w.ns, d), OPEN, d, to=[1]), w.write(sid_of(w.ns, d), CLOSE, to=[1]), w.give(1, c, r)
    return not w.has(1, 0)


def idle_links(at):
    def play(n):
        """One record is dropped after so many waits, beside eight idle links of other sessions. All nine links are idle until then, and end in the third wait.
        It gives True if the frame has not counted after 100 further waits."""
        w, sids = World(n), []
        for _ in range(9):
            w.P[3].lives.append(n.rng.bytes(8))
            sids.append(w.open().sid)
        live = lambda x: w.P[0].live.get((w.P[1].vk, "frame", x, False))
        [w.link(0, 1, sid=x) for x in sids]
        for t in range(at + 100):
            if t == at:
                w.deal(0), w.P[0].pump(c=live(w.sid))
            w.P[0].wait(), w.P[1].wait()
            [w.P[x].closed_by_network(c=c) for x in (0, 1) for c in list(w.P[x].conn) if c not in w.P[1 - x].conn]
            for x in sids:
                c = live(x) or w.link(0, 1, sid=x)
                w.flow(0, 1, c), w.flow(1, 0, c)
        return not w.has(1, 0)
    return play


def other_close(w, to):
    w.P[3].lives.append(w.n.rng.bytes(8))
    d = w.data()
    w.write(sid_of(w.ns, d), OPEN, d, to=to), w.write(sid_of(w.ns, d), CLOSE, to=to)


def lost_over_step(n):
    """One record is dropped, both ends step, and the next record passes and is confirmed."""
    w = World(n, renew="ratchet").open()
    c = w.link(0, 1)
    w.deal(0), w.P[0].pump(c=c), other_close(w, [0, 1]), w.deal(0, st=2), w.flow(0, 1, c)
    c in w.P[1].conn and w.give(0, c, w.P[1].confirm(c=c))
    w.cut(0, 1, c), w.talk(0, 1, rounds=3)
    return not w.has(1, 0)


def backlog(n):
    """Both ends owe four frames, a turn carries two each way, and a cheating log forces a step in each turn."""
    w = World(n, renew="ratchet").open()
    [w.deal(d, st=i) for d in (0, 1) for i in range(1, 5)]
    for _ in range(30):
        c = w.mend(0, 1)
        w.flow(0, 1, c, room=80), w.flow(1, 0, c, room=80)
        [w.give(y, c, w.P[x].confirm(c=c)) for x, y in ((0, 1), (1, 0))]
        other_close(w, [1]), w.cut(0, 1, c)
    return not all(w.has(1, 0, st=i) for i in range(1, 5))


def kept_idle(replay):
    def play(n):
        """Empty records keep an idle link. With replay, a frame is dropped and the network repeats the first empty records."""
        w = World(n).open()
        c = w.link(0, 1)
        first = [w.P[x].keep(c=c) for x in (0, 1)]
        w.give(1, c, first[0]), w.give(0, c, first[1])
        replay and (w.deal(0), w.P[0].pump(c=c))
        for _ in range(20):
            [w.give(1 - x, c, first[x] if replay else w.P[x].keep(c=c)) for x in (0, 1) if c in w.P[0].conn and c in w.P[1].conn]
            w.P[0].wait(), w.P[1].wait(), w.talk(0, 1, rounds=1)
        return not w.has(1, 0) if replay else len(n.offers) > 1
    return play


def two_listeners(n):
    """A voter and a node listen under one key. The process has a link to the node, and hands its note over."""
    w = World(n, chain=True).open()
    disk, P = n.pair("sig"), w.P[0]
    voter = w.make("voter", disk)
    node = voter if voter.keeps("one listener") else w.make("voter", disk)
    c, text = w.link(0, node, "side"), P.vk + P.lives[-1]
    for _ in range(5):
        P.hand(voter.vk, message(2, b"\1" + text + n.sign(P.sk, "note", w.ns + text)))
        w.flow(0, node, c), w.give(0, c, node.keep(c=c)), P.wait(), w.link(0, voter, "side")
    return not voter.notes


def side_to_process(n):
    """A side dial for a voter is led to the process under its key."""
    w = World(n, chain=True).open()
    P, voter = w.P[0], w.make("voter", w.D[2])
    c, text = w.link(0, 2, "side"), P.vk + P.lives[-1]
    for _ in range(8):
        P.hand(voter.vk, message(2, b"\1" + text + n.sign(P.sk, "note", w.ns + text)))
        if c and c in P.conn and c in w.P[2].conn:
            w.flow(0, 2, c), w.give(0, c, w.P[2].keep(c=c))
        P.wait(), w.link(0, voter, "side")
        e = w.conn(0, voter)
        e and w.flow(0, voter, e)
    return not voter.notes


def came_again(steps):
    def play(n):
        """Under a ratchet the receiver steps first, the next record ends the link, and a frame that had come and was not confirmed comes again. The receiver then takes so many steps."""
        w = dealt(n, renew="ratchet")
        c = w.link(0, 1)
        w.flow(0, 1, c), w.write(w.sid, CLOSE, to=[1])
        w.P[0].give(w.sid, PROOF, 2, 2, b"one more"), w.flow(0, 1, c)
        c = w.mend(0, 1)
        w.flow(0, 1, c), w.write(w.sid, CLOSE, to=[0, 2, 3])
        [other_close(w, [1]) for _ in range(steps)], w.P[1].memory()
        return w.value()
    return play


def mutual(n):
    """Two voters fetch from each other, and their dials cross."""
    w = World(n, chain=True).open()
    A, B = w.make("voter", n.pair("sig")), w.make("voter", n.pair("sig"))
    ka, kb = served(w, A), served(w, B, 3, bytes(range(1, 61)))
    A.fetch(*kb, [B.vk]), B.fetch(*ka, [A.vk])
    for _ in range(8):
        got = [(x, y, w.link(x, y, "side", stop=5), w.log.get(5)) for x, y in ((A, B), (B, A))]
        out = [(x, y, c, c and x.pump(c=c)) for x, y, c, m in got]
        [c and m and y.take_capsule(c=c, **m) for x, y, c, m in got]
        [c and c in y.conn and w.give(y, c, r) for x, y, c, r in out]
        [c and c in y.conn and c in x.conn and w.flow(y, x, c) for x, y, c, r in out]
        [w.cut(x, y, c) for x, y, c, r in out if c and not (c in x.conn and c in y.conn)]
        A.wait(), B.wait()
    return kb not in A.objects and ka not in B.objects


def dropped(part):
    def play(n):
        """A record, or its last part, is lost on a connection that stays up. Then all bytes arrive."""
        w = World(n).open()
        w.deal(0, size=30)
        c = w.link(0, 1)
        (w.give(1, c, w.P[0].begin(c=c)), w.P[0].rest(c=c)) if part else w.P[0].pump(c=c)
        for _ in range(10):
            [p.wait() for p in w.P], w.mesh()
        return not w.has(1, 0)
    return play


def forced_steps(n):
    """A cheating log opens and closes a session at one end in each turn, and a turn carries two frames."""
    w = World(n, renew="ratchet").open()
    [w.deal(0, st=i) for i in range(1, 5)]
    for _ in range(30):
        c = w.mend(0, 1)
        w.flow(0, 1, c, room=80)
        w.P[1].form["confirm"] and c in w.P[1].conn and w.give(0, c, w.P[1].confirm(c=c))
        w.P[3].lives.append(n.rng.bytes(8))
        d = w.data()
        w.write(sid_of(w.ns, d), OPEN, d, to=[1]), w.write(sid_of(w.ns, d), CLOSE, to=[1])
    return not all(w.has(1, 0, st=i) for i in range(1, 5))


def two_closes(n):
    w = World(n).open()
    one = w.sid
    w.P[3].lives.append(n.rng.bytes(8))
    w.open()
    c = w.link(0, w.S, "side")
    [w.write(x, CLOSE, to=[0], direct=False) for x in (one, w.sid)]
    w.S.pump(c=c), w.cut(0, w.S, c), w.talk(0, w.S, "side", 4)
    return w.P[0].ses[one]["open"]


def silent_target(n):
    w = World(n, target=4, bad=(7,)).open()
    w.deal(0, GIVE), w.talk(0, 7), w.talk(0, 4), close(w), w.P[4].memory()
    return w.value()


def junk_cert(n):
    """A false node answers first, with the true output and a false CERT."""
    w = World(n, chain=True).open()
    bad, good, out = w.fake("voter"), w.make("voter", n.pair("sig")), bytes(range(40))
    d = digest(KINDS[2], out)
    bad.public[2, d], good.public[2, d] = out + bytes(32), out + n.sign(w.D[0][0], "endorsement", d)
    w.P[1].fetch(2, d, [bad.vk, good.vk])
    for _ in range(10):
        w.P[1].wait()
        cb, cg = w.mend(1, bad, "side"), w.mend(1, good, "side")
        w.flow(1, bad, cb), w.flow(1, good, cg), w.flow(bad, 1, cb), w.flow(good, 1, cg)
    return (2, d) not in w.P[1].objects


def repeated_give(n):
    """The library repeats a give on a live link, the link is cut, and a later frame must pass within ten turns."""
    w = World(n, target=4, bad=(7,)).open()
    c = w.link(0, 4)
    for _ in range(40):
        w.P[0].give(w.sid, GIVE, 1, 1, b"same give"), w.flow(0, 4, c)
    w.cut(0, 4, c), w.deal(0, GIVE, st=2)
    c = w.link(0, 4)
    [w.flow(0, 4, c, room=400) for _ in range(10)]
    return not w.has(4, 0, GIVE, 2)


def fake_sequencer(n):
    w = World(n).open()
    F = w.fake("sequencer")
    c = w.link(0, F, "side", peer=w.S.vk, tap=lambda s, m: m | dict(key=F.vk) if s == 4 else m, stop=5)
    if c and F.take_capsule(c=c, **w.next):
        F.hand(w.P[0].vk, message(2, entry(1, w.sid, MSG, b"not written")), w.sid)
        w.flow(F, 0, c)
    return w.false_entry()


def ping(w, span, who):
    w.S.now = span
    [w.S.hand(w.P[i].vk, message(2, bytes([32, 1, span]))) for i in who]


def junk_answer(w, i, span): return message(2, bytes([21]) + w.P[i].vk + bytes([span]) + bytes(40))


def stranger(w, H, name, kind, extra):
    """A dial in the name of another party, up to the key of the listener."""
    c = next(ids)
    m = H.take_dial(c=c, frm=name, kind=kind, extra=extra)
    return c, m


def spend_by_stranger(n):
    w = World(n).open()
    c, m = stranger(w, w.S, w.P[0].vk, "side", b"\1")
    o = w.S.offer(c=c, nonce=n.rng.bytes(32))
    ct, ss = n.encaps(o["ek"], n.show(n.rng.bytes(32)))
    ping(w, 1, [0])
    w.S.take_capsule(c=c, ct=ct, sig=n.rng.bytes(32)) and w.forge(w.S, c, ss, junk_answer(w, 0, 1))
    w.talk(0, w.S, "side")
    return not w.S.answers.get((w.P[0].vk, 1))


def served(w, V, kind=3, x=bytes(range(60))):
    V.public[kind, digest(KINDS[kind], x)] = x
    return kind, digest(KINDS[kind], x)


def one_key_two_roles(n):
    w = World(n, chain=True).open()
    node, mine = w.make("voter", n.pair("sig")), w.make("voter", w.D[0])
    k = served(w, node)
    w.P[0].fetch(*k, [node.vk])
    for _ in range(3):
        long_turns(w, 0, node, lambda: w.mend(mine, node, "side"), "side")
        w.P[0].wait()
    return k not in w.P[0].objects


def changed_role(n):
    w = World(n)
    w.link(0, w.S, "side", tap=lambda s, m: m | dict(extra=b"\2") if s == 1 else m)
    w.open(direct=False)
    w.linger([0], w.S)
    return w.sid not in w.P[0].ses


def client_under_party_key(n):
    w = World(n)
    w.link(0, w.S, "side")
    C = w.make("client", w.D[0])
    w.link(C, w.S, "side")
    w.open(direct=False)
    w.linger([0, C], w.S)
    return w.sid not in w.P[0].ses


def end_by_stranger(n):
    w = World(n).open()
    c = w.link(0, 1)
    stranger(w, w.P[1], w.P[0].vk, "frame", w.sid)
    return c not in w.P[1].conn


def capsule_of_network(**k):
    def play(n):
        w = World(n, **k).open()
        c = w.link(0, 1, stop=4)
        ct, ss = n.encaps(w.next["ek"], n.show(n.rng.bytes(32)))
        w.P[1].take_capsule(c=c, ct=ct, sig=n.rng.bytes(32)) and w.forge(w.P[1], c, ss, message(1, w.lie(0, 1)))
        return w.false()
    return play


def key_of_network(n):
    w = dealt(n)
    dk, ek = n.pair("kem")
    n.tell(dk)
    c = w.link(0, 1, tap=lambda s, m: m | dict(ek=ek) if s == 4 else m, stop=5)
    c and w.P[0].pump(c=c)
    return w.value()


def bar(n):
    w = World(n, admit=True).open()
    c, m = stranger(w, w.P[1], w.P[0].vk, "frame", w.sid)
    w.P[1].offer(c=c, nonce=n.rng.bytes(32), own=n.rng.bytes(32), sig=n.rng.bytes(32))
    w.deal(0), w.talk(0, 1, rounds=3)
    return not w.has(1, 0)


def pass_by(how):
    def play(n):
        """The listener makes a key toward a party on a connection that this party did not dial."""
        w = World(n, admit=True, bad=(2,), renew="ratchet").open()
        L = w.P[1]
        if how == "replay":
            w.cut(0, 1, w.link(0, 1))
        old = dict(w.log.get(3, {})) if how == "replay" else dict(own=n.rng.bytes(32), sig=n.rng.bytes(32))
        c, m = stranger(w, L, w.P[0].vk, "frame", b"")
        if how == "relay":      # the first party dials the cheater, who passes on the bytes of the listener
            w.link(0, 2, tap=lambda s, x: m if s == 2 else x, stop=3)
            old = w.next
        if how == "other":      # the signature of a cheater, in the name of the first party
            old = dict(own=old["own"], sig=n.sign(w.P[2].sk, "admit", m["ch"] + old["own"] + w.ns + w.P[0].vk + L.vk))
        L.offer(c=c, **old | dict(nonce=n.rng.bytes(32)))
        return w.strangers(L, w.P[0].vk, [c])
    return play


def two_launches(admit):
    def play(n):
        w = World(n, chain=True, admit=admit)
        dc, dv = n.pair("sig"), n.pair("sig")
        c = w.link(w.make("client", dc), w.make("voter", dv, ns=b"launch 2"), "side")
        return any(o[1] == b"launch 2" for o in n.offers) if admit else c is not None
    return play


def frames_on_side(n):
    w = dealt(n, chain=True)
    V = w.make("voter", w.D[1])
    c = w.link(0, V, "side")
    w.P[0].pump(c=c), close(w), V.memory()
    return w.value()


def late_ping(n):
    w = World(n).open()
    c = w.link(0, w.S, "side")
    [w.S.hand(w.P[0].vk, message(2, bytes([33, 1, i]) + bytes(80))) for i in range(3)]
    ping(w, 1, [0])
    w.flow(w.S, 0, c, room=100), w.flow(0, w.S, c)      # the bytes of one span
    w.S.now = 2
    w.talk(0, w.S, "side")
    return not w.S.answers.get((w.P[0].vk, 1))


def short_tag(cls):
    def play(n):
        """The network flips a bit of the last byte and guesses the tag. Each miss ends the link, and the message comes again."""
        w = World(n, bundle=True).open()
        if cls == 3:
            w.write(w.sid, ENTRY_DEAL, w.new_deal(), to=[0]), w.P[0].wait()
        else:
            w.write(w.sid, MSG, b"pay 1", to=[0], direct=False)
        a, b, kind = (0, 1, "frame") if cls == 3 else (0, w.S, "side")
        x, y = (w.get(a), w.get(b)) if cls == 3 else (w.S, w.P[0])
        for _ in range(1500):
            c = w.mend(a, b, kind)
            r = x.pump(c=c)[0]
            y.take(c=c, **r | dict(text=r["text"][:-1] + bytes([r["text"][-1] ^ 8]), tag=n.rng.bytes(len(r["tag"]))))
            if c in y.conn:
                break
            w.cut(a, b, c)
        return w.false() or w.false_entry()
    return play


def zero_tail(n):
    """A frame with no inner pad has begun. Its sender erases the session, and a cheating log makes the receiver step too."""
    w = World(n, renew="ratchet").open()
    c = w.link(0, 1)
    w.P[0].give(w.sid, PROOF, 1, 2, bytes(range(1, 31)))
    w.give(1, c, w.P[0].begin(c=c))
    w.P[0].lapse(w.sid), other_close(w, [1])
    w.give(1, c, w.P[0].rest(c=c))
    return w.false() and all(b[-8:] == bytes(8) for _, b in w.P[1].taken.values())


def over_step(n):
    """A frame with an inner pad has begun, and a cheating log makes both ends step. The receiver takes the pad off with the next secret."""
    w = World(n, renew="ratchet").open()
    c = w.link(0, 1)
    w.deal(0, size=30)
    w.give(1, c, w.P[0].begin(c=c))
    other_close(w, [0, 1])
    w.give(1, c, w.P[0].rest(c=c))
    return w.false()


def splice(n):
    w = World(n).open()
    w.deal(0, size=30), w.deal(0, st=2, size=30)
    c = w.link(0, 1)
    r = w.P[0].pump(c=c)
    w.give(1, c, r[:1] + r[-1:])
    w.cut(0, 1, c), w.talk(0, 1)
    return w.false() or not w.has(1, 0)


def lose(how):
    def play(n):
        """One frame is lost on a link, and its sender drops it as confirmed."""
        w = World(n, confirm=True).open()
        c, many, first = w.link(0, 1), WRAP + 1 if how == "wrap" else 2, []
        if how == "wrap":      # all but five frames pass and are confirmed
            [w.deal(0, st=i) for i in range(5, many)]
            first = w.P[0].pump(c=c)
            w.give(1, c, first), w.give(0, c, w.P[1].confirm(c=c))
        [w.deal(0, st=i) for i in range(min(many, 5))]
        if how == "part":
            w.give(1, c, w.P[0].begin(c=c))
        else:
            r = w.P[0].pump(c=c)
            w.give(1, c, {"skip": r[1:], "wrap": r[:4] + first[:1], "ack": []}[how])
        how == "ack" and w.P[0].transport_ack(c=c, count=1)
        c in w.P[1].conn and c in w.P[0].conn and w.give(0, c, w.P[1].confirm(c=c))
        w.cut(0, 1, c), w.talk(0, 1, rounds=4)
        return not all(w.has(1, 0, st=i) for i in range(many))
    return play


def cut_frame(begin):
    def play(n):
        w = World(n).open()
        w.deal(0, size=30)
        c = w.link(0, 1)
        w.give(1, c, w.P[0].begin(c=c)) if begin else w.P[0].pump(c=c)
        w.cut(0, 1, c), w.talk(0, 1, rounds=3)
        return not w.has(1, 0)
    return play


def repeats(n):
    w = World(n).open()
    w.deal(0), w.talk(0, 1)
    w.cut(0, 1, w.conn(0, 1))
    w.deal(0, st=2), w.talk(0, 1, rounds=5)
    return not w.has(1, 0, st=2)


def flipped(n):
    w = World(n).open()
    w.deal(0)
    c = w.link(0, 1)
    r = w.P[0].pump(c=c)[0]
    w.give(1, c, [r | dict(text=r["text"][:-1] + bytes([r["text"][-1] ^ 1]))])
    return w.false()


def lost_entry(n):
    w = World(n).open()
    c = w.link(0, w.S, "side")
    w.write(w.sid, ENTRY_DEAL, w.new_deal(), to=[0], direct=False), w.write(w.sid, MSG, b"m", to=[0], direct=False)
    w.S.pump(c=c), w.cut(0, w.S, c), w.talk(0, w.S, "side", 3)
    return (w.sid, ENTRY_DEAL) not in w.P[0].entries


def lost_close(n):
    """A close is lost while a second session stays open."""
    w = World(n).open()
    one = w.sid
    w.P[3].lives.append(n.rng.bytes(8))
    w.open()
    c = w.link(0, w.S, "side")
    w.write(one, CLOSE, to=[0], direct=False)
    w.S.pump(c=c), w.cut(0, w.S, c), w.talk(0, w.S, "side", 3)
    return w.P[0].ses[one]["open"]


def late(who, cut=False, sent=True, **k):
    def play(n):
        w = dealt(n, **k)
        sent and w.talk(0, 1)
        cut and w.cut(0, 1, w.conn(0, 1))
        close(w), w.P[who].memory()
        return w.value()
    return play


def late_gives(n):
    w = World(n, target=4, bad=(7,)).open()
    w.deal(0, GIVE), w.talk(0, 7), close(w), w.P[0].memory()
    return w.value()
