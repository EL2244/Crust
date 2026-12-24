"""Plays on Table B (messages), tries with no outcome, and honest runs. Used by log_carrier_inputs.py."""
from _log_carrier_plays import *


def reclass(r, old, new):
    """The network changes the class of a record, in the clear or inside the text."""
    return r | (dict(head=new) if r["head"] is not None else dict(text=bytes([r["text"][0] ^ old ^ new]) + r["text"][1:]))


def committee_as_frame(n):
    """The voter under the key of the first party serves a committee whose first key is a cheater's bytes. With the class changed, the object reads as an echo with a body of 98 bytes, which takes the name (R5)."""
    w = World(n, chain=True)
    rest, lives = sorted(n.pair("sig")[1] for _ in range(3)), [p.lives[-1] for p in w.P]
    for i in itertools.count():      # the cheater picks its life until sid starts with the type and the count
        sid = sid_of(w.ns, w.data(lives[:3] + [enc(i)]))
        if sid[:2] == b"\4\4" and sid[2:3] < rest[0][:1]:
            break
    w.P[3].lives.append(enc(i))
    w.open()
    x = b"\4" + (name(sid, ECHO, 1, 1, lives[0], 2, lives[1]) + u32(98))[2:] + b"xx" + b"".join(rest)
    V = w.make("voter", w.D[0])
    w.P[1].fetch(*served(w, V, 3, x), [V.vk])
    c = w.link(1, V, "side")
    w.flow(1, V, c)
    w.give(1, c, [reclass(r, 2, 1) for r in V.pump(c=c)])
    return w.false()


def changed_class(n):
    """The network changes the class of a frame to that of a bundle. Table B drops the message, and the drop is confirmed."""
    w = World(n, confirm=True).open()
    w.deal(0)
    c = w.link(0, 1)
    w.give(1, c, [reclass(r, 1, 3) for r in w.P[0].pump(c=c)])
    c in w.P[1].conn and w.give(0, c, w.P[1].confirm(c=c))
    w.cut(0, 1, c), w.talk(0, 1, rounds=5)
    return not w.has(1, 0)


def cheat(m, to=1, kind="frame", gain=None, **k):
    """The cheater at the first place sends these bytes on its own link. gain names the outcome that counts, and with none each outcome counts."""
    def play(n):
        w = World(n, bad=(0,), **k).open()
        ping(w, 1, [2])
        H = w.S if to == "S" else w.P[to]
        c = w.link(0, H, kind)
        w.P[0].q.append(dict(to=H.vk, m=m(w), sid=w.sid, role=1, on=None, only=c))
        w.flow(0, H, c)
        w.talk(2, w.S, "side"), w.deal(2), w.talk(1, 2)
        got = dict(false=w.false(), entry=w.false_entry(), spent=not w.S.answers.get((w.P[2].vk, 1)), lost=not w.has(1, 2))
        return got[gain] if gain else any(got.values())
    return play


def long_frame(n):
    w = World(n).open()
    w.deal(0, size=300), w.talk(0, 1, rounds=3)
    return not w.has(1, 0)


def no_hold(w):
    for _ in range(3):
        [p.wait() for p in w.P]
        w.mesh()
    return not any(w.sid in p.held for p in w.P if not p.corrupt)


def lone_echo(n):
    w = World(n, bundle=True).open()
    w.write(w.sid, ENTRY_DEAL, w.new_deal())
    return no_hold(w)


def fetch_beside(kind, gain=None):
    def play(n):
        """The first node is silent or false, and the second one is true. gain is as in cheat."""
        w = World(n, chain=True).open()
        bad, good = w.fake("voter"), w.make("voter", n.pair("sig"))
        k = served(w, good)
        if kind != "silent":
            bad.public[k] = b"other bytes of a committee"
        w.P[0].fetch(*k, [good.vk] if kind == "unasked" else [bad.vk, good.vk])
        if kind == "unasked":
            c = w.link(0, bad, "side")
            bad.hand(w.P[0].vk, message(2, b"\4" + bad.public[k]), on=c), w.flow(bad, 0, c)
        for _ in range(3):
            w.talk(0, bad, "side"), w.talk(0, good, "side"), w.P[0].wait()
        got = dict(false=w.P[0].objects.get(k) not in (None, good.public[k]), stall=k not in w.P[0].objects)
        return got[gain] if gain else any(got.values())
    return play


def other_store(n):
    """The host of the first party files what its process sends by digest, beside the objects of its node. The party sends vectors as in M1, on one column, and a proof that holds their digests (M2).
    The first entry of the column is xy - l for two bits x and y at degree 1. All members take its value at 0 (M4), and the cheater holds its own points. It gives True if these fix both bits."""
    w = World(n, chain=True).open()
    rand, P = lambda: int(n.rng.integers(1, PRIME)), w.P[0]
    x, y, l, z, v = [(int(n.rng.integers(2)), rand()) for _ in range(2)] + [(rand(), rand()) for _ in range(3)]
    at = lambda a, i: (a[0] + a[1] * i) % PRIME
    [P.give(w.sid, VECTOR, 1, k, enc((at(x, 1) * at(y, 1) - at(l, 1) + k * (at(v, 1) + at(z, 1))) % PRIME) + n.rng.bytes(32)) for k in (2, 3, 4)]
    node, C = w.make("voter", n.pair("sig")), w.fake("client")
    node.other = {digest(b"vector", it["m"][5:]): it["m"][5:] for it in P.q}
    P.give(w.sid, PROOF, 1, 4, b"".join(node.other)), w.talk(0, 3)
    opened, own = (x[0] * y[0] - l[0]) % PRIME, [at(a, 4) for a in (x, y, l)]
    c, got, proof = w.link(C, node, "side"), [], next(b for k, b in w.seen() if k[8] == PROOF)
    C.take_object = lambda frm, b: got.append((b[:NAME], b[NAME + 4:])) or "ok"
    [C.hand(node.vk, message(2, b"\3\1" + proof[i:i + 32])) for i in range(0, len(proof), 32)]
    w.flow(C, node, c), w.flow(node, C, c)
    vec = sorted({k[19]: num(b[:8]) for k, b in w.seen() + got if k[8] == VECTOR}.items())[:2]
    if len(vec) < 2:
        return False
    (i, a), (j, b) = vec
    first, line = (a * j - b * i) * pow(j - i, -1, PRIME), lambda at0, at4: (3 * at0 + at4) * pow(4, -1, PRIME)      # line: the point at 1
    fits = [(s, t) for s in (0, 1) for t in (0, 1) if (line(s, own[0]) * line(t, own[1]) - line(s * t - opened, own[2]) - first) % PRIME == 0]
    return fits == [(x[0], y[0])]


def pushed_deal(n):
    """A false voter pushes a second valid DEAL to one member, ahead of the block, and the cheater does not echo."""
    w = World(n, chain=True).open()
    V, one, two = w.fake("voter"), w.new_deal(), w.new_deal(b"deal two")
    c = w.link(0, V, "side")
    V.hand(w.P[0].vk, message(2, b"\4" + w.sid + bytes([ENTRY_DEAL]) + two), on=c), w.flow(V, 0, c)
    w.write(w.sid, ENTRY_DEAL, one, to=[0, 1, 2])
    return no_hold(w)


def reflect(n):
    """Other signatures of a link, in the place of the second one."""
    w = World(n, renew="ratchet").open()
    w.link(0, 2)
    old = [w.log[4]["sig"], w.log[5]["sig"]]
    for sig in old + [None]:
        c = w.link(0, 1, stop=4)
        ct, ss = n.encaps(w.next["ek"], n.show(n.rng.bytes(32)))
        w.P[1].take_capsule(c=c, ct=ct, sig=sig or w.next["sig"]) and w.forge(w.P[1], c, ss, message(1, w.lie(0, 1)))
        w.cut(0, 1, c)
    return w.false()


def long_nonce(n):
    w = World(n, renew="ratchet").open()
    c, _ = stranger(w, w.P[2], w.P[1].vk, "frame", b"")
    nonce = n.rng.bytes(32)
    o = w.P[2].offer(c=c, nonce=nonce)
    ct, ss = n.encaps(o["ek"], n.show(n.rng.bytes(32)))
    d, _ = stranger(w, w.P[1], w.P[0].vk, "frame", b"")
    g = w.P[1].offer(c=d, nonce=ct + o["ek"] + nonce)      # a first signature of the same party on a long nonce
    g and w.P[2].take_capsule(c=c, ct=ct, sig=g["sig"]) and w.forge(w.P[2], c, ss, message(1, w.lie(1, 2)))
    return w.false()


def outsider(n):
    w = dealt(n, renew="ratchet")
    F = next(F for F in iter(w.fake, 0) if F.vk < w.P[1].vk)
    F.ses, F.mine = w.P[1].ses, lambda *a: None
    c = w.link(F, 1)
    if c:
        F.q.append(dict(to=w.P[1].vk, m=message(1, w.lie(0, 1)), sid=w.sid, role=1, on=None, only=c))
        w.flow(F, 1, c), w.flow(1, F, c)
    return w.false() or w.value()


def big_count(n):
    w = World(n, confirm=True).open()
    c = w.link(0, 3)
    w.P[3].conn[c]["handed"] = 50
    w.deal(0), w.give(0, c, w.P[3].confirm(c=c)), w.mesh()
    return not (w.has(1, 0) and w.has(2, 0))


def behind_give(n):
    """A turn carries 40 bytes, and the library repeats a short give in each turn. A longer give was handed over first."""
    w = World(n, target=4, bad=(7,)).open()
    c = w.link(0, 4)
    w.deal(0, GIVE, st=2, size=30)
    for _ in range(20):
        w.P[0].give(w.sid, GIVE, 1, 1, b"same give"), w.flow(0, 4, c, room=40)
    return not w.has(4, 0, GIVE, 2)


def behind_ping(n):
    """A turn carries 40 bytes, and each turn has a ping and a short message 33. An OPEN was handed over first."""
    w = World(n)
    c = w.link(0, w.S, "side")
    w.open(direct=False)
    for t in range(1, 21):
        ping(w, t, [0]), w.S.hand(w.P[0].vk, message(2, bytes([33, 1, t]) + bytes(30)))
        w.flow(w.S, 0, c, room=40), w.flow(0, w.S, c)
    return w.sid not in w.P[0].ses


def many_copies(n):
    w = World(n).open()
    for _ in range(20):
        w.P[0].give(w.sid, PROOF, 1, 2, b"again")
    w.deal(0)
    c = w.link(0, 1)
    [w.flow(0, 1, c, room=200) for _ in range(10)]
    return not w.has(1, 0)


def dialer_again(read):
    def play(n):
        """Under a ratchet the dialer starts again, and a second session lists its new life. The dial for that session draws what is owed to the old life."""
        w = World(n, renew="ratchet").open()
        one = w.sid
        w.deal(1), w.talk(1, 3), w.talk(0, 1, confirm=False), w.cut(0, 1, w.conn(0, 1)), w.restart(0), w.open()
        w.P[1].pump(c=w.link(0, 1))
        w.write(one, CLOSE, to=[0, 1, 2, 3] if read else [1, 2, 3]), w.P[0].memory()
        return w.value()
    return play


def unlisted_close(w, to):
    """A cheating log opens and closes a session that names all parties under lives that nobody drew."""
    d = w.data([w.n.rng.bytes(8) for _ in range(w.N)])
    w.write(sid_of(w.ns, d), OPEN, d, to=to), w.write(sid_of(w.ns, d), CLOSE, to=to)


def late_step(spans):
    def play(n):
        """Under a ratchet a target has stepped once in this span, takes a give and reads the close. Its memory is read after so many spans."""
        w = World(n, target=4, bad=(7,), renew="ratchet").open()
        unlisted_close(w, [4]), w.deal(0, GIVE), w.talk(0, 7), w.talk(0, 4), close(w)
        [w.P[4].new_span() for _ in range(spans)], w.P[4].memory()
        return w.value()
    return play


def close_held(read, give=False):
    def play(n):
        """The log holds the close back from one member, or from one place of the target."""
        w, o = World(n, target=4, bad=(7,)).open() if give else World(n).open(), 4 if give else 1
        w.deal(0, GIVE if give else DEAL), w.talk(0, 7 if give else 3), w.talk(0, o), w.cut(0, o, w.conn(0, o))
        w.write(w.sid, CLOSE, to=[i for i in range(len(w.P)) if read or i != o]), w.P[o].memory()
        return w.value()
    return play


def peer_ahead(more):
    def play(n):
        """Under a ratchet the dealer is two steps ahead, and its record is held back. The receiver reads the close and takes so many further steps."""
        w = World(n, renew="ratchet").open()
        one, c = w.sid, w.link(0, 1)
        other_close(w, [0]), other_close(w, [0]), w.deal(0), w.talk(0, 3), w.P[0].pump(c=c), w.write(one, CLOSE)
        [other_close(w, [1]) for _ in range(more)], w.P[1].memory()
        return w.value()
    return play


def held_records(held, waits):
    def play(n):
        """With new keys, in a committee that is its own target, the listener starts again and misses the close. A silent link ends in its third wait. The network holds records back and delivers one in each second wait."""
        w = World(n, own=True).open()
        w.deal(0), w.talk(0, 3), w.talk(0, 1), w.cut(0, 1, w.conn(0, 1)), w.restart(1)
        c = w.link(0, 1)
        recs = w.P[0].pump(c=c) + [r for _ in range(held - 1) for r in w.P[0].keep(c=c)]
        w.write(w.sid, CLOSE, to=[0, 2, 3])
        for t in range(waits):
            w.P[1].wait(), t % 2 and w.give(1, c, recs[t // 2:t // 2 + 1])
        w.P[1].memory()
        return w.value()
    return play


def own_source(known, disk, **k):
    def play(n):
        """The receiver has read the close. Its memory or disk is read, and its own fresh bytes are known or not."""
        w = dealt(n, known=(1,) if known else (), **k)
        w.talk(0, 1), close(w), w.P[1].media() if disk else w.P[1].memory()
        return w.value()
    return play


def two_steps(tries):
    def play(n):
        """Under a ratchet a cheating log closes a session while each message is on its way: in each span one that the receiver joined, and then others that it did not."""
        w = World(n, renew="ratchet").open()
        w.deal(0, size=30)
        for _ in range(20):
            w.P[1].new_span()
            for t in range(tries if not w.has(1, 0) else 0):
                c = w.mend(0, 1)
                w.give(1, c, w.P[0].begin(c=c)), (unlisted_close if t else other_close)(w, [1]), w.give(1, c, w.P[0].rest(c=c))
        return not w.has(1, 0)
    return play


def whole_run(N, chain, **form):
    def run(n):
        """Open, deal, echo and hold, with a cut link, a restart at either end and a second session. On a chain also fetches."""
        f = (N - 1) // 3
        w = World(n, N, tuple(range(N - f, N)), chain, bundle=True, **form)
        side = lambda: chain or [w.talk(i, w.S, "side") for i in range(N)]
        for turn, again in enumerate((1, 0, None)):
            w.open(direct=chain), side()
            chain or (ping(w, turn + 1, range(N)), side())
            w.deal(0)
            c = w.mend(0, 1)
            w.give(1, c, w.P[0].begin(c=c)), w.cut(0, 1, c), w.mesh()
            w.write(w.sid, ENTRY_DEAL, w.new_deal(), direct=chain), side()
            if no_hold(w) or not all(w.has(i, 0) and w.sid in w.P[i].held for i in range(1, N)) or w.value() or w.false():
                return False
            if not chain and not all(w.S.answers.get((v, turn + 1)) for v in w.com):
                return False
            w.write(w.sid, CLOSE, direct=chain), side()
            again is None or w.restart(again)
        if chain:
            bad, mute, good, mine = w.fake("voter"), w.fake("voter"), w.make("voter", w.D[2]), w.make("voter", w.D[0])
            k = served(w, good)
            bad.public[k] = b"false"
            for p in (w.P[0], mine):
                p.fetch(*k, [mute.vk, bad.vk, good.vk])
                text = p.vk + p.lives[-1]
                p is mine or p.hand(good.vk, message(2, b"\1" + text + n.sign(p.sk, "note", w.ns + text)))
            for _ in range(2):
                [(p.wait(), [w.talk(p, v, "side") for v in (mute, bad, good)]) for p in (w.P[0], mine)]
            if not (w.P[0].objects.get(k) == mine.objects.get(k) == good.public[k] and good.notes):
                return False
        else:
            C = w.make("client", n.pair("sig"))
            C.hand(w.S.vk, message(2, bytes([26]) + b"request")), w.talk(C, w.S, "side")
            if C.results != [b"request"]:
                return False
        [w.P[i].memory() for i in (1, 2)]
        return not (w.values() or w.false() or w.false_entry() or n.refused)
    return run


def staggered(**form):
    def run(n):
        """A dial comes before its listener has read the session, and one end erases a session before the other."""
        w = World(n, **form).open(to=[0])
        one = w.sid
        w.talk(0, 1), w.write(one, OPEN, w.data(), to=[1, 2, 3]), w.deal(0), w.mesh()      # R4 holds frames back until the peer has joined
        ok = w.has(1, 0)
        w.P[3].lives.append(n.rng.bytes(8))
        w.open(), w.write(one, CLOSE, to=[0]), w.deal(0), w.mesh(3)
        return ok and all(any(k[:8] == w.sid for k in w.P[i].taken) for i in (1, 2)) and not w.values() and {r for _, _, r in n.refused} <= {"session", "tag", "order"}
    return run


def resharing(**form):
    def run(n):
        w = World(n, target=4, bad=(7,), **form).open()
        w.deal(0, GIVE), w.mesh()
        ok = all(w.has(j, 0, GIVE) for j in range(4, 8)) and not w.value()
        close(w), w.P[0].memory(), w.P[4].memory()
        return ok and not w.value() and not n.refused
    return run
