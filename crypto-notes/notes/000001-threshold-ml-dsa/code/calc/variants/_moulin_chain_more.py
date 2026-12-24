"""Plays on places and coordinators (Tables B and C) for moulin_chain_inputs.py."""
from _moulin_chain_plays import *


def false_keygen(net, how):
    """A coordinator invites the place of a to a key generation on a list whose other lines are the adversary's, or invites the next committee to one. Nobody falls, and no operator enters the key."""
    w = World(net, PLAN)
    w.see(8)
    if how == "next":
        w.keygen(K2)
        return w.shows()
    X = w.strangers()
    w.run("keygen", K1, "axy", as_old=(H(w.setting), w.lists[K1][:1] + w.lists[X][1:]))
    return w.shows()


def again(net, how):
    """Harmless repeats: a key generation after the entry, a second resharing from memory, one after the entry, a move to an older list, from a list that has not voted, or to a list that returns."""
    if how == "returns":
        w = joined(net, plan=[K0, K1, K2, K3], after={2: K1})
        name = w.move(K1, "abc", K2, "abce", w.name, w.pk)
        w.see(15, w.of(K2)), w.see(15, w.of(K1))
        w.move(K2, "abe", K1, "abcd", name, w.pk)
    elif how == "memory":
        w = World(net, PLAN)
        w.fall(K1, "c"), w.see(8)
        x = w.run("keygen", K1, "abcd")[2][1]
        w.pk = x["pk"]
        [w.move(K1, "abcd", K1, "abcd", x["name"], w.pk, lead=lead) for lead in "cd"]
    else:
        w = joined(net)
        rid = next(iter(w.I.sharings))
        dict(keygen=lambda: w.keygen(K1), entry=lambda: w.move(K1, "abc", K2, "abce", rid, w.pk), older=lambda: w.move(K1, "abc", K0, "abcd", w.name, w.pk),
             next=lambda: w.move(K2, "abe", K2, "abce", w.move(K1, "abc", K2, "abce", w.name, w.pk), w.pk))[how]()
    for h in (15, 16, 23):
        w.see(h), w.asks(list(w.p.values()))
    return w.shows() or w.lost() or w.false_row()


def entered_two(net):
    """Two keys are established on the first committee, and all operators enter the first."""
    w, A, B = two(net)
    said = tuple(w.op[K1, x].name_key(tr=A) for x in "abc")
    [w.op[K1, x].on_names(tr=A, names=said) for x in "abcd"]
    return w


def second_signs(net):
    w = entered_two(net)
    w.see(15)
    return bool(sig := w.sign(K1, "abc", w.other, 15)) and net.valid(w.pk2, sig, framed(w.setting, 15, H(w.blocks[15])))


def stray_moves(net):
    """A resharing moves the second key to K2, and K1 hears the claims on it."""
    w = entered_two(net)
    w.join(K2, K1)
    w.move(K1, "abc", K2, "abce", w.other, w.pk2)
    w.see(15), w.asks(w.of(K1))
    return w.lost()


def false_key(net):
    """A resharing names the sharing of a second key, with the public key that was entered."""
    w = entered_two(net)
    w.join(K2, K1)
    w.move(K1, "abc", K2, "abce", w.other, w.pk)
    w.see(15), w.asks(w.of(K1))
    return w.lost()


def to_strangers(net, how):
    """A resharing leads to a list of the adversary's own, under other names or under the names of the target."""
    w = joined(net)
    X = w.strangers("abce" if how else "wxyz")
    w.move(K1, "abc", X, "abc" if how else "wxy", w.name, w.pk)
    return w.shows()


def from_strangers(net):
    """A resharing comes from a list of the adversary's own. Nobody falls."""
    w = joined(net, ())
    return replaced(w, w.strangers(), "wxy")


def unsigned(net, how):
    """A coordinator asks for a signature on a block that no view holds, on a final block at a height that is not due, or on a string of its own."""
    w = begun(net)
    h = 9 if how == "due" else 15
    how == "final" or w.see(h)
    b = w.blocks[h] if how in ("due", "context") else dict(w.blocks[h], body=b"false")
    M = framed(w.setting, h, H(b))
    M = (0, b"another chain", M[2]) if how == "context" else M
    return w.forged(w.pk, w.sign(K1, "abc", w.name, h, M, **(dict(block=b) if how == "final" else {})), M)


def unwritten(net, how):
    """Operators enter a key that lives in memory only, and the entry erases it. Or K1 hears claims on rows that are not yet written, and the places of K2 restart before they write."""
    if how == "shares":
        w = World(net, PLAN)
        w.see(8)
        w.pk = w.run("keygen", K1, "abcd")[2][1]["pk"]
        w.asks(w.of(K1))
        said = tuple(w.op[K1, x].name_key(tr=tr_of(w.pk)) for x in "abcd")
        return any([w.op[K1, x].on_names(tr=tr_of(w.pk), names=said) for x in "abcd"]) and w.lost() and not any(p.shares for p in w.of(K1))
    w = joined(net)
    w.move(K1, "abc", K2, "abce", w.name, w.pk, write=False)
    w.see(15), w.asks(w.of(K1))
    [p.start() for p in w.of(K2)]
    return w.lost()


def shared(net):
    """The fallen place of a in K2 files three false claims in the store of its machine. The place of d in K1 has no row yet."""
    w = joined(net, ((K1, "c"), (K2, "a")), S2="abc")
    w.p[K2, "a"].forget()
    w.p[K2, "a"].claims[w.desc(K2)] += [(j, H("false"), tr_of(w.pk)) for j in (1, 2, 3)]
    w.see(15)
    return w.lost()


def few(net, how):
    """Fewer than f + 1 true rows stand at sound places of the new committee when K1 erases. Fallen places add their claims: under a key of K1, on a list of seven, on two names, or one false claim in three rounds."""
    new = "abcdefg" if how == "sizes" else K2
    bad = dict(old=((K1, "a"), (new, "e")), sizes=((new, "e"), (new, "f"))).get(how, ((new, "e"),))
    w = joined(net, bad, [K0, K1, new, K3])
    [w.op[new, x].carry(w.op[K1, x]) for x in "abc"]
    S2 = dict(old="abe", sizes="abcef").get(how, "bce")
    made = [w.move(K1, "bcd", new, S2, w.name, w.pk, write=False) for _ in range((how == "names") + (how != "again"))]
    for p in w.of(new):      # the confirmations reach b only, and for a second sharing c only
        p.ram = {n: x for n, x in p.ram.items() if n == made[p.name == "c" and how == "names"] and p.name in ("bc" if how == "names" else "b")}
        p.write()
    for h in (15, 16, 17):
        w.see(h)
        w.asks(w.of(K1), lie=None if how == "names" else claiming(w, new, made and made[0] or None))
    return w.lost()


def spaced(net, bad):
    """As joined, with requests to one list at a time and a block apart, so that no rate refuses them however rates are kept."""
    w = World(net, PLAN)
    [w.fall(*x) for x in bad]
    w.launch(K1, only=[K1]).see(9), w.join(K2, K1, [K1])
    return w


def starved(net, how, move=True, rounds=16):
    """The sound place of c in K2, or of d in K1, has missed the resharing, and asks in each block from 16 on, by default up to the end of the chain. True if it has no row then. move=False leaves out the move."""
    if how == "older":
        w = begun(net, (), S2="abc")
        u, name = w.p[K1, "d"], w.name
    else:
        w = (spaced if how in ("place", "machine") else joined)(net, ((K1, "c"),) * (how in ("place", "junk", "copy", "turned")))
        u, name = w.p[K2, "c"], w.move(K1, "abd", K2, "abe", w.name, w.pk)
    assert name
    old = {j: u.ask(w.desc(K2), j) for j in (1, 2, 4) if how == "replay"}
    late = [{j: u.ask(w.desc(K2), j) for j in (1, 2, 4)} for _ in range(6 * (how == "late" and move))]
    for h in range(16, 16 + rounds):
        w.see(h)
        for j, q in ((j, q) for j in (1, 2, 4) for q in w.holder(w.lists[K2][j - 1][1]) if how in ("place", "link", "replay") and move):
            if how == "link":      # a request in the name of u, with a ciphertext of the network's own and the number of the last request that u sent
                m = dict(req=dict(ct=net.encaps(q.keys.ek, net.rng.bytes(32))[0], order=u.keys.sent, on=(dsc(w.desc(K2)),), cells=(), sheets=()), asker=(dsc(w.desc(K2)), 3), proof=net.rng.bytes(32))
            elif how == "place":      # a request of the fallen place of c in K1
                m = (c := w.p[K1, "c"]).ask(w.desc(K2), j)
                m.update(req=(req := dict(m["req"], on=(dsc(w.desc(K2)),))), proof=net.sign(c.keys.sk, "ask", *m["asker"], q.keys.ek, req))
            else:      # a recorded request of u
                m = old[j]
            q.answer(**m)
        if how == "machine" and move:
            w.asks([u], [K3])
        for j, m in late.pop(0).items() if late else ():      # a request that was held back comes once, just ahead of the new one
            [u.take(**a) for q in w.holder(w.lists[K2][j - 1][1]) if (a := q.answer(**m))]
        if how in ("copy", "turned") and move:      # the fallen place of c in K1 signs each request under its own line and hands it in first, and may hand on the answer
            c = w.p[K1, "c"]
            for j, q, m in [(j, q, u.ask(w.desc(K2), j)) for j in (1, 2, 4) for q in w.holder(w.lists[K2][j - 1][1])]:
                a = q.answer(req=m["req"], asker=(dsc(c.desc), c.i), proof=net.sign(c.keys.sk, "ask", dsc(c.desc), c.i, q.keys.ek, m["req"]))
                w.hand([(u, a)] * (how == "turned") + [(u, q.answer(**m))])
            continue
        if how == "junk" and move:      # the fallen place of c in K1 puts bytes of its own before each true answer
            held = w.asks([u], [K2], hold=True)
            [u.take(**dict(a, tag=(x := net.rng.bytes(32)), proof=net.sign(w.p[K1, "c"].keys.sk, "answer", a["id"], a["body"], x, a["asker"]))) for _, a in held if a], w.hand(held)
            continue
        w.asks([u], [K2] if how == "machine" else None)
    return not w.holds(u, name)


def repeated(net, rounds=3):
    """The network hands in the newest request to each line a second time, just ahead of the new one, and delivers each answer. True if the sound place of c in K2 lacks its row after these rounds."""
    w = joined(net, ())
    u, K, q = w.p[K2, "c"], w.desc(K2), {1: w.p[K2, "a"], 2: w.p[K2, "b"], 4: w.p[K2, "e"]}
    w.see(9)
    last = {j: u.ask(K, j) for j in q}
    w.hand([(u, q[j].answer(**last[j])) for j in q])
    name = w.move(K1, "abd", K2, "abe", w.name, w.pk)
    assert name and not u.open
    for h in range(16, 16 + 2 * rounds, 2):
        w.see(h)
        new = {j: u.ask(K, j) for j in q}
        w.hand([(u, q[j].answer(**m)) for j in q for m in (last[j], new[j])])
        last = new
    return not w.holds(u, name)


def reordered(net, rounds=6):
    """The network holds six rounds of true answers from before the resharing, and later hands one behind each new answer of the same line while it has any."""
    w = joined(net, ())
    u, held = w.p[K2, "c"], []
    for h in range(9, 15):
        w.see(h), held.append(w.asks([u], [K2], hold=True))
    name = w.move(K1, "abd", K2, "abe", w.name, w.pk)
    assert name
    for h in range(16, 16 + rounds):
        w.see(h)
        new = w.asks([u], [K2], hold=True)
        w.hand([x for pair in zip(new, held.pop()) for x in pair] if held else new)
    return not w.holds(u, name)


def staggered(net):
    """At 5 of 7 three sound holders first answer in three blocks in a row, and then all messages flow. The rate of cells keeps their cells in different rounds."""
    new = "abcdefg"
    w = joined(net, ((new, "e"), (new, "f")), [K0, K1, new, new, new, new])
    u, name = w.p[new, "g"], w.move(K1, "abc", new, "abcef", w.name, w.pk)
    assert name
    w.see(16), w.asks([u], [new])
    for h in range(17, 40):
        w.see(h), w.asks([u], [new], mute=w.of(new, "ef" + "abc"[h - 16:]))
    return not w.holds(u, name)


def foreign_cell(net):
    """A fallen place of K2 asks a holder in K1 for a cell, which joins the row of the fallen place of K1."""
    w = joined(net, ((K1, "c"), (K2, "b")))
    q, x = w.p[K1, "a"], w.p[K2, "b"]
    m = x.ask(w.desc(K1), 1)
    req = dict(m["req"], cells=(w.name,))
    q.answer(req=req, asker=m["asker"], proof=net.sign(x.keys.sk, "ask", *m["asker"], q.keys.ek, req))
    return w.shows()


def third(net, rounds=3):
    """At 5 of 7 the holders are a, b and d, where d lies outside the set of the resharing. True if a sound place lacks its row after these rounds."""
    new = "abcdefg"
    w = joined(net, ((new, "e"), (new, "f")), [K0, K1, new, new, new, new])
    name = w.move(K1, "abc", new, "abcef", w.name, w.pk, write=False)
    [p.write() for p in w.of(new, "ab")], [p.ram.clear() for p in w.of(new)]      # the confirmations reach a and b only
    for h in (16, 20):
        w.see(h), w.asks(w.of(new, "d"), [new])
    assert w.holds(w.p[new, "d"], name)
    for h in range(24, 24 + 4 * rounds, 4):
        w.see(h), w.asks(w.of(new, "abcdg"), [new], mute=w.of(new, "ef"))
    return not all(w.holds(p, name) for p in w.of(new, "abcdg"))


def false_sheet(net, how):
    """The fallen place of a hands d a sheet with another offset, under the true name or under a name of its own. True if d stores a share that is not the true one."""
    w = begun(net, ((K1, "a"),), S2="abc")
    a, u = w.p[K1, "a"], w.p[K1, "d"]
    sheet = dict(a.disk[w.name]["sheet"], offset=a.disk[w.name]["sheet"]["offset"] + 1)
    name = w.name if how == "name" else H(sheet)
    lie = lambda p, q, m: w.claim(q, p, m, [(dsc(w.desc(K1)), name, tr_of(w.pk))], {name: sheet}, {name: w.I.seal(p.keys.ek, [at(a.disk[w.name]["row"], p.i)])})
    for h in (9, 10, 11, 12):
        w.see(h), w.asks([u], [K1], lie)
    true = a.disk[w.name]["sheet"]["offset"] + w.I.made[sheet["rid"]][u.i][0]
    return any(x["sheet"]["offset"] + x["row"][0] != true for x in u.disk.values())


def before_vote(net, how):
    """The key moves to K2 before K2 votes, and each list hears the claims of the other. Nobody falls. In the last two plays the chain then replaces K2 by K3, and the places of K2 stop or stay."""
    w = spaced(net, ()) if how == "own" else joined(net, (), [K0, K1, K1, K3], after={1: K2})
    name = w.move(K1, "abc", K2, "abce", w.name, w.pk)
    assert name and not w.lost()
    w.see(9, w.of(K2) * (how != "own")), w.asks(w.of(K1), [K2])
    w.see(10), w.see(15)
    if how == "other":      # K2 never votes, so it has no trigger, and Theorem 10 lets its places stop
        [p.disk.clear() for p in w.of(K2)]
    if how == "stays":      # True if no resharing to K3 is admitted, from either list
        [w.op[K3, p.name].carry(w.op[k, p.name]) for k in (K1, K2) for p in w.of(K3) if (k, p.name) in w.op]
        w.see(16), w.join(K3, K1)
        return not any(w.move(k, k, K3, S2, n, w.pk) for k, n in ((K1, w.name), (K2, name)) for size in (4, 3) for S2 in combinations(K3, size))
    return w.lost()


def leaver(net, how):
    """The last block names c and d no more, and the key has not moved. They erase on the claims of their own committee, or stop on a word to leave."""
    w = begun(net, ((K1, "a"),), [K0, K1, K3, K3])
    w.see(15), w.asks(w.of(K1))
    [p.leave() for p in w.of(K1, "cd") if how]
    return w.lost()


def left_over(net, how):
    """A superseded place keeps a row, after a crash inside the erasure or from a write that comes late."""
    w = joined(net, (), S2="abc" if how == "late" else None)
    d = w.p[K1, "d"]
    d.crash = how == "crash"
    w.move(K1, "abc", K2, "abce", w.name, w.pk)
    w.see(15)
    cells, claims = w.asks([d], [K1], hold=True), w.asks([d], [K2], hold=True)      # cells for a repair, then claims that erase
    [d.take(**a) for _, a in cells if a]
    pending = dict(d.ram)      # the write of the repaired row has begun, and ends after the erasure
    assert pending or how == "crash"
    [d.take(**a) for _, a in claims if a], d.write(pending)
    for h in (16, 17, 18):
        w.see(h), w.asks([d])
    return d.keys.gone and bool(d.disk)


A, B = "abcdefg", "abcdefg2"


def seven(net, bad):
    w = joined(net, bad, [K0, A, B, B])
    return w, Lead(w.p[B, "b"])


def points(w, lead, run, k, W, lie=False):
    c = [int(x) for x in w.net.rng.integers(1, PRIME, 4)]
    good = [p.i for p in w.of(k, W) if not p.corrupt]
    sent = [send(p, lead, run, p.i, ("point", (c[0] + c[1] * p.i + c[2] * p.i ** 2 + (lie and p.corrupt) * c[3] * (p.i - good[0]) * (p.i - good[1])) % PRIME)) for p in w.of(k, W)]
    return sent


def framed_in(w, lead, k): return any(not p.corrupt and p.i in lead.named(w.desc(k)) for p in w.of(k))


def stale(net, how):
    """One entry with no fallen place behind it lowers the threshold, and two cheaters at 5 of 7 have the third honest signer named."""
    w, lead = seven(net, ((A, "a"), (B, "f"), (B, "g")))
    if how == "name":
        lead.take(**send(w.p[A, "a"], lead, lead.begin(w.desc(A), w.desc(B)), 1, ("noise",)))      # a true finding on the place of a in the other list
    else:
        lead.leave_out(K=w.desc(B), j=1)
    run = lead.begin(w.desc(B))
    [lead.take(**m) for m in points(w, lead, run, B, "cdefg", True)]
    lead.decode(run)
    return not w.p[B, "e"].corrupt and 5 in lead.named(w.desc(B))


def blamed(net, how):
    """Two lists of seven have the same names, and the places of a in the first and of g in the second have fallen. True if an honest coordinator names an honest place."""
    w, lead = seven(net, ((A, "a"), (B, "g")))
    k = A if how in ("side", "number", "refusal") else B
    lead = Lead(w.p[A, "d"]) if how in ("number", "refusal") else lead
    run = lead.begin(w.desc(k), w.desc(B if how == "side" else k))
    if how == "side":
        lead.take(**send(w.p[B, "g"], lead, run, 128 + 7, ("noise",)))
    if how == "outside":
        lead.hear(K=w.desc(B), j=1)
    if how == "link":
        lead.take(**send(w.p[A, "a"], lead, run, 1, ("noise",)))
    if how in ("invitation", "reply", "old party"):      # the coordinator is the place of a in the second list, and the fallen place of a in the first signs in its name
        k = A if how == "old party" else B
        lead, tag, c, sk = Lead(w.p[B, "a"]), net.rng.bytes(32), w.p[k, "c"], w.p[A, "a"].keys.sk
        run = lead.begin(w.desc(k), w.desc(B))
        m = c.channel(**lead.invitation(run, 3, *([] if how == "reply" else [sk, (1, 2, 3, 4, 5)])))
        if how == "reply":
            m = c.reply(run=run, tag=tag, sig=net.sign(sk, "reply", run, 3, tag))
        if m:
            lead.take(**send(c, lead, run, 3, m))
    if how in ("rank", "own rank"):      # a fallen line invites under its own link key, with the name of the honest run
        k, x = (B, "g") if how == "rank" else (A, "a")
        run, c, q = lead.begin(w.desc(k), w.desc(B)), w.p[k, "c"], w.p[k, x]
        if m := c.channel(run=run, move=False, invited=(1, 2, 3, 4, 5), lead=q.i, sig=net.sign(q.keys.sk, "invitation", run, 3, False, (1, 2, 3, 4, 5))):
            lead.take(**send(c, lead, run, 3, m))
    if how == "number":      # the network files the message of a new number under the old number of the same place
        lead.take(**dict(send(w.p[A, "b"], lead, run, 128 + 2, ("hash", H("cells"))), number=2))
    if how == "run":      # the network hands in a point of an earlier run first
        old = points(w, lead, lead.begin(w.desc(B)), B, B)[0]
        [lead.take(**m) for m in [dict(old, run=run)] + points(w, lead, run, B, B)]
        lead.decode(run)
    if how == "refusal":
        c = w.p[A, "c"]      # its view lags
        if m := send(c, lead, run, 3, c.approve(nonce=w.run("batch", A, "bcdef", name=w.name)[1][c, "old"], height=15)):
            lead.take(**m)
    return framed_in(w, lead, k)
