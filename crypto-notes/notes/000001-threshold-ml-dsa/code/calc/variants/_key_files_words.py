"""Plays for key_files_toy.py on the words of an operator: the channel, births, approvals, takes and acts by hand."""
from _key_files_flows import *


def three(w, cheat=False, **k):
    hs = hosts(w, 3)
    return hs, first(w, hs[:2] + [None] if cheat else hs, **k)


def strangers(A, n=3): return Com(A.w, [None] * n, 2, A.desc["number"] + 1, A.key, design=A.key[1], fit=False)


def false_word(w):
    """The coordinator writes approvals toward a list of its own."""
    hs, A = three(w)
    Z = strangers(A)
    for h, i in A.p.values():
        h.told(start=h.life, count=99, word="approve", args=dict(at=i, tag=A.tag[h, i], role="give", key=A.key, desc=Z.desc, source=A.desc, name=None, data=None, file=None), tag=b"")
    reshare(A, Z, approve=False)
    return shows(w, A.key)


def late_word(w):
    """Two heads fail and heal in turn. The word that closes the first comes after two more starts."""
    hs, A = three(w)
    words = []
    for j in (1, 2):
        h, i = A.p[j]
        h.disk.bad["head", i] = None
        restart(h)
        q = h.op.ask()
        words.append((h, must(h.op.closing(at=i, desc=A.desc, j=j, key=A.key, answers=A.answers(q)))))
        if j == 1:
            restart(h)
    h, i = A.p[1]
    h.disk.bad["head", i] = None
    restart(h)
    [h.told(**m) for h, m in reversed(words)]
    A.fault(2)
    restart(*hs)
    return lost(w, A.key)


def again(w):
    """The word for a birth comes again until the host is full."""
    hs, A = three(w)
    m = hs[0].op.say("birth", purpose="generate", key=(None, "A"), number=0, note=None, file=None)
    [hs[0].told(**m) for _ in range(3)]
    return not hs[0].op.do("birth", purpose="move", key=A.key, number=1, note=None, file=A.file)


def race(w, how):
    """An operator says a birth and then a word on an open place. The timer of this place comes first, and the birth takes its position."""
    hs, A = three(w)
    Y, g = first(w, hosts(w, 2, "y")), hosts(w, 1, "g", 1)[0]
    P = target(Y, [g] + hosts(w, 1, "p"))
    birth, word = g.op.say("birth", purpose="move", key=A.key, number=1, note=None, file=A.file), None
    if how == "give up":
        word = g.op.say("give_up", at=0, tag=P.tag[g, 0])
    if how == "message":
        word = g.op.say("message", at=0, tag=P.tag[g, 0], key=Y.key, hash=P.hash, context="app", message=b"m")
    g.timer(at=0), g.finish()
    i, ek, vk = g.told(**birth)
    g.op.mine[ek, vk] = (i, A.key, None)
    B = Com(w, [(g, i, (ek, vk)), hosts(w, 1, "n")[0], None], 2, 1, A.key, A.file)
    g.told(**word), g.finish()
    if how == "give up":
        return not all(B.approve("take", None, A).values())
    reshare(A, B), must(B.end(b"r"))
    return bool(B.sign(("0", "app", b"m"), [1]))


def unborn(w):
    """An operator approves a message at an open place of a key generation. The place signs it under the key that comes."""
    K = Com(w, hosts(w, 2) + [None], 2)
    K.approve(), K.message("app", b"m", [1])
    generate(K, approve=False), must(K.end(b"g"))
    return bool(K.sign(("0", "app", b"m"), [1]))


def given_open(w):
    """Operators approve a move to strangers at the open places of a key generation. The approval serves the key that comes."""
    K = Com(w, hosts(w, 3), 2)
    Z = strangers(K)
    K.approve(), K.approve("give", None, Z)
    generate(K, approve=False), must(K.end(b"g"))
    Z.key = K.key
    reshare(K, Z, approve=False)
    return shows(w, K.key)


def install(w):
    hs, A = three(w)
    [h.op.do("install", size=4) for h in hs[:2]]
    return lost(w, A.key)


def retired(w, how):
    """Hosts retire and their disks are thrown away, with a record born later or one that stood."""
    hs, A = three(w)
    new = hosts(w, 3, "n")
    if how == "size":
        hs[0].disk.bad["size",] = hs[1].disk.bad["size",] = (0, b"")
        restart(*hs)
    if how in ("record", "size"):
        hs[1].disk.bad["head", 0] = None
        restart(hs[1]) if how == "record" else None
        for h in hs[:2]:
            h.gone = bool(h.op.do("retire"))
        return lost(w, A.key)
    if how == "soft":
        for h in new[:2]:
            h.disk.fail.add(("flag",)), h.op.do("retire"), restart(h)
            must(h.disk.read(("flag",)) == "retired")
        restart(*new, power=True)
    else:
        [must(h.op.do("retire")) for h in new[:2]]
    if how == "unread":
        new[0].disk.bad["flag",] = new[1].disk.bad["flag",] = None
        restart(*new)
    B = move(A, new)
    hand(B.file, hs)
    new[0].gone = new[1].gone = True
    return lost(w, A.key)


def top(w, how):
    """A number that no later move can pass."""
    hs = hosts(w, 3)
    A = first(w, hs, number=TOP) if how == "first" else move(first(w, hs), hs, step=TOP)
    hand(A.file, hs)
    return not hosts(w, 1, "n")[0].op.do("birth", purpose="move", key=A.key, number=TOP, note=None, file=A.file)


def no_file(w):
    """The key moves while a place of its key generation is stalled."""
    hs = hosts(w, 3)
    A = Com(w, hs, 2)
    generate(A), A.store(b"g", [1, 2])
    A.file = None
    B = move(A, hosts(w, 3, "n"))
    hand(B.file, hs)
    return stale(w, hs[2], B.file)


def slow(w, how):
    """A slow host is born, or approves, below a file that it has taken."""
    hs, A = three(w)
    s, new = hosts(w, 1, "s")[0], hosts(w, 3, "n")
    early = target(A, [s] + hosts(w, 2, "e"), step=2) if how == "no hash" else None
    while True:
        C = target(A, new, step=2)
        if not early or C.hash > early.hash:
            break
        C.give_up()
    reshare(A, C), must(C.end(b"r"))
    if how == "cut":
        B = target(A, [s] + hosts(w, 2, "e"))
        reshare(A, B, b"b")
        s.disk.cut.add(("head", B.p[1][1]))
    hand(C.file, [s]), idle(w, s, C.file)
    B = target(A, [s] + hosts(w, 2, "e")) if how == "floor" else early or how == "cut" and B
    if how in ("bad", "floor", "no hash"):      # one failed read of the file at a start, under which no record is due
        s.disk.bad["file", A.key] = None
    if how == "list":
        s.disk.bad["list",] = None
    if how == "other":
        Y = first(w, hosts(w, 2, "y"))
        hand(Y.file, [s])
        s.disk.other["file", A.key] = ("file", Y.key)
    if how in ("bad", "floor", "no hash", "list", "other", "cut"):
        restart(s)
    if how == "remove":
        s.op.do("remove", key=A.key)
    if how == "lower":
        hand(A.file, [s])
    if how != "cut":
        reshare(A, B or target(A, [s] + hosts(w, 2, "e")), b"b")
    restart(s) if how in ("bad", "list", "other") else None
    return stale(w, s, C.file)


def over(w, how):
    """A birth takes the position of a record that stands."""
    hs, A = three(w)
    if how == "failing":
        hs[0].disk.bad["head", 0] = hs[1].disk.bad["head", 0] = None
        restart(*hs)
    Com(w, hs[:2], 2, **(dict(at=0) if how == "named" else {}))
    restart(*hs)
    return lost(w, A.key)


def late_dealt(w):
    """A host that holds a later file of a dealt key is born for the dealer."""
    hs = hosts(w, 3)
    D, K, words = dealt(w, hs)
    receive(K, D.deal(desc=K.desc, words=words)), must(K.end(b"d"))
    B = move(K, hs)
    hand(B.file, hs)
    L = Com(w, hs, 2, dealer=D)
    receive(L, must(D.deal(desc=L.desc, words=said(L, D))))
    return stale(w, hs[0], B.file)


def number(w):
    """Heads name a lower number than the description, from which design B reads the order."""
    hs, A = three(w, design="B")
    B = move(A, hosts(w, 3, "n"), step=5, named=3)
    hand(B.file, hs + B.hosts())
    return lost(w, A.key)


def twice(w, how):
    """One record stands for two parties of a key generation."""
    hs = hosts(w, 2)
    P = Com(w, hs, 2, fit=False)
    K = Com(w, [P.keys(1), P.keys(1), P.keys(2)], 2)
    for h in hs:
        h.op.listed.clear()
    w.line.update({P.desc["parties"][0][0]: (K.hash, 1), P.desc["parties"][1][0]: (K.hash, 3)})
    generate(K, who=[1, 3]), must(all(K.store(b"g", [1, 3]).values()))
    if how == "read":
        K.read(1)
        return shows(w, K.key)
    e = K.echoes(K.name, [1, 3])
    K.mark(sorted(e + [dict(e[0], j=2)], key=lambda x: x["j"]), [1, 3])
    must(K.filed([1, 3]))
    K.damage(3)
    return lost(w, K.key)


def sizes(w, how):
    """A threshold of 0, or a description that states how many places sign."""
    hs = hosts(w, 3)
    K = Com(w, hs[:2] + [None], 0, fit=False) if how == "zero" else Com(w, hs[:1] + [None], 2, design="B", more=dict(plus=2), fit=False)
    generate(K), must(all(K.store(b"g").values()))
    K.message("app", b"m")
    K.sign(("0", "app", b"m"), crowd=K.all)
    return w.fixes() > 0


def other_design(w):
    """The key moves to a committee of another design, on a file that an application had signed."""
    hs, A = three(w)
    f, m = forged(A, "B", 1)
    A.message(m[1], m[2])
    f["sig"] = must(A.sign(m))
    B = Com(w, hosts(w, 3, "n"), 2, 2, (A.key[0], "B"), f, "B")
    B.approve("take", None, A), A.approve("give", None, B)
    reshare(A, B, approve=False, dealers=A.good), must(B.end(b"r"))
    hand(B.file, hs)
    return signs(A)


def second_list(w):
    """The same keys stand in two descriptions. After the run to threshold 3 two places are read, and place 3 alone decides on the run to threshold 2."""
    hs, A = three(w)
    B = target(A, hosts(w, 3, "n"), fit=False)
    C = Com(w, [B.keys(j) for j in B.all], 3, 1, A.key)
    reshare(A, C, b"c"), C.read(1), C.read(2)
    B.sk = {j: w.sks[B.desc["parties"][j - 1][1]] for j in (1, 2)}      # the keys that were read
    reshare(A, B, who=[3])
    return shows(w, A.key)


def other_key(w):
    """Places that were born for another key join a move of this key."""
    hs, A = three(w)
    Y = first(w, hosts(w, 2, "y"))
    B = target(Y, hosts(w, 3, "n"))
    B.approve("take", None, A, key=A.key), A.approve("give", None, B)
    B.key = A.key
    reshare(A, B, approve=False)
    C = move(A, hosts(w, 3, "c"), step=2)
    hand(C.file, B.hosts())
    return stale(w, B.hosts()[0], C.file)


def reuse(w):
    """Places take the values of a move and then store a generated key."""
    hs, A = three(w)
    B = target(A, hosts(w, 3, "n"))
    reshare(A, B)
    B.approve(key=A.key)
    load = must(w.generate(named("generate", None, B, b"g"), B.desc, {j: h.begin(at=i, rid=b"g", kind="generate", target=B.hash, crowd=None) for j, (h, i) in B.p.items()}))
    B.hear(b"g", load), B.store(b"g")
    C = move(A, hosts(w, 3, "c"), step=2)
    hand(C.file, B.hosts())
    return stale(w, B.hosts()[0], C.file)


def meant(w, how):
    """Operators give a key up to strangers. The approval serves another key on the same hosts."""
    hs, A = three(w)
    Y = first(w, hs)
    Z = strangers(Y)
    w.keyvars.remove(next(iter(w.val[Y.key[0]].c)))
    for j, (h, i) in Y.p.items():
        K = Y if how == "place" else A
        h.op.do("approve", at=K.p[j][1], tag=K.tag[K.p[j]], role="give", key=Y.key, desc=Z.desc, source=Y.desc, name=None, data=None, file=None)
    Z.key = A.key
    reshare(A, Z, approve=False)
    return shows(w, A.key)


def misdirected(w):
    """Operators approve a message for one key. The word names the place of another."""
    hs, A = three(w)
    Y = first(w, hs)
    A.message("app", b"m", key=Y.key, hash=Y.hash)
    return bool(A.sign(("0", "app", b"m")))


def unasked(w, how):
    """A message has no approval, or one at the places of another key on the same hosts."""
    hs, A = three(w)
    first(w, hs).message("app", b"m") if how == "place" else None
    return bool(A.sign(("0", "app", b"m")))


def back(w):
    """Operators approve a move to strangers and take the approval back after the begin."""
    hs, A = three(w)
    Z = strangers(A)
    A.approve("give", None, Z), A.each(None, lambda h, i: h.begin(at=i, rid=b"r", kind="give", target=Z.hash, crowd=A.all))
    A.each(None, lambda h, i: h.op.do("back", at=i, tag=A.tag[h, i], role="give", target=Z.hash))
    A.each(None, lambda h, i: h.deal(at=i, rid=b"r", joins=Z.join(b"r", "take", None, A)))
    return shows(w, A.key)


def undead(w, how):
    """A closed place begins, is marked or adds a part before its wipe ends."""
    hs, A = three(w)
    B = target(A, hosts(w, 3, "n"))
    reshare(A, B), B.store(b"r")
    e, (h, i) = B.echoes(B.name), B.p[1]
    h.begin(at=i, rid=b"s", kind="sign", target=None, crowd=[1, 2])
    C = move(A, hosts(w, 3, "c"), step=2)
    hand(C.file, [h], finish=False)
    if how == "add":
        h.add(at=i, rid=b"s", part="keys", value=w.sks[B.desc["parties"][0][0]])
    h.part(h.closing[0])
    if how == "begin":
        h.begin(at=i, rid=b"t", kind="sign", target=None, crowd=[1, 2])
    if how == "mark":
        B.mark(e, [1])
    return stale(w, h, C.file)


def cut_store(w):
    """A store is cut between share and head. The open place begins a session on this share, stores another in a retry, and signs both reports."""
    hs, A = three(w)
    B = target(A, hosts(w, 2, "n") + [None])
    reshare(A, B)
    name, (h, i) = B.name, B.p[1]
    h.disk.cut.add(("head", i)), B.store(b"r", [1]), restart(h)
    h.begin(at=i, rid=b"x", kind="sign", target=None, crowd=[1, 3])
    reshare(A, B, b"s")
    f = must(B.end(b"s"))
    h.sign(at=i, rid=b"x", message=None)
    return f["name"] != name and w.combine(A.key[0], name, signed("A", B.hash, 1, name, A.key[0], A.name)) and fair(w, A.key)


def other_name(w, how="hand"):
    """Place 3 of the target was read and stored another sharing. It answers truly. A second place dies before the file is handed, or its head fails for a time after it."""
    hs, A = three(w)
    for h in hs:
        h.op.keys[A.key] = {A.hash}
    B = target(A, hosts(w, 3, "n"))
    reshare(A, B)
    name = B.name
    reshare(A, B, b"s"), B.store(b"r", [1, 2]), B.store(b"s", [3]), B.read(3), B.fault(3)
    B.mark(B.echoes(name, [1, 2]) + [dict(j=3, sig=w.sign(w.sks[B.desc["parties"][2][1]], *hs[0].string("stored", name, 3)))], [1, 2])
    f = must(B.filed([1, 2], name))
    fair(w, A.key), B.damage(2) if how == "hand" else None
    for h in hs:
        h.op.hand(file=f, desc=B.desc, answers=B.answers(h.op.ask())), h.finish()
    if how == "hand":
        return lost(w, A.key, [B])
    h, i = B.p[1]
    for _ in range(2):
        h.disk.bad["head", i] = None
        restart(h)
    h.told(**must(h.op.closing(at=i, desc=B.desc, j=1, key=A.key, answers=B.answers(h.op.ask())))), h.finish()
    return lost(w, A.key)


def dead(w, how, liar=False):
    """A target dies before its file comes to the old hosts. Operators follow (D2)."""
    loose = how.endswith("zero")      # design B, which does not sign the number beside the description
    hs = hosts(w, 3 + loose)
    [h.op.look() for h in hs if how == "early"]
    A, new = first(w, hs, design="B" if loose else "A"), hosts(w, 3 + loose, "n")
    for h in hs:
        h.op.keys[A.key] = {A.hash}
    if how == "rogue":      # places for a false dealer of this key, born by a slip
        L = Dealer(w, "A", True, A.key[0])
        F = Com(w, new, 2, dealer=L, fit=False)
    B = move(A, new[:2] + [None] if liar else new[:1] + new[:2] if how == "twin" else new)
    if how == "rogue":
        receive(F, L.deal(desc=F.desc, words=[], name=B.name)), F.store(b"d")
    old, file = B.answers(b"old"), dict(B.file, **dict(number=0) if loose else {})
    if how in ("size", "listing", "full"):      # the number or the list fails for good at two hosts
        for h in new[:2]:
            (h.disk.full if how == "full" else h.disk.dead).add(("list",) if how == "listing" else ("size",))
        restart(*new), B.fault(1, 2)
    else:
        [B.damage(j) for j in B.good[how in ("repeat", "twin"):]]
    for j, (h, i) in A.p.items():
        if how == "source":
            target(A, [h], T=1, step=2, fit=False).approve("take", None, B, file=B.file), h.finish()
            continue
        q, desc = h.op.ask(), B.desc
        got = B.answers(q)
        more = dict(shown=B.file) if how.endswith("shown") else {}      # the coordinator answers a request for the held file
        if how.startswith("birth"):
            h.op.naming(purpose="move", key=A.key, number=w.now, note=None, file=file, desc=desc, answers=got, **more), h.finish()
            continue
        if how == "old":
            got = old
        if how == "repeat":
            got = got[:1] * 2
        if how == "liar":
            got = [B.lie(k, q) for k in B.all]
        if how in ("strangers", "empty"):      # corrupt operators of another named list state key, name and hash of the file, or a list asks for no answer
            Z, said = strangers(A), (q, A.key, B.name, True, B.hash)
            desc, got = Z.desc, [dict(j=k, by=Z.liar.vk, more=said, sig=Z.liar.sig("answer", Z.hash, k, *said)) for k in Z.all]
            desc, got = (dict(desc, T=0), []) if how == "empty" else (desc, got)
        h.op.hand(file=file, desc=desc, answers=got, **more), h.finish()
    return lost(w, A.key, [B])
