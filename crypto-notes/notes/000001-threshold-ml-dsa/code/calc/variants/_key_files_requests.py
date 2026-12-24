"""Plays for key_files_toy.py on requests of the coordinator, files, reads from disk, the dealer, operators and outsiders."""
from _key_files_words import *


def unapproved(w):
    hs, A = three(w)
    Z = strangers(A)
    reshare(A, Z, approve=False, desc=Z.desc)
    return shows(w, A.key)


def lower(w):
    """A move to a lower number. The file of the source then erases the new committee."""
    hs, A = three(w)
    B = move(A, hosts(w, 3, "n"), step=5)
    C = move(B, hosts(w, 3, "c"), step=-2, file=A.file)
    hand(B.file, C.hosts()), hand(C.file, B.hosts())
    return not signs(C)


def weak(w, how):
    """A session on bytes that are not those of the store shows a point beside one cheater."""
    hs = hosts(w, 3)
    A = first(w, [hs[0], hs[0], None] if how == "part" else hs[:2] + [None])
    h, i = A.p[1]
    more, crowd = {}, [1, 2, 3]
    if how == "share":      # one bad read
        h.disk.bad["share", i] = (dict(h.disk.d["share", i][0], point=Lin(0)), b"")
    if how == "part":
        h.disk.other["share", i] = ("share", A.p[2][1])
    if how == "damage":
        h.disk.bad["data", A.key, H(w.data[A.key[0]])] = b"spoiled"
    if how in ("force", "drop", "drop failing"):      # the honest places stop signing
        a = ("data", A.key, H(w.data[A.key[0]]))
        for g, k in A.p.values():
            if how == "force":
                g.disk.full.add(a), g.restore(at=k, data=w.data[A.key[0]])
                continue
            if how == "drop failing":
                g.disk.bad["head", k] = None
                restart(g)
            g.op.do("drop", key=A.key, hash=a[2]), restart(g)
        return not signs(A)
    if how == "fill":
        return all(h.restore(at=i, data=A.key[0] + bytes([x])) for x in range(50))
    if how in ("named", "slot"):
        false, B = A.key[0] + b"false", target(A, hs)
        more = dict(data=H(false))
        B.approve("take", None, A, data=H(false)), B.join(b"r", "take", None, A)      # a slip of the operators
        B.each(None, lambda g, k: g.feed(at=k, rid=b"r", data=false, hash=H(w.data[A.key[0]])))
        if how == "slot":
            return not signs(A)
    A.message("app", b"m", [1])
    A.sign(("0", "app", b"m"), [1], crowd=crowd, begin=more)
    return shows(w, A.key)


def false_data(w, kind):
    """The coordinator brings false public data into a move."""
    hs, A = three(w)
    K = target(A, hosts(w, 2, "n") + [None]) if kind == "take" else Com(w, hosts(w, 2, "n") + [None], 2)
    if kind == "take":
        reshare(A, K, data=A.key[0] + b"false")
    else:
        K.approve()
        load = must(w.generate(named("generate", None, K, b"r"), K.desc, K.join(b"r", "generate")))
        K.hear(b"r", dict(load, data=load["pk"] + b"false"))
        K.key, K.name = (load["pk"], "A"), load["name"]
    K.end(b"r")
    return shows(w, K.key)


def false_hash(w, dealers):
    """The operators of the new places hold a false hash, and the coordinator brings data that have it. Sound places deal, or only a cheater."""
    hs, A = three(w, cheat=not dealers)
    B, false = target(A, hosts(w, 2, "n") + [None]), A.key[0] + b"false"
    B.approve("take", None, A, data=H(false)), A.approve("give", dealers, B)
    if not dealers:
        w.data[A.key[0]], true = false, w.data[A.key[0]]      # the cheater deals under the name of the false move
    reshare(A, B, dealers=dealers, approve=False, data=false)
    if not dealers:
        w.data[A.key[0]] = true
    B.end(b"r")
    return shows(w, A.key)


def few(w):
    """Design B signs among too few places."""
    hs = hosts(w, 3)
    A = first(w, hs + [None], design="B")
    A.message("app", b"m", [1])
    A.sign(("0", "app", b"m"), [1], crowd=[1, 4])
    return shows(w, A.key)


def early(w, how):
    """A file while too few sound places have stored. Party 3 of the new committee cheats."""
    hs, A = three(w, design="G" if how == "word" else "A")
    B = target(A, hosts(w, 2, "n") + [None])
    seen = reshare(A, B)
    (h, i), (g, k), sk = B.p[1], B.p[2], B.sk[3]
    name, more = B.name, {}
    if how in ("twice", "name", "on name", "runs"):
        reshare(A, B, b"s", approve=how != "runs")
        B.store(b"r", [1] if how != "twice" else None), B.store(b"s", [2] if how != "twice" else [])
    else:
        B.store(b"r", None if how in ("give up", "apart") else [1])
    mine = lambda j, n=name: dict(j=j, sig=w.sign(sk, *h.string("stored", n, j)))
    e = {"twice": lambda: B.echoes(name), "give up": lambda: B.echoes(name), "apart": lambda: B.echoes(name), "runs": lambda: B.echoes(name),
         "name": lambda: B.echoes(name, name=name), "echo": lambda: B.echoes(name, rid=b"r"),
         "on name": lambda: [dict(j=2, sig=g.echo(at=k), name=B.name), dict(mine(3), name=name)],
         "few": lambda: [mine(3)], "repeat": lambda: [mine(3), mine(3)], "key": lambda: [dict(mine(j), vk=B.desc["parties"][2][1]) for j in (2, 3)],
         "bytes": lambda: [dict(j=2, sig=b""), mine(3)], "label": lambda: [dict(j=2, sig=seen[2]), mine(3)], "none": lambda: [], "word": lambda: []}[how]()
    if how == "word":
        x, vk = w.pair("sig")
        h.mark(at=i, echoes=[], word=(vk, w.sign(x, "marked", A.key, B.hash, name)))
    else:
        B.mark(e, [1])
    if how == "twice":
        B.store(b"s", [2])
    if how == "give up":
        B.give_up([2])
    if how == "apart":
        g.begin(at=k, rid=b"a", kind="sign", target=None, crowd=[2, 3]), g.add(at=k, rid=b"a", part="share", value=dict(point=Lin(0), name=name, desc=B.desc, j=2, data=b""))
    hand(B.filed([1], name), hs)
    restart(*B.hosts(), power=True)
    return lost(w, A.key)


def shrunk(w):
    """A damaged page shortens the description at the mark."""
    hs, A = three(w)
    B = target(A, hosts(w, 3, "n") + [None])
    reshare(A, B), B.store(b"r", [1])
    B.damage(1, desc=dict(B.desc, parties=B.desc["parties"][:1]))
    B.mark([], [1])
    h, i = B.p[1]
    h.put(("share", i), dict(h.disk.d["share", i][0], desc=B.desc))
    hand(B.filed([1]), hs)
    return lost(w, A.key)


def false_echo(w, how):
    """Places 1 and 2 store two sharings. One bad read, or a read of the share of place 1 on the same host, makes place 2 echo the other name."""
    hs, A = three(w)
    new = hosts(w, 2, "n")
    B = target(A, (new if how == "bytes" else [new[0], new[0]]) + [None])
    reshare(A, B)
    name, (g, k) = B.name, B.p[2]
    reshare(A, B, b"s"), B.store(b"r", [1]), B.store(b"s", [2])
    if how == "bytes":
        g.disk.bad["share", k] = (dict(g.disk.d["share", k][0], name=name), b"")
    else:
        g.disk.other["share", k] = ("share", B.p[1][1])
    B.mark(B.echoes(name), [1])
    hand(B.filed([1], name), hs)
    return lost(w, A.key)


def retaken(w):
    """A second run begins after the stores and echoes, and place 2 is asked to store it."""
    hs, A = three(w)
    B = target(A, hosts(w, 2, "n") + [None])
    reshare(A, B), B.store(b"r")
    name, e = B.name, B.echoes(B.name)
    reshare(A, B, b"s"), B.mark(e, [1]), B.store(b"s", [2])
    hand(B.filed([1], name), hs)
    return lost(w, A.key)


def moved_in(w):
    """The session of one place writes its share into the record of another."""
    hs, A = three(w)
    new = hosts(w, 3, "n")
    B, L = target(A, new), target(A, new, step=9)
    L.approve("take", None, A)
    reshare(A, B)
    new[0].store(at=L.p[1][1], rid=b"r")
    C = move(A, hosts(w, 3, "c"), step=2)
    hand(C.file, new)
    return stale(w, new[0], C.file)


def unhashed(w):
    """A place with no approval is sent the run of a key generation."""
    K = Com(w, hosts(w, 3), 2)
    load = generate(K, who=[1, 2])
    K.p[3][0].begin(at=0, rid=b"g", kind="generate", target=K.hash, crowd=None, desc=K.desc), K.hear(b"g", load, [3])
    return K.store(b"g", [3])[3]


def garbled(w):
    """The secrets of an open place read as zeros once, at the begin of a dealing. One disk is then damaged."""
    D, K, words = dealt(w, hosts(w, 3))
    loads, (h, i) = D.deal(desc=K.desc, words=words), K.p[1]
    K.approve()
    h.disk.bad["secrets", i] = (dict.fromkeys(("dk", "sk", "ek", "vk"), bytes(32)), b"")
    K.join(b"d", "deal")
    [g.hear(at=k, rid=b"d", load=loads[j]) for j, (g, k) in K.p.items()]
    K.name = D.name_
    must(K.end(b"d")), K.damage(3)
    return lost(w, K.key)


def twin(w):
    """Approval and begin of place 2 each read the secrets of place 1 on the same host. One disk is then damaged."""
    hs = hosts(w, 2)
    D, K, words = dealt(w, [hs[0], hs[0], hs[1]])
    loads, a, b = D.deal(desc=K.desc, words=words), ("secrets", K.p[2][1]), ("secrets", K.p[1][1])
    hs[0].disk.other[a] = b
    K.approve()
    hs[0].disk.other[a] = b
    K.join(b"d", "deal")
    [g.hear(at=k, rid=b"d", load=loads[1 if j == 2 else j]) for j, (g, k) in K.p.items()]
    K.name = D.name_
    must(K.end(b"d")), K.damage(3)
    return lost(w, K.key)


def half_listed(w):
    """A description lists the signing key of place 1 beside a KEM key of the cheater. Its operator confirms it by a slip, and the others keep (D6). The dealers wait for this place to join."""
    hs, A = three(w)
    dk, ek = w.pair("kem")
    w.tell(dk)
    B = Com(w, hosts(w, 2, "n") + [None], 2, w.now, A.key, A.file, duty=True, fit=False, order=lambda ps: [(ek, ps[0][1])] + ps[1:])
    (g, i), words = B.p[1], B.confirms()
    words[0] = dict(j=1, by=g.op.vk, sig=g.op.sig("confirm", B.hash, 1))
    g.op.do("approve", at=i, tag=B.tag[g, i], role="take", key=A.key, desc=B.desc, source=A.desc, name=A.name, data=H(w.data[A.key[0]]), file=None, j=1)
    B.approve("take", [2], A, words=words), A.approve("give", None, B, words=words)
    reshare(A, B, approve=False)
    return shows(w, A.key)


def false_key(w):
    """Places are born for a true key under the note of a false dealer, which deals a key of its own."""
    pk, hs = w.key(True), hosts(w, 3)
    L = Dealer(w, "A", True, pk)
    L.key = (w.key(), "A")
    K = Com(w, hs, 2, dealer=L, fit=False)
    receive(K, L.deal(desc=K.desc, words=[])), K.store(b"d"), K.mark(K.echoes(K.name))
    f = dict(design="A", pk=pk, hash=K.hash, number=0, name=K.name, old=None, desc=None, sig=w.sign(w.gsk[pk], signed("A", K.hash, 0, K.name, pk)))
    return all(h.op.announce(key=(pk, "A"), file=f) == (pk, "A") for h in hs)


def other_hash(w):
    """Party 3 of the target is a place that was born for a false dealer of this key and was read. It stores the name of the target, answers truly, and a second place dies."""
    hs, A = three(w)
    for h in hs:
        h.op.keys[A.key] = {A.hash}
    new, L = hosts(w, 3, "n"), Dealer(w, "A", True, A.key[0])
    P, F = target(A, new[:2], fit=False), Com(w, [None, None, new[2]], 2, dealer=L, fit=False)
    B = Com(w, [P.keys(1), P.keys(2), F.keys(3)], 2, 1, A.key)
    w.line.update({p[0]: (B.hash, j) for j, p in enumerate(B.desc["parties"], 1)})
    B.read(3), B.fault(3)
    B.sk = {3: w.sks[B.desc["parties"][2][1]]}      # the key that was read
    reshare(A, B, who=[1, 2])
    receive(F, L.deal(desc=F.desc, words=[], name=B.name)), must(F.store(b"d")[3])
    B.store(b"r", [1, 2]), B.mark(B.echoes(B.name, [1, 2]), [1, 2])
    f, B.sk = must(B.filed([1, 2])), {}
    fair(w, A.key), B.damage(2)
    for h in hs:
        h.op.hand(file=f, desc=B.desc, answers=B.answers(h.op.ask())), h.finish()
    return lost(w, A.key, [B])


def false_file(w, how):
    """A file that no marked place formed reaches the hosts."""
    hs, A = three(w, design="B" if how in ("number", "list", "context") else "A")
    f, m = forged(A, "B" if how == "form" else None)
    if how == "report":
        f = A.filed(report=(f["hash"], TOP, b"n", A.key[0]))
    if how in ("form", "context", "whole"):
        A.message(m[1], m[-1], **(dict(whole=m) if how == "whole" else {}))
        f["sig"] = A.sign(m) or b""
    if how == "under":
        f["under"] = w.key(True)
        f["sig"] = w.sign(w.gsk[f["under"]], m)
    if how == "number":
        f = dict(A.file, number=TOP)
    if how == "list":
        f = dict(A.file, desc=dict(A.desc, number=TOP))
    if how == "key":
        Y = first(w, hosts(w, 2, "y"))
        f = move(Y, Y.hosts()).file
    if how == "own":
        A = move(A, hosts(w, 3, "n"))
        f, hs = A.file, hs + A.hosts()
    if how == "start":
        hand(A.file, hs)
        for h in hs:
            h.disk.bad["file", A.key] = f
        restart(*hs)
    else:
        hand(f, hs)
    return lost(w, A.key)


def renumbered(w):
    """The first file comes to the operators with another number, under the old signature. Its committee is whole."""
    hs, A = three(w)
    for h in hs:
        h.op.hand(file=dict(A.file, number=TOP), desc=A.desc, answers=A.answers(h.op.ask())), h.finish()
    return lost(w, A.key)


def old_shares(w):
    """A cheating dealer shifts the key. The old shares on the same hosts sign the report of the false sharing."""
    hs, A = three(w, cheat=True)
    B = target(A, hs[:2] + [None])
    reshare(A, B, dealers=[1], shift=1), B.store(b"r"), B.mark(B.echoes(B.name))
    r = (B.hash, 1, B.name, A.key[0], A.name)
    sig = A.sign(None, [1], string=signed("A", *r), sign=dict(of=B.p[1][1]))
    hand(sig and dict(A.file, hash=B.hash, number=1, name=B.name, old=A.name, sig=sig), hs)
    return lost(w, A.key)


def two_reports(w):
    """The request brings the name of the source into the report."""
    hs, A = three(w)
    B = move(A, hosts(w, 3, "n"))
    return bool(B.filed(old=b"other"))


def lines(w):
    """Two committees with one number both get files."""
    hs, A = three(w)
    B, C = move(A, hosts(w, 3, "n")), move(A, hosts(w, 3, "c"))
    hand(B.file, C.hosts()), hand(C.file, B.hosts())
    return signs(B) and signs(C)


def slow_dealt(w):
    """The first file of a dealt key reaches a place that has no hash yet."""
    hs = hosts(w, 3)
    D, K, words = dealt(w, hs, design="G")
    loads = D.deal(desc=K.desc, words=words)
    receive(K, loads, who=[1, 2]), K.store(b"d", [1, 2])
    K.each([1, 2], lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
    hand(K.filed([1, 2]), hs)
    receive(K, loads, who=[3])
    return not K.store(b"d", [3])[3]


def two_wipes(w, how):
    """A timer and the end of a key start two runs of step 7 on one head. The second comes back after a birth."""
    hs, A = three(w)
    Y = first(w, hosts(w, 2, "y"))
    new = hosts(w, 3, "n", 1)
    P, runs = target(Y, new), []
    P.approve("take", None, Y)
    for h, i in P.p.values():
        h.timer(at=i), h.op.do("end", key=Y.key, hash=P.hash)
        runs.append(h.closing.pop())
        [h.part(runs[-1]) for _ in range(1 if how == "stored" else 2)]
        h.closing = [r for r in h.closing if r is not runs[-1]]
        h.finish()
    if how == "stored":
        B = move(A, new)
        hand(B.file, hs)
        [h.part(r) for h, r in zip(new, runs)]
        return lost(w, A.key)
    B = target(A, new)
    reshare(A, B)
    h, i = B.p[1]
    h.timer(at=i), h.part(runs[0])
    return h.tell()[i]["word"] == "wiped" and ("secrets", i) in h.disk.d


def by_hand(w, how):
    hs, A = three(w)
    if how == "top":      # design B does not sign the number beside the description, and the hosts take the first file with a false one
        hs = hosts(w, 4, "b")
        A = first(w, hs, design="B")
        [must(h.op.hand(file=dict(A.file, number=TOP), desc=A.desc, answers=A.answers(h.op.ask())) is not None) for h in hs]
    K = first(w, hosts(w, 3, "y")) if how == "other" else A
    B, more = [], {}
    if how == "shown":      # a target has died, and the coordinator shows its file as held
        [h.op.enlist() for h in hs]
        B = [move(A, hosts(w, 3, "n"))]
        [B[0].damage(j) for j in B[0].all]
        more = dict(shown=B[0].file)
    for j in (1, 2):
        h, i = A.p[j]
        if how == "good":
            h.op.do("close", at=i)
        else:
            h.disk.bad["head", i] = None
    restart(*hs) if how != "good" else None
    for j in (1, 2) if how != "good" else ():
        h, i = A.p[j]
        h.op.reboot() if how == "forgot" else None
        q = h.op.ask()
        m = h.op.closing(at=i, desc=K.desc, j=j, key=K.key, answers=K.answers(q), **more)
        h.told(**must(m))
    [h.finish() for h in hs]
    return lost(w, A.key, B)


def misread(w, how):
    """A read at a start passes wrong bytes once."""
    hs, A = three(w)
    for h in hs[:2]:
        if how == "bytes":
            h.disk.bad["head", 0] = (dict(h.heads[0], word="wiped"), b"")
        else:
            h.disk.other["head", 0] = ("head", 3)
    restart(*hs), restart(*hs)
    return lost(w, A.key)


def soft(w):
    """The write of stored fails and reads as done. The echo leaves, and the power fails."""
    hs, A = three(w)
    B = target(A, hosts(w, 2, "n") + [None])
    reshare(A, B)
    g, k = B.p[2]
    g.disk.fail.add(("head", k))
    B.store(b"r"), restart(g), B.mark(B.echoes(B.name), [1])
    hand(B.filed([1]), hs)
    restart(g, power=True)
    return lost(w, A.key)


def soft_size(w):
    """The write of the number of positions fails at an install and reads as done. The power fails after a move to these hosts."""
    hs, A = three(w)
    new = hosts(w, 3, "n")
    for h in new[:2]:
        h.disk = Disk()
        h.clear(), h.disk.fail.add(("size",)), h.op.do("install", size=4), restart(h), restart(h)
        [h.op.do("close", at=i) for i in range(4)], h.finish()
    B = move(A, new)
    hand(B.file, hs + new)
    restart(*new, power=True)
    return not signs(B) and not signs(A)


def cut_birth(w):
    """A birth is cut between secrets and head."""
    hs, A = three(w)
    s = hosts(w, 1, "s")[0]
    s.disk.cut.add(("head", 0))
    s.op.do("birth", purpose="move", key=A.key, number=1, note=None, file=A.file)
    restart(s)
    return s.tell()[0]["word"] == "wiped" and ("secrets", 0) in s.disk.d


def false_deal(w, how):
    """A place stores a false share under the true name. One disk is then damaged."""
    hs = hosts(w, 3)
    D, K, words = dealt(w, hs)
    loads = D.deal(desc=K.desc, words=words)
    L = Dealer(w, "A", True, D.pk)
    loads[1] = loads[2] if how == "index" else L.deal(desc=K.desc, words=words, name=D.name_)[1]
    receive(K, loads), must(K.end(b"d"))
    K.damage(3)
    return lost(w, K.key)


def two_kinds(w):
    """Two places generate a key. The third was born for a dealer of the adversary, which sends junk under the name of their sharing. One disk is then damaged."""
    hs = hosts(w, 3)
    D = Dealer(w, "A", True, w.key(True))
    P, Q = Com(w, hs[:2], 2, fit=False), Com(w, hs[2:], 1, dealer=D, fit=False)
    K = Com(w, [P.keys(1), P.keys(2), Q.keys(1)], 2)
    w.line.update({p[0]: (K.hash, j) for j, p in enumerate(K.desc["parties"], 1)})
    true = generate(K, who=[1, 2])
    K.approve(who=[3], key=D.key), K.join(b"d", "deal", [3])
    hs[2].hear(at=K.p[3][1], rid=b"d", load=D.deal(desc=K.desc, words=[], name=true["name"])[3])
    K.store(b"g", [1, 2]), K.store(b"d", [3]), K.mark(K.echoes(K.name), [1, 2])
    must(K.filed([1, 2]))
    K.damage(1)
    return lost(w, K.key)


def false_mark(w):
    """A word in the name of the noted dealer, with no signature, before the others have stored."""
    hs = hosts(w, 2)
    D, K, words = dealt(w, hs + [None], design="G")
    receive(K, D.deal(desc=K.desc, words=words)), K.store(b"d", [1])
    K.each([1], lambda h, i: h.mark(at=i, echoes=[], word=(D.vk, b"")))
    return bool(K.filed([1]))


def spoken(w):
    """The dealer says a word for echoes in a design that has none, before the others have stored."""
    D, K, words = dealt(w, hosts(w, 2) + [None])
    receive(K, D.deal(desc=K.desc, words=words)), K.store(b"d", [1])
    K.each([1], lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
    must(K.filed([1])), K.give_up([2])
    return lost(w, K.key)


def dealer(w, how):
    """The dealer deals to a place that was born for something else, deals twice, or deals at a later number."""
    hs = hosts(w, 3)
    D = Dealer(w, "G")
    born, other = Com(w, hs[:2], 2, dealer=D, design="G", duty=True, fit=False), Com(w, hs[2:], 1, design="G", duty=True, fit=False)
    K = Com(w, [born.keys(1), born.keys(2), other.keys(1)], 2, dealer=D, design="G") if how in ("other", "silent") else Com(w, hs, 2, dealer=D, design="G")
    w.line.update({p[0]: (K.hash, j) for j, p in enumerate(K.desc["parties"], 1)})

    def run(K, rid, who, words):
        receive(K, must(D.deal(desc=K.desc, words=words)), rid, who), K.store(rid, who)
        K.each(who, lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
        K.file = must(K.filed(who))
    run(K, b"d", [1, 2], said(K, D, [1, 2] if how == "silent" else None))
    D.reboot() if how == "restart" else None
    if how in ("twice", "restart"):
        L = Com(w, hosts(w, 2, "l"), 2, dealer=D, design="G")
        run(L, b"e", None, said(L, D))
        hand(K.file, L.hosts()), hand(L.file, hs)
        return signs(K) and signs(L)
    if how == "later":
        L = Com(w, hosts(w, 2, "l") + [None], 2, 5, dealer=D, design="G")
        run(L, b"e", [1], said(L, D))
        hand(L.file, hs)
        return lost(w, K.key)
    B = move(K, hosts(w, 3, "n"))
    hand(B.file, hs)
    return stale(w, hs[2], B.file)


def unfit(w, how, design="G"):
    """The first dealing goes to a description that all operators confirm and the places refuse. One record is read, or a second try on new places follows and signs nothing."""
    D = Dealer(w, design)
    P = Com(w, hosts(w, 2 if how in ("keys", "size") else 3), 2, dealer=D, design=design, duty=True, fit=False)
    more = dict(number=dict(number=5), note=dict(note=None), design=dict(design="A"), zero=dict(T=0)).get(how, {})
    K = Com(w, [P.keys(j) for j in ([1, 1, 2] if how == "keys" else P.all)], 2, dealer=D, design=design, duty=True, more=more, fit=how == "keys")
    must(all(x["sig"] for x in K.confirms()))
    loads = D.deal(desc=K.desc, words=said(K, D))
    stored = loads and (receive(K, loads), any(K.store(b"d").values()))[1]
    if how in ("keys", "zero"):
        K.read(1)
        return shows(w, K.key)
    K.give_up()
    L = Com(w, hosts(w, 3, "l"), 2, dealer=D, design=design, duty=True)
    must(all(x["sig"] for x in L.confirms()))
    loads = D.deal(desc=L.desc, words=said(L, D))
    if loads:
        receive(L, loads, b"e"), L.end(b"e")
    return not stored and not signs(L)


def other_threshold(w):
    """The places approve a list at T = 2. The dealer is handed the same keys at T = 1, which no operator confirms. One record is read."""
    D, K, words = dealt(w, hosts(w, 3), design="G")
    K.approve()
    L = Com(w, [K.keys(j) for j in K.all], 1, dealer=D, design="G", duty=True, fit=False)
    D.deal(desc=L.desc, words=said(L, D))
    K.read(1)
    return shows(w, K.key)


def two_designs(w, how):
    """The dealer deals one key in two designs. The lines do not close each other, and an application of one approves a file of the other."""
    D, K, words = dealt(w, hosts(w, 3))
    receive(K, D.deal(desc=K.desc, words=words)), must(K.end(b"d"))
    D.key = (D.pk, "B")
    L = Com(w, hosts(w, 3, "l"), 2, dealer=D, design="B")
    receive(L, must(D.deal(desc=L.desc, words=said(L, D)))), must(L.end(b"d"))
    if how == "lines":
        hand(move(K, hosts(w, 3, "n")).file, K.hosts() + L.hosts())
        return signs(L)
    f, m = forged(K, "B")
    K.message(m[1], m[2])
    hand(dict(f, sig=K.sign(m)), L.hosts())
    return not signs(L)


def swapped(w, how):
    """The corrupt operator lists keys of its own for two honest parties, and the operators keep (D6)."""
    hs, A = three(w)
    new = hosts(w, 3, "n")
    P, Z = target(A, new, duty=True, step=w.now, fit=False), strangers(A, 2)
    B = Com(w, [None, None, P.keys(3)], 2, w.now, A.key, fit=False)
    w.ops[B.hash] = [h.op.vk for h in new]
    words = [dict(j=j, by=h.op.vk, sig=h.op.confirm(desc=B.desc, j=j)) for j, h in enumerate(new, 1)]
    if how == "liar":
        words[:2] = [dict(j=j, by=B.liar.vk, sig=B.liar.sig("confirm", B.hash, j)) for j in (1, 2)]
    if how == "notice":
        words[:2] = [dict(j=j, by=B.liar.vk, sig=B.liar.sig("confirm", B.hash, j)) for j in (1, 2)]
        [h.op.notice(hash=B.hash, ops=[B.liar.vk, B.liar.vk, new[2].op.vk]) for h in hs + new]
    reshare(A, B, words=words)
    return shows(w, A.key)


def relisted(w):
    """Place 1 is read. Its keys then stand in a second description beside a cheater, which its operator is asked to confirm."""
    hs, A = three(w)
    A.read(1)
    B = Com(w, [A.keys(1), None], 2, w.now, A.key, duty=True, fit=False)
    words = B.confirms()
    B.sk[1] = w.sks[B.desc["parties"][0][1]]      # the key that was read
    reshare(A, B, dealers=[2, 3], words=words, who=[])
    return shows(w, A.key)


def numbers(w, how):
    """A cheater proposes the numbers. A target stalls after its stores and outlives the next move."""
    hs, A = three(w)
    a, b = {"below": (0, -5), "restart": (0, -5)}.get(how, (2 ** 31, 0))
    f, m = forged(A, number=w.now + a - 1)
    if how == "foreign":      # a file under a key of the coordinator
        f["pk"] = w.key(True)
        f["sig"] = w.sign(w.gsk[f["pk"]], signed("A", f["hash"], f["number"], f["name"], f["pk"]))
    B = Com(w, hosts(w, 2, "n") + [None], 2, w.now + a, A.key, A.file, duty=True, slip=[f] if how in ("foreign", "unsigned") else [])
    reshare(A, B, words=B.confirms()), must(all(B.store(b"r").values()))
    [h.op.reboot() for h in hs if how == "restart"]
    C = Com(w, hosts(w, 3, "c"), 2, w.now + b, A.key, A.file, duty=True)
    reshare(A, C, words=C.confirms()), must(C.end(b"r"))
    hand(C.file, hs + B.hosts())
    return signs(B)


def after_slip(w):
    """The clocks ran ahead at one approval and are set right. A target stalls after its stores, and a cheater then proposes a lower number."""
    hs, A = three(w)
    w.now += 5000
    X = Com(w, hosts(w, 3, "x"), 2, w.now, A.key, A.file, duty=True)
    must(all(A.approve("give", None, X, words=X.confirms()).values()))
    w.now -= 5000
    B = Com(w, hosts(w, 2, "n") + [None], 2, w.now, A.key, A.file, duty=True)
    reshare(A, B, words=B.confirms()), must(all(B.store(b"r").values()))
    C = Com(w, hosts(w, 3, "c"), 2, w.now - 5, A.key, A.file, duty=True)
    reshare(A, C, words=C.confirms()), must(C.end(b"r"))
    hand(C.file, hs + B.hosts())
    return signs(B) and fair(w, A.key)


def stays(w, how):
    """A limit of (D1). A stalled target was named while the clocks ran ahead, or two honest dealers each give beside the cheater."""
    hs, A = three(w, cheat=how == "cheater")
    w.now += 5000 * (how == "slip")
    B = Com(w, hosts(w, 2, "n") + [None], 2, w.now, A.key, A.file, duty=True)
    reshare(A, B, dealers=[1] if how == "cheater" else None, words=B.confirms()), must(all(B.store(b"r").values()))
    w.now -= 5000 * (how == "slip")
    C = Com(w, hosts(w, 3, "c"), 2, w.now - 5, A.key, A.file, duty=True)
    reshare(A, C, dealers=[2] if how == "cheater" else None, words=C.confirms()), must(C.end(b"r"))
    hand(C.file, A.hosts() + B.hosts())
    return signs(B) and fair(w, A.key)


def no_slip(w):
    """A file of this minute is shown as a slip, and a target takes the next number and stalls. A second committee takes this number too, under a lower hash."""
    hs, O = three(w)
    A = Com(w, hosts(w, 3, "a"), 2, w.now, O.key, O.file, duty=True)
    reshare(O, A, words=A.confirms()), must(A.end(b"r")), hand(A.file, hs + A.hosts())
    B = Com(w, hosts(w, 2, "n") + [None], 2, w.now + 1, A.key, A.file, duty=True, slip=[A.file])
    reshare(A, B, words=B.confirms()), must(all(B.store(b"r").values()))
    new = hosts(w, 3, "c")
    while True:
        C = Com(w, new, 2, w.now + 1, A.key, A.file, duty=True, slip=[A.file])
        if C.hash < B.hash:
            break
        C.give_up()
    reshare(A, C, words=C.confirms()), must(C.end(b"r"))
    hand(C.file, A.hosts() + B.hosts())
    return signs(B) and fair(w, A.key)


def behind(w):
    """A target stalls after its stores. Two days later another honest dealer, beside the cheater, gives to a lower number."""
    hs, A = three(w, cheat=True)
    B = Com(w, hosts(w, 2, "n") + [None], 2, w.now, A.key, A.file, duty=True)
    reshare(A, B, dealers=[1], words=B.confirms()), must(all(B.store(b"r").values()))
    w.now += 2 * DAY
    C = Com(w, hosts(w, 3, "c"), 2, B.desc["number"] - 5, A.key, A.file, duty=True)
    reshare(A, C, dealers=[2], words=C.confirms()), must(C.end(b"r"))
    hand(C.file, A.hosts() + B.hosts())
    return signs(B) and fair(w, A.key)


def unfiled(w):
    """A key is announced with no first file, and cannot move."""
    hs = hosts(w, 2)
    K = Com(w, hs + [None], 2)
    generate(K), K.store(b"g")
    return bool(hs[0].op.announce(key=K.key, file=None))


def unlisted(w, how):
    """A place of the first committee has a damaged share, or has not stored on a dealer's word, so its operator announces nothing. The key moves, and the operator hands the file on."""
    hs = hosts(w, 3)
    if how == "damaged":
        K = first(w, hs)
        K.damage(3)
    else:
        D, K, words = dealt(w, hs, design="G")
        receive(K, D.deal(desc=K.desc, words=words), who=[1, 2]), K.store(b"d", [1, 2])
        K.each([1, 2], lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
        K.file = must(K.filed([1, 2]))
    hs[2].op.announce(key=K.key, file=K.file)
    B = move(K, hosts(w, 3, "n"))
    hs[2].op.hand(file=B.file, desc=B.desc, answers=B.answers(hs[2].op.ask()))
    return stale(w, hs[2], B.file, premise=False)      # with the rule dropped the host never gets the file


def flood(w):
    """The coordinator sends first files under keys of its own."""
    h = hosts(w, 1)[0]
    for pk in [w.key(True) for _ in range(50)]:
        h.op.hand(file=dict(design="A", pk=pk, hash=b"", number=0, name=b"", desc=None, sig=w.sign(w.gsk[pk], signed("A", b"", 0, b"", pk))), desc=None, answers=[])
    return len(h.files) == 50


def ended(w, how):
    """Operators see that they have let a false dealer deal under a key that they serve, and end this committee. Then true heads may fail for a time."""
    hs, A = three(w)
    L = Dealer(w, "A", True, A.key[0])
    F = Com(w, hs, 2, dealer=L, fit=False)
    receive(F, L.deal(desc=F.desc, words=[])), F.store(b"d")
    [(h.op.enlist(), h.op.ending(key=A.key, hash=F.hash), h.finish()) for h in hs]
    return passing(A, A.key) if how == "head" else lost(w, A.key)


def passing(K, key):
    """Two heads fail for a time, and their operators try to close them under this key."""
    for j in (1, 2):
        h, i = K.p[j]
        h.disk.bad["head", i] = None
        restart(h)
        h.told(**must(h.op.closing(at=i, desc=K.desc, j=j, key=key, answers=[]))), h.finish()
    return lost(K.w, K.key)


def reused(w):
    """A key generation takes the positions of wiped places, whose key is in the ledger and has a higher file."""
    hs, A = three(w)
    [h.op.enlist() for h in hs]
    hand(move(A, hosts(w, 3, "n")).file, hs)
    return passing(first(w, hs), A.key)


def led(w):
    """One operator serves two places of a key generation. The second is read and led to a key of the reader, and a high file of this key comes before the head of the first fails."""
    h, x, g = hosts(w, 3)
    x.op.keys, x.op.keyed = h.op.keys, h.op.keyed      # one ledger
    K = Com(w, [h, x, g], 2)
    K.approve(), K.read(2), K.fault(2)
    move, pk = named("generate", None, K, b"g"), w.key(True)
    true = must(w.generate(move, K.desc, K.join(b"g", "generate")))
    w.sharing[b"y"], w.made[b"y"] = dict(poly=[Lin(7), Lin(1)], desc=K.desc), (move, pk)
    K.hear(b"g", true, [1, 3]), K.hear(b"g", dict(name=b"y", pk=pk, data=w.data[pk], to=w.seal(w.sharing[b"y"]["poly"], K.desc, pk, False)), [2])
    K.key, K.name = (true["pk"], "A"), true["name"]
    K.store(b"g")
    e = K.echoes(K.name, [1, 3]) + [dict(j=2, sig=w.sign(w.sks[K.desc["parties"][1][1]], *h.string("stored", K.name, 2)))]
    K.mark(sorted(e, key=lambda x: x["j"]), [1, 3]), must(K.filed([1, 3]))
    x.op.enlist()
    must(h.op.hand(file=dict(design="A", pk=pk, hash=b"x", number=9, name=b"", desc=None, sig=w.sign(w.gsk[pk], signed("A", b"x", 9, b"", pk))), desc=None, answers=[]))
    h.disk.bad["head", K.p[1][1]] = None
    restart(h)
    h.told(**must(h.op.closing(at=K.p[1][1], desc=K.desc, j=1, key=(pk, "A"), answers=[]))), h.finish()
    return lost(w, K.key)


def other_first(w):
    """The coordinator signs the report of a first committee under a key of its own."""
    hs, A = three(w)
    pk = w.key(True)
    f = dict(A.file, pk=pk, sig=w.sign(w.gsk[pk], signed("A", A.hash, 0, A.name, pk)))
    return hs[0].op.announce(key=(pk, "A"), file=f) == (pk, "A")


def lasting(w):
    """A dealing goes under lasting keys of the hosts. Two hosts are read after their places are wiped."""
    hs = hosts(w, 3)
    ends = [w.pair("kem") for h in hs]
    for h, (dk, _) in zip(hs, ends):
        h.disk.d["lasting",] = dk
    D, K, words = dealt(w, hs)
    receive(K, D.deal(desc=K.desc, words=words, ends=[ek for _, ek in ends])), must(K.end(b"d"))
    hand(move(K, hosts(w, 3, "n")).file, hs)
    K.read(1), K.read(2)
    return shows(w, K.key)


def thin(w, how):
    """A key on a dealer's word is announced with one sound share, on the true description, on none, or on a list of the liar."""
    hs = hosts(w, 2)
    D, K, words = dealt(w, hs + [None], design="G")
    receive(K, D.deal(desc=K.desc, words=words)), K.store(b"d", [1])
    K.each([1], lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
    q, Z = hs[0].op.ask(), Com(w, [None], 1, design="G", fit=False)
    said = (q, K.key, K.name, True, K.hash)
    more = dict(true=dict(desc=K.desc, answers=K.answers(q, True)), none={}, other=dict(desc=Z.desc, answers=[dict(j=1, by=Z.liar.vk, more=said, sig=Z.liar.sig("answer", Z.hash, 1, *said))]))[how]
    must(hs[0].op.announce(key=K.key, file=K.filed([1]), **more))
    K.give_up([2])
    return lost(w, K.key)


def stored_only(w):
    """At 3 of 5 one place is marked on the dealer's word and signs the file with two cheaters. The operator of a place that has only stored announces, and the third place gives up."""
    hs = hosts(w, 3)
    D, K, words = dealt(w, hs + [None, None], 3, "G")
    receive(K, D.deal(desc=K.desc, words=words)), K.store(b"d", [1, 2])
    K.each([2], lambda h, i: h.mark(at=i, echoes=[], word=D.word()))
    must(hs[0].op.announce(key=K.key, file=must(K.filed([2])), desc=K.desc, answers=K.answers(hs[0].op.ask(), True)))
    K.give_up([3])
    return lost(w, K.key)


def outsider(w, how):
    hs, A = three(w)
    pk = w.key(True)
    f = dict(A.file, pk=pk, sig=w.sign(w.gsk[pk], signed("A", A.hash, 0, A.name, pk))) if how == "key" else dict(A.file, sig=b"") if how == "bytes" else move(A, hs).file
    return Outsider(w, "user").accept(key=A.key, hash=A.hash, file=f) == (f["pk"], "A")
