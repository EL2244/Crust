"""Plays on Tables B and C, honest runs and limits for graupel_hosts_inputs.py."""
from _graupel_hosts_plays import *


def swapped(w, how):
    """The adversary lists keys of its own at two lines of the next committee. No place of this committee is read."""
    a = first(w)
    d, e, f = ops(w, "def")
    if how == "vouch":
        for o, names in ((d, "pq"), (e, "rs")):
            Keygen(Com(w, [o] + ops(w, names), 2, 0)).mask().upload().store()
            w.read(o.host)
    x, y = ops(w, "xy", "xy")
    draw = lambda o: o.say("draw", kind="move", key=a.key, order=1)["ek"]
    b = Com(w, [d, e, f], 2, 1, a, swap={1: draw(x), 2: draw(y)}, wait=True)
    b.stand = {1: x, 2: y}
    words = b.confirms()
    if how == "vouch":
        for j, o in ((1, d), (2, e)):
            lk = o.host.disk.read(("lasting",))
            words.append(dict(j=j, sig=w.sign(must(lk in w.close() and lk), *o.text(b.n, b.d, j))))
    b.approve(words)
    Move(a, b).start().add()
    return shown(a)


def last_order(w, made, said=False):
    """A committee is named at the last order, or the description that goes round holds another order than the naming."""
    a = first(w, order=TOP if made else 0)
    if said:
        b = Com(w, ops(w, "def"), 2, 1, a, said=dict(order=5))
        marks(b, Move(a, b).start().add().store().tags), must(filed(b, a.gk["handle"]))
    else:
        b = a if made else move(a, ops(w, "def"), order=TOP)
    hand(b.file, b)
    return lost(a, b) if said else signs(b) and not moves(b)


def lowered(w, made):
    """A committee is named 3 of 4 with two cheaters, and the description that goes round says 2 of 4."""
    if made:
        a = Com(w, ops(w, "abcd", "ab"), 3, 0, said=dict(T=2))
        Keygen(a).mask().upload().store()
    else:
        a = first(w)
        Move(a, Com(w, ops(w, "defg", "de"), 3, 1, a, said=dict(T=2))).start().add()
    return shown(a)


def shout(key, by, to, order):
    """Words on a committee of this order, under keys of operators that the adversary holds."""
    w, e, c = by[0].net, dict(order=order, T=2, lines=[]), H(order)
    [spread(dict(key=key, com=c, e=e, vk=x.vk, sig=w.sign(must(x.sk in w.close() and x.sk), "approve", key, c, e)), to) for x in by]


def raced(c, by):
    """After each honest approval these operators speak of a higher order. Three moves of three are barred."""
    w = c.w
    for t in range(3):
        new = ops(w, ["r%d%s" % (t, x) for x in "xyz"])
        top = max(e["order"] for o in new + [c.ops[j - 1] for j in c.good()] for e in o.coms(c.key).values())
        d = Com(w, new, 2, top + 1, c)
        shout(c.key, by, w.ops.values(), top + 2)
        if play(lambda w: Move(c, d, c.good()[:2]).start().add().store().tags)(w):
            return False
    return signs(c)


def copied(a):
    """A corrupt dealer hands the host of line 2 a record under the key of a, in a dealing at 2 of 2. The operator of the other line cheats, and is silent from then on."""
    w, o = a.w, a.ops[1]
    z, D = Com(w, [o] + ops(w, "x", "x"), 2, 0, kind="deal"), Dealer(w, True)
    out = D.deal(d=z.d, lines=z.lines, links={1: must(o.link(d=z.d, j=1, dealer=D.ek))})[1]
    out["box"]["rec"]["gk"], out["box"]["table"] = dict(a.gk, handle=a.gk["th"], N=2), w.tab[a.gk["pk"]]
    must(o.host.dealt(**dict(out, tag=w.F(D.lk[1], "tag", out["box"]))))
    o.enter(), w.silent.add("x")


def poisoned(w, how, quiet=""):
    """Words and ledgers of corrupt operators: of the one cheater, of a committee that never held the key or that a file has retired, and of a dealer's committee under a copied key.
    With newcomers no operator is corrupt, and those who join are given a retired committee. A move to them is barred until its operators approve, or until the file is handed. The operators in quiet do not hand a file on."""
    a = first(w, bad="a" if how in ("notice", "last", "ledger", "two", "alone", "rewritten", "copied") else "")
    [o.enter() for o in a.ops]
    bad, e = a.ops[0], dict(order=0, T=2, lines=a.lines)
    join = lambda new, by, c, e: [o.join(key=a.key, com=c.hash, e=e, lists=[x.lists(a.key) for x in by]) for o in new]
    if how == "notice":
        return raced(a, [bad])
    if how == "last":
        shout(a.key, [bad], a.ops, TOP)
    if how == "never":
        return raced(a, Com(w, ops(w, "def", "de"), 2, 1, a).ops[:2])
    if how == "copied":
        copied(a)
        return signs(a) and not moves(a) and not hand(a.file, a) and moves(a)
    if how in ("ledger", "two"):
        bad.ledger["coms"][a.key][b"x"] = dict(e, order=TOP)
    if how == "ledger":
        if not signs(a) or moves(a):
            return False
        b = move(a, a.ops[1:], order=7, S=[2, 3])      # no newcomer, and no line of the cheater's operator
        return not hand(b.file, b) and moves(b)
    if how == "two":
        new = ops(w, "def")
        join(new, a.ops[:2], a, e), join(new, a.ops, a, e)
        return not play(lambda w: signs(move(a, new, S=[2, 3])))(w)
    if how in ("retired", "newcomers", "late"):
        b = move(a, ops(w, "def"))
        hand(b.file, b)
        if how == "newcomers":
            def go(new, silent):
                w.silent = silent
                return play(lambda w: signs(move(b, new, order=1 + max(x["order"] for o in new + b.ops for x in o.coms(a.key).values()), file=False)))(w)
            one, two, old = ops(w, "ghi"), ops(w, "jkl"), set("abc")
            join(one + two, a.ops, a, e)
            return not go(one, old) and go(one, set()) and not go(two, old) and not hand(b.file, b) and go(two, old)
        w.tell(*[o.sk for o in a.ops])
        if how == "late":
            [o.ledger["coms"][a.key].update({b"x": dict(e, order=TOP)}) for o in a.ops]
            join(b.ops, a.ops, a, e)
            return signs(b) and not moves(b)
        return raced(b, a.ops[:2])
    if how not in ("alone", "rewritten"):
        return signs(a) and not moves(a)
    b = Com(w, ops(w, "def", "d"), 2, 1, a)
    Move(a, b).start().add().store()
    new = ops(w, "ghi")
    if how == "alone":
        del bad.ledger["coms"][a.key][b.hash]
        join(new, [bad], a, e)
    else:
        bad.ledger["coms"][a.key][b.hash] = dict(order=1, T=2, lines=[])
        join(new, a.ops[:2], a, e)
    c = move(a, new, order=2)
    hand(c.file, c, quiet=quiet)
    return shown(a, *hosts(b))


def copy_first(w):
    """The last reply of a key generation is withheld from one host, and a corrupt dealer hands it a record under the copied key first."""
    a = Com(w, ops(w, "abc", "a"), 2, 0)
    k = Keygen(a).mask().upload().store([1, 3])
    copied(a), k.store([2])
    if not signs(a) or moves(a):
        return False
    marks(a, k.tags), hand(must(filed(a)), a)
    join = lambda: a.ops[1].join(key=a.key, com=a.hash, e=dict(order=0, T=2, lines=a.lines), lists=[o.lists(a.key) for o in a.ops])
    return not moves(a) and not join() and moves(a)


def split(w):
    """A committee is named at all three old operators and approved at two. One of them cheats and sends its word to some operators only, so the third never enters the committee.
    It is told and stores, against the trust in Table B that the words enter each ledger first. The next committee gets its file, which the old operators hand to their own hosts alone, against Table B."""
    a = first(w, bad="a")
    bad, ob, oc = a.ops
    [o.enter() for o in a.ops]

    def make(names, friend, order):
        c = Com(w, ops(w, names), 2, order, a, slip=True)
        bad.ledger["coms"][a.key] = {a.hash: bad.ledger["coms"][a.key][a.hash]}
        near, lists = c.ops + [bad, friend], [o.lists(a.key) for o in a.ops]
        [o.join(key=a.key, com=a.hash, e=dict(order=0, T=2, lines=a.lines), lists=lists) for o in c.ops]
        must(all([o.named(n=c.n) for o in c.ops + a.ops]))
        c.d["keys"] = [must(o.draw(n=c.n))["ek"] for o in c.ops]
        c.hash = com(c.d)
        words = c.confirms()
        [spread(must(o.approve(n=c.n, d=c.d, words=words)), near if o.corrupt else w.ops.values()) for o in near]
        return c

    b = make("def", ob, 1)
    Move(a, b, [1, 2]).start().add().store()
    c = make("ghi", oc, 2)
    marks(c, Move(a, c, [1, 3]).start().add().store().tags)
    hand(must(filed(c, a.gk["handle"])), c, quiet="abc")
    return shown(a, *hosts(b))


def unfiled(w):
    """A move out of a committee that has no file."""
    a = first(w)
    u = taken(w, a)
    b = move(a, ops(w, "def"), file=False)
    c = move(b, ops(w, "ghi"))
    hand(c.file, c)
    return signs(c) and not signs(a) and not signs(b) and ends(u, c) and ends(u, must(moves(c)))


def false_link(w):
    """Two capsules of the adversary stand for the links of two holders."""
    c, D = Com(w, ops(w, "abc"), 2, 0, kind="deal"), Dealer(w)
    links = {j: must(c.ops[j - 1].link(d=c.d, j=j, dealer=D.ek)) for j in c.all()}
    for j in (1, 2):
        coins = w.rng.bytes(32)
        w.tell(coins)
        links[j] = dict(links[j], ct=w.encaps(D.ek, coins)[0])
    D.deal(d=c.d, lines=c.lines, links=links)
    return w.shows(D.pk)


def many(w, reboot):
    c = Com(w, ops(w, "abc"), 2, 0)
    [o.save() for o in c.ops]
    for n in range(CAP + 1):
        if reboot and n == CAP:
            [o.reboot() for o in c.ops]
        Keygen(c)
    return True


def says(o, c, j, gk):
    """A report in the name of o, under a key that the adversary holds or under none."""
    w, body = o.net, dict(gk=gk, com=c.hash, j=j, how="generated")
    sk = next((x for x in (o.sk, o.host.disk.read(("lasting",))) if x in w.close()), None)
    return dict(body, sig=w.sign(sk, "report", body) if sk else w.rng.bytes(32))


def false_key(w, how):
    """A user takes a key under which the adversary signs."""
    u, D = User(w), Dealer(w, True)
    gk = dict(handle=b"h", T=2, N=3, pk=D.pk, th=H(w.tab[D.pk]))
    if how in ("dealt", "handle"):
        a, D, _ = dealing(w, ops(w, "abc", "a"), corrupt=True, only=[2], handle=b"h" if how == "handle" else None)
        reports = [says(a.ops[0], a, 1, D.gk), must(a.ops[1].report(p=(a.hash, 2)))]
    elif how == "untold":
        a, D, _ = dealing(w, None, corrupt=True, c=Com(w, ops(w, "abc", "a"), 2, 0), only=[2], slip=True)
        reports = [says(a.ops[0], a, 1, D.gk), must(a.ops[1].report(p=(a.hash, 2)))]
    elif how == "link":
        a = Com(w, ops(w, "abc", "a"), 2, 0)
        [o.keygen(d=a.d, j=j) for j, o in enumerate(a.ops, 1)]
        z = Com(w, [a.ops[1]] + ops(w, "xy"), 2, 0, kind="deal")
        must(a.host(2).dealt(**D.deal(d=a.d, lines=a.lines, links={2: must(z.ops[0].link(d=z.d, j=1, dealer=D.ek))})[2]))
        reports = [says(a.ops[0], a, 1, D.gk), must(a.ops[1].report(p=(a.hash, 2)))]
    elif how == "kind":
        a = Com(w, ops(w, "abc"), 2, 1)
        x, D, _ = dealing(w, ops(w, "xyz", "xyz"), corrupt=True)
        x.got(D.gk)
        m = Move(x, a, tell="none")
        m.tell("old", slip=True), m.tell("new", slip=True), m.start().add().store()
        reports = [o.report(p=(a.hash, j)) for j, o in enumerate(a.ops, 1)]
    elif how == "zero":
        x, D, _ = dealing(w, ops(w, "xyz", "xyz"), corrupt=True, handle=ZERO)
        x.got(D.gk)
        a = move(x, ops(w, "def"), file=False)
        reports = [o.report(p=(a.hash, j)) for j, o in enumerate(a.ops, 1)]
    elif how == "read":
        d, e, f = ops(w, "def")
        for o, names in ((d, "pq"), (e, "rs")):
            Keygen(Com(w, [o] + ops(w, names), 2, 0)).mask().upload().store()
            w.read(o.host)
        a = Com(w, [d, e, f], 2, 0)
        Keygen(a).mask().upload().store()
        reports = [says(d, a, 1, gk), says(e, a, 2, gk)]
    else:
        a = first(w, bad="" if how == "time" else "a")
        one = says(a.ops[0], a, 1, gk)
        reports = dict(one=[one], twice=[one, one], mixed=[a.ops[1].report(p=(a.hash, 2)), one], path=[one, says(a.ops[1], a, 2, gk)]).get(how)
    u.know(a.d, a.lines)
    if how == "unfit":
        x = Com(w, ops(w, "x", "x") + [a.ops[1]] + ops(w, "y", "y"), 2, 0)
        Keygen(x).mask().upload().store()
        D.pk = x.gk["pk"]
        reports = [says(a.ops[0], a, 1, x.gk), a.ops[1].report(p=(x.hash, 2))]
    if how == "time":
        u.told_of_move(a.hash)
        b = move(a, ops(w, "def"))
        hand(b.file, b), w.read(*hosts(a)), w.tell(*[o.sk for o in a.ops])
        reports = [says(a.ops[0], a, 1, gk), says(a.ops[1], a, 2, gk)]
    if how == "file":
        rep = dict(report(a, ZERO), gk=gk)
        u.read(file=dict(report=rep, sig=w.forge(D.pk, form(rep))))
    else:
        u.take(com=a.hash, reports=reports)
    return u.verify(pk=D.pk, msg=b"pay", sig=w.forge(D.pk, b"\x00pay"))


def taken(w, a):
    u = User(w)
    u.know(a.d, a.lines)
    must(u.take(com=a.hash, reports=[a.ops[j - 1].report(p=(a.hash, j)) for j in a.all()][:a.d["T"]]))
    return u


def ends(u, c):
    """The last test of an honest run. The file of c is handed, no honest host keeps keys, link, tags, mark or share on disk at another place of this key, and the user accepts a signature of c."""
    hand(c.file, c)
    old = [(h, ek) for h in c.w.hosts if not h.corrupt for ek in h.eks() if h.key_order(ek)[0] == c.key and ek not in c.d["keys"]]
    left = [ek for h, ek in old if h.disk.stands(("keys", ek)) or any(h.disk.stands((x, p)) for p in h.at(ek) for x in ("link", "tags", "mark", "share"))]
    S = c.good()[:c.d["T"]]
    sig = signs(c, S, b"pay") and session(c, S, b"\x00pay", msg=b"pay")
    return bool(old) and not left and u.verify(pk=c.gk["pk"], msg=b"pay", sig=sig)


def misread(w, how):
    """A reader concludes that each honest party of a committee has stored, and one has not."""
    if how == "replaced":
        a, D, r = dealing(w, ops(w, "abc"), corrupt=True)
        a.got(D.gk)
        u = User(w)
        u.know(a.d, a.lines), u.dealt(gk=D.gk, d=a.d), w.tell(a.ops[0].sk)
        u.take(com=a.hash, reports=[says(a.ops[0], a, 1, D.gk)] + [a.ops[j - 1].report(p=(a.hash, j)) for j in (2, 3)])
    elif how in ("marks", "higher"):
        a, D, _ = dealing(w, ops(w, "abc"), corrupt=True, skip=[3])
        a.got(D.gk)
        u = User(w)
        u.know(a.d, a.lines), u.dealt(gk=D.gk, d=a.d)
    else:
        a = first(w)
        u = taken(w, a)
    if how == "marks":
        c, file = a, must(filed(a, S=[1, 2]))
    elif how == "unknown":
        c = move(a, ops(w, "def"))
        file = c.file
    else:
        c = Com(w, ops(w, "def"), 2, 1, a, slip=True)
        u.know(c.d, c.lines)
        rep = dict(order=1, com=c.hash, gk=dict(a.gk, handle=b"new"), origin=a.gk["handle"])
        file = dict(report=rep, sig=w.forge(a.gk["pk"], form(rep)))
    x = u.read(file=file)
    return bool(x) and any((c.ops[j - 1].name, x["kid"]) not in w.wrote for j in c.good())


def chain(w, T, N, bad, restart, dealt=False):
    """A first key, a user, and three moves on shared and new hosts. Tags come late in the second move."""
    names = "abcde"[:N]
    cut = lambda *cs: [(boot(*hosts(c)), [o.reboot() for o in c.ops]) for c in cs] if restart else None
    u = User(w)
    if dealt:
        a, D, r = dealing(w, ops(w, names, names[:bad]), T)
        a.got(must(D.publish(reports=r))["gk"])
        u.dealt(gk=a.gk, d=a.d), w.show(D.state)
        ok = True
    else:
        a = Com(w, ops(w, names, names[:bad]), T, 0)
        Keygen(a).mask()
        k = Keygen(a).mask().upload().store()
        cut(a), marks(a)
        u = taken(w, a)
        ok = bool(u.read(file=must(filed(a))))
    old = []
    for n in range(3):
        who = a.ops if n == 0 else ops(w, [x + str(n) for x in names], [x + str(n) for x in names[:bad]])
        b = Com(w, who, T, a.d["order"] + 1, a)
        Move(a, b).start(), cut(a, b)
        m = Move(a, b).start().add().store()
        cut(b)
        if n == 1:
            marks(b, m.tags, [N])
            ok = ok and signs(b) and (not filed(b, a.gk["handle"]) or T - bad <= 1)
        marks(b), u.know(b.d, b.lines)
        file = must(filed(b, a.gk["handle"]))
        ok = ok and bool(u.read(file=file)) != dealt
        hand(file, b), cut(a)
        ok = ok and signs(b) and not signs(a) and all(h.show(key=a.key) == file for h in hosts(a))
        old += hosts(a) if n else []
        a = b
    return ok and ends(u, a) and not shown(a, *old)


def blocked(w):
    """A silent new party blocks the file. The old shares sign on, a retry on a new committee ends, and its file erases the stalled one."""
    a = first(w)
    u = taken(w, a)
    b = Com(w, ops(w, "def"), 2, 1, a)
    m = Move(a, b).start().add().store([1, 2])
    marks(b, m.tags, [1, 2])
    ok = not filed(b, a.gk["handle"]) and signs(a) and b.ops[2].say("give_up", ek=b.ek(3)) and b.ops[2].say("retire")
    c = move(a, ops(w, "ghi"), order=2)
    return ok and ends(u, c) and all(o.say("retire") for o in a.ops + b.ops[:2]) and ends(u, must(moves(c)))


def mended(w):
    """A key file that fails bars the key at its host until the operator hands one again. A table that fails is written again. A key generation that ends after the note is given up. A host serves two lines."""
    a = first(w)
    u = taken(w, a)
    b = move(a, a.ops)
    hand(b.file, b)
    h = b.host(1)
    [h.disk.damage(f) for f in h.files(a.key)], h.boot()
    ok = signs(b) and not h.take(file=b.file) and not moves(b, [1, 2]) and b.ops[0].hand(key=a.key)
    last = must(moves(b, [1, 2]))
    [x.disk.damage(("table", a.key[1])) for x in hosts(b)]
    ok = ok and not signs(b) and not h.copy(table=b"false") and all(x.copy(table=w.tab[a.key[0]]) for x in hosts(b)) and signs(b) and ends(u, last)
    c = Com(w, ops(w, "def"), 2, 0)
    Keygen(c).mask().upload(), boot(*hosts(c))
    ok = ok and not c.ops[0].keygen(d=c.d, j=1) and all(o.say("give_up", ek=c.ek(j)) for j, o in enumerate(c.ops, 1)) and signs(first(w, "ghi"))
    p, q = ops(w, "pq")
    c = Com(w, [p, p, q], 3, 0)
    marks(c, Keygen(c).mask().upload().store().tags)
    u = taken(w, c)
    return ok and filed(c) and ends(u, must(moves(c)))


def dealer_erases_all(w):
    """A limit. A dealer that keeps its key signs a file of high order, and all hosts erase."""
    a, D, _ = dealing(w, ops(w, "abc"), corrupt=True)
    a.got(D.gk)
    rep = dict(report(a, ZERO), order=9)
    [h.take(file=dict(report=rep, sig=w.forge(D.pk, form(rep)))) for h in hosts(a)]
    return lost(a)


def outlives(w):
    """A limit. A late store in key generation outlives a file until the file comes again."""
    a = Com(w, ops(w, "abc", "a"), 2, 0)
    k = Keygen(a).mask().upload().store([1, 3])
    b = move(a, ops(w, "def"), S=[1, 3])
    hand(b.file, b, close=False), k.store([2])
    return shown(a, a.host(2))
