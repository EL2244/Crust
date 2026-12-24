"""Plays on Table A for graupel_hosts_inputs.py. Unless a play says otherwise, committees are 2 of 3 with at most one cheater."""
from _graupel_hosts_lead import *


def play(f, *a, **k):
    def run(w):
        try:
            return f(w, *a, **k)
        except Stop:
            return False
    return run


def timers(w): return [h.timer() for h in w.hosts if w.timed and h.up and not h.corrupt]


def timed(p):
    """The same play, with the timers of honest hosts before each late read."""
    def run(w):
        w.timed = True
        return p(w)
    return run


def shown(c, *free):
    """The key shows once these hosts are read."""
    timers(c.w)
    c.w.read(*free)
    return c.w.shows(c.gk["pk"])


def whole(c): return sum((c.host(j).disk.read(("share", (c.hash, j))) or dict(gk=0))["gk"] == c.gk for j in c.good()) >= c.d["T"]


def spare(c):
    """A whole copy of the table on the disk of some honest host, or None."""
    return next((t for h in c.w.hosts if not h.corrupt for t in map(h.disk.read, h.disk.all("table")) if t and H(t) == c.gk["th"]), None)


def lost(*coms):
    """In none of these committees do T honest lines sign, or hold shares of its sharing that load while an honest host holds the table. A cheater counts as gone.
    Memory is not read, so a play restarts the hosts where a run or batch could still serve."""
    return not any(c.gk and (signs(c) or whole(c) and spare(c)) for c in coms)


def false(c, file): return bool(file) and c.w.holds(c.key, file) and any((c.ops[j - 1].name, kid(file["report"]["gk"])) not in c.w.wrote for j in c.good())
def clean(*hs): return [(h.disk.cut.clear(), h.disk.flaky.clear()) for h in hs]


def other(c, gk):
    """The same committee under another group key."""
    x = Com.__new__(Com)
    x.__dict__.update(c.__dict__, gk=gk, key=key_of(gk))
    return x


def fake(h, verb, sk=None, **args):
    """A word that the adversary makes, under a key that it has read or under none."""
    w = h.net
    sig = w.sign(sk, "word", h.life, 10 ** 6, verb, args) if sk in w.close() else w.rng.bytes(32)
    return h.word(life=h.life, count=10 ** 6, verb=verb, args=args, sig=sig)


def thieves(a): return Com(a.w, ops(a.w, "xyz", "xyz"), 2, a.d["order"] + 1, a, slip=True)


def stand_in(c, who):
    """The adversary reads the hosts of these lines and runs them itself, with ML-KEM keys that are in its view."""
    w = c.w
    timers(w)
    w.read(*hosts(c, who))
    for j in who:
        dk = must(w.sks[c.ek(j)] in w.close() and w.sks[c.ek(j)])
        o, = ops(w, ["s%d" % len(w.ops)], ["s%d" % len(w.ops)])
        o.host.disk.write(("keys", c.ek(j)), dict(dk=dk, hk=o.host.fresh()))
        o.host.disk.write(("bind", c.ek(j)), dict(kind="move", key=None, order=c.d["order"]))
        c.stand[j] = o


def steal(w, how):
    """One cheater and one holder deal to a committee of the adversary."""
    a = first(w, bad="a")
    m = Move(a, thieves(a), tell="none")
    m.tell("new", slip=True)
    if how == "word":
        fake(a.host(2), "request", side="old", j=2, **m.f)
    if how == "operator":
        m.tell("old", [2])
    m.start().add()
    return shown(a)


def old_channel(w):
    a = first(w)
    w.read(a.host(2))
    b = move(a, ops(w, "d", "d") + [a.ops[1]] + ops(w, "f"))
    hand(b.file, b)
    m = Move(b, thieves(b), tell="none")
    m.tell("new", slip=True)
    fake(b.host(2), "request", a.ops[1].chan, side="old", j=2, **m.f)
    m.start().add()
    return shown(b)


def again(w, how):
    """A second run on one word. With disk it is a first run, on a word from before a restart."""
    a = first(w)
    m = Move(a, Com(w, ops(w, "def"), 2, 1, a))
    if how != "disk":
        m.start()
    o = m.b.ops[0]
    if how in ("restart", "disk"):
        o.host.boot()
    if how in ("restart", "replay"):
        o.host.word(**o.said[-1])
    return o.host.rs_start(side="new", j=1, table=m.table, **m.f)


def retired(w, bad="a", before=None, cut=None, dealt=False, close=True):
    """A key moves and its file is handed to all. Then the old hosts are read."""
    if dealt:
        a, D, r = dealing(w, ops(w, "abc"))
        a.got(must(D.publish(reports=r))["gk"])
    else:
        a = first(w, bad=bad)
    b = move(a, ops(w, "def"))
    if before == "batch":
        a.host(2).batch(com=a.hash, j=2, S=[1, 2], nonce=b"n")
    if before == "leave":
        c = Com(w, ops(w, "ghi"), 2, 2, a)
        Move(a, c, tell="old")
    if before == "damage":
        [a.host(j).disk.damage(("bind", a.ek(j))) for j in a.good()]
    if cut:
        for h in hosts(a):
            h.disk.cut[cut] = 1
        hand(b.file, b, close=False), boot(*hosts(a))
    else:
        hand(b.file, b, close=close)
    if before == "dealer":
        w.show(D.state)
    return shown(a, *hosts(a))


def twice_listed(w, slip=True):
    a = first(w)
    b = move(a, ops(w, "def"))
    c = Com(w, a.ops[:2] + ops(w, "g"), 2, 2, b, swap={1: a.ek(1), 2: a.ek(2)}, slip=slip)
    m = Move(b, c, tell="none")
    m.tell("old", slip=slip), m.tell("new", slip=slip)
    marks(c, m.start().add().store().tags)
    hand(must(filed(c, b.gk["handle"])), c)
    return lost(a, b, c)


def shared_key(w, N):
    """The last reply of a key generation at 2 of N is withheld from all hosts but the first and the last. By a slip, one further key generation of the same order for each such place lists its ML-KEM key and stores a share of another key there.
    At N = 3 the read finds the run in memory. At N = 4 the timers fire first, and the read finds two ML-KEM keys."""
    a = Com(w, ops(w, "abcd"[:N], "a"), 2, 0)
    Keygen(a).mask().upload().store([1, N])
    for j in range(2, N):
        z = Com(w, [a.ops[j - 1]] + ops(w, ["x%d" % j, "y%d" % j]), 2, 0, swap={1: a.ek(j)}, slip=True)
        Keygen(z, slip=True).mask().upload().store()
    b = move(a, ops(w, "efg"), S=[1, N])
    hand(b.file, b)
    if N == 4:
        [h.timer() for h in hosts(a)]
    return shown(a, *hosts(a))


def other_order(w):
    """By a slip, hosts are told a committee with another order than the one under which they drew."""
    a = first(w)
    b = Com(w, ops(w, "def"), 2, 1, a, slip=True, said=dict(order=5))
    m = Move(a, b, tell="none")
    m.tell("old", slip=True), m.tell("new", slip=True)
    marks(b, m.start().add().store().tags), must(filed(b, a.gk["handle"]))
    [h.take(file=b.file) for h in hosts(a) + hosts(b)]
    return lost(a, b)


def stalled(w, how="", N=4):
    """Key generation at 2 of 4. Lines 1 (a cheater) and 4 store, and the last reply to the others is withheld. The key moves, its file is handed and the operators close.
    With dealer the places were drawn for a dealing and are told the key generation by a slip."""
    a = Com(w, ops(w, "abcd"[:N], "a"), 2, 0, kind="deal" if "dealer" in how else None)
    k = Keygen(a, slip="dealer" in how)
    early = Keygen(a) if how == "early" else None
    k.mask().upload()
    mid = list(a.all())[1:-1]
    if how == "damage":
        [h.disk.damage(("note", (a.hash, j))) for j, h in zip(a.good(), hosts(a))]
    if how in ("early", "late", "damage", "retry"):
        (early or Keygen(a, slip=how != "retry")).mask().upload().store(mid)
    k.store([1, N])
    gk = must(k.tags.get(N))["gk"]
    a.got(gk)
    if "boot" in how:
        boot(*hosts(a, mid))
    if "dealer" in how:
        dealing(w, None, corrupt=True, c=a, only=mid)
    if how == "torn":
        a.host(2).disk.cut["share"] = "tail"
        k.store([2]), boot(a.host(2))
    a = other(a, gk)
    b = move(a, ops(w, "ef") + ([a.ops[1]] if how == "held" else ops(w, "g")), S=[1, N])
    if how in ("store", "held"):
        hand(b.file, b, close=False), k.store([2])
        a.ops[1].close(file=b.file) if how == "store" else a.ops[1].say("give_up", ek=a.ek(2))
    elif how == "cut store":
        hand(b.file, b, close=False)
        [h.disk.cut.update(share="before") for h in hosts(a, mid)]
        k.store(mid), boot(*hosts(a, mid))
        [a.ops[j - 1].close(file=b.file) for j in mid]
    else:
        hand(b.file, b)
    return shown(other(a, gk), *hosts(a))


def target(w, how="", order=1, then=2, quiet=""):
    """A move to a committee with one cheater stalls after step 4 or stores with no marks. A second committee, at the order then, gets its file. After a stall the read comes before a timer ends the run."""
    a = first(w)
    if how == "reboot":
        [(o.enter(), o.save()) for o in a.ops]
    b = Com(w, ops(w, "def", "d"), 2, order, a)
    m = Move(a, b).start().add()
    if how == "damage":
        b.host(2).disk.damage(("bind", b.ek(2)))
    if how in ("stored", "rebound"):
        m.store()
    if how == "reboot":
        m.store(), [o.reboot() for o in w.ops.values()]
    if how in ("rebind", "rebound"):
        Move(first(w, "xyz"), b, tell="none").tell("new", slip=True)
    c = move(a, ops(w, "ghi"), order=then)
    hand(c.file, c, close=how not in ("", "rebind"), quiet=quiet)
    return shown(a, *hosts(a), *hosts(b))


def untold(w, how):
    """A committee is approved and its old holders are told. A higher one then gets its file, which one holder does not see. The hosts of the first target are read late, and the adversary runs their lines."""
    a, who = first(w, bad="a"), ops(w, "exy", "x")
    if how == "keygen":
        b = Com(w, who, 2, 1, wait=True)
        words, b.n, b.key = b.confirms(), dict(b.n, kind="move", key=a.key), a.key
        [(o.enter(), o.named(n=b.n)) for o in a.ops]
        b.approve(words, a.ops)
    else:
        b = Com(w, who, 2, 1, a)
    m = Move(a, b, tell="both" if how == "boot" else "old")
    if how == "boot":
        boot(*hosts(b))
    if how == "damage":
        [b.host(j).disk.damage(("bind", b.ek(j))) for j in b.good()]
    c = move(a, ops(w, "fgh"), order=2, S=[1, 3])
    hand(c.file, c, close=how in ("keygen", "damage"), but="b")
    stand_in(b, b.good())
    m.tell("new", slip=True), m.start().add()
    return shown(a)


def second_key(w, made):
    """A bound committee takes another key, by a slip. The file of the first key then comes."""
    a = first(w)
    b = Com(w, ops(w, "def"), 2, 1, a)
    Move(a, b, tell="new")
    if made:
        x, k = b, Keygen(b, slip=True).mask().upload().store()
        marks(b, k.tags), must(filed(b))
    else:
        x = first(w, "xyz")
        m = Move(x, b, tell="none")
        m.tell("old", slip=True), m.tell("new", slip=True)
        marks(b, m.start().add().store().tags)
        [h.take(file=must(b.file or filed(b, x.gk["handle"]))) for h in hosts(x)]
    hand(move(a, ops(w, "ghi"), order=2).file, a)
    return lost(b, x)


def replaced(w, side):
    """A retry on one committee replaces a share whose tags have left. The run of line 3 on the second sharing ends in a restart."""
    a = first(w)
    b = Com(w, ops(w, "def", "d"), 2, 1, a)
    m = Move(a, b).start().add()
    two = Move(a, b).start().add() if side else None
    m.store()
    gk = b.gk
    (two or Move(a, b).start().add()).store([2])
    b = other(b, gk)
    marks(b, m.tags, [1, 3])
    hand(must(filed(b, a.gk["handle"], [1, 3])), b), boot(b.host(3))
    return lost(a, b)


def below(w, how):
    """Host e holds the file of order 2, and one holder of the first committee has not seen it. By a slip, a committee of order 1 is then drawn and told, and its place at e is read.
    With slip the tests at the start still hold at e, so the adversary reads the drawn key and runs this line. Else e stores its share before the read."""
    a = first(w, bad="a")
    e, x, y = ops(w, "exy", "x")
    early = Com(w, [e, x, y], 2, 1, a) if how in ("operator", "start") else None
    m = early and Move(a, early, tell="old")
    c = move(a, [e] + ops(w, "fg"), order=2, S=[1, 3])
    if how == "net":
        e.host.take(file=c.file), e.state()
    elif how == "cut":
        e.host.take(file=a.file), e.keep(file=c.file)
        e.host.disk.cut["file"] = "after"
        e.hand(key=a.key), e.host.boot()
    else:
        e.host.take(file=a.file), e.keep(file=c.file), e.hand(key=a.key)
    if how == "lower":
        e.host.take(file=a.file)
    if how in ("damage", "hand", "anyone", "net", "cut"):
        [e.host.disk.damage(f) for f in e.host.files(a.key) if e.host.disk.read(f) == c.file]
    if how == "anyone":
        e.host.take(file=a.file)
    if how in ("hand", "net"):
        e.keep(file=a.file), e.hand(key=a.key)
    if early:
        m.tell("new", slip=how == "start")
    else:
        b = Com(w, [e, x, y], 2, 1, a, slip=True)
        if how == "slip":
            stand_in(b, [1])
        m = Move(a, b, tell="none")
        m.tell("old", slip=True), m.tell("new", slip=True)
    m.start().add().store()
    return shown(a, e.host)


def torn_file(w, held=True):
    """A write of a file is cut at two of three hosts. The key does not move until the operators hand the file. With held these hosts hold an earlier file of the key."""
    a = first(w)
    if held:
        hand(a.file, a)
    b = move(a, a.ops)
    for h in hosts(b, [1, 2]):
        h.disk.cut["file"] = "tail"
        h.take(file=b.file), clean(h), h.boot()
    return signs(b) and not any(h.take(file=b.file) for h in hosts(b, [1, 2])) and not moves(b) and not hand(b.file, b) and moves(b)


def torn_count(w):
    """Three offers of false tags are tested, the write of the fourth count is torn, and one more offer is tested. The count that loads then lies below four."""
    a = first(w)
    b = Com(w, ops(w, "def"), 2, 1, a)
    Move(a, b).start().add().store()
    h = b.host(1)
    offer = lambda: (h.send_tags(com=b.hash, j=1), h.mark(com=b.hash, j=1, tags={j: w.rng.bytes(32) for j in (2, 3)}))
    [offer() for _ in range(3)]
    h.disk.cut["count"] = "tail"
    offer(), h.boot(), offer()
    must(sum(r[1:] == ("mark", "all tags") for r in w.refused) == 4)
    return max(x or 0 for x in map(h.disk.read, h.disk.all("count"))) < 4


def tags_stay(w, file=False):
    """A write is cut between tags and share, the place is given up or ended by a higher file, and its host is read."""
    a = first(w)
    b = Com(w, ops(w, "def", "d"), 2, 1, a)
    m, e = Move(a, b).start().add(), b.host(2)
    e.disk.cut["share"] = "before"
    m.store(), boot(e)
    if file:
        must(e.take(file=move(a, ops(w, "ghi"), order=2).file))
    else:
        must(b.ops[1].say("give_up", ek=b.ek(2)))
    w.read(e)
    tags = dict(column(m.tags, 3, "tags"), **{})
    tags[2] = must(e.disk.read(("tags", (b.hash, 2))))["sent"][3]
    b.host(3).mark(com=b.hash, j=3, tags=tags)
    return false(b, filed(b, a.gk["handle"], [1, 3]))


def counted_out(w):
    """An erasure is cut before the share, the file fails from then on, and the operator reads the state."""
    a = first(w, bad="a")
    b, o = move(a, ops(w, "def")), a.ops[1]
    o.host.disk.cut["wipe share"] = 1
    o.host.take(file=b.file)
    [o.host.disk.damage(f) for f in o.host.files(a.key)]
    o.host.boot()
    return o.ended(a.ek(2)) and shown(a, o.host)


def stale(w):
    a = first(w)
    b = move(a, ops(w, "def"))
    b.host(1).take(file=b.file)
    c = move(a, [b.ops[0]] + ops(w, "gh"), order=2)
    hand(c.file, c)
    return lost(c) or shown(a, *hosts(a), *hosts(b, [2, 3]))


def tables(w, how):
    """With power and torn, signing stops and comes back once the table is written again from the copy of another honest host. With second and all, no honest host keeps a copy after a restart."""
    a = first(w)
    copy = lambda h: h.copy(table=must(spare(a)))
    if how == "power":
        b = Com(w, ops(w, "def", "d"), 2, 1, a)
        m = Move(a, b).start().add()
        b.host(2).disk.cut["table"] = "before"
        m.store(), boot(b.host(2)), marks(b)
        hand(must(filed(b, a.gk["handle"], [1, 3])), b)
        return not signs(a) and not signs(b) and copy(b.host(2)) and signs(b)
    if how == "second":
        Keygen(Com(w, a.ops, 2, 0)).mask().upload().store(), boot(*hosts(a))
        return lost(a)
    b = Com(w, a.ops, 2, 1, a)
    m = Move(a, b).start().add()
    cut = hosts(a, None if how == "all" else [1, 2])
    for h in cut:
        h.disk.cut["table"] = "tail"
    m.store(), clean(*cut), boot(*cut)
    return lost(a, b) if how == "all" else not signs(a) and not signs(b) and all(map(copy, cut)) and signs(a)


def unstored(w, how):
    """Line 2 of the new committee holds no whole share. Line 1 cheats, and line 3 is led to a mark or to a key file."""
    a = first(w)
    b = Com(w, ops(w, "de", "d") + ([a.ops[2]] if how == "place" else ops(w, "f")), 2, 1, a)
    m, e, f = Move(a, b).start().add(), b.host(2), b.host(3)
    if how in ("early", "hole"):
        e.disk.cut.update(dict(tags="before") if how == "early" else dict(share="hole"))
        m.store(), boot(e)
    else:
        m.store([1, 3])
    tags = column(m.tags, 3, "tags")
    if how == "early" and (b.gk["handle"], 2) in w.early:
        tags[2] = w.early[b.gk["handle"], 2][3]
    if how == "hole":
        tags[2] = must(e.send_tags(com=b.hash, j=2))["tags"][3]
    if how == "due":
        tags = f.send_tags(com=b.hash, j=3).get("due", tags)
    if how not in ("none", "place"):
        f.mark(com=b.hash, j=3, tags=tags)
    return false(b, filed(b, a.gk["handle"], [1, 3]))


def stored(w, how):
    """All store and the tags are withheld. Line 2 is given up, retired or cut at its mark. The file comes later, and the cheater leaves."""
    a = first(w)
    b = Com(w, ops(w, "def", "d"), 2, 1, a)
    m, p, e = Move(a, b).start().add().store(), (b.hash, 2), b.host(2)
    if how == "flaky":
        e.disk.flaky.add(("share", p))
    if how in ("give", "flaky"):
        b.ops[1].say("give_up", ek=b.ek(2))
    if how == "retire":
        b.ops[1].say("retire")
    if how == "mark":
        e.disk.cut.update(share="tail", mark="tail")
        marks(b, m.tags, [2]), boot(e)
    if how == "unsent":
        boot(b.host(3))
    if how == "damage":
        b.host(3).disk.damage(("share", (b.hash, 3)))
    clean(e), marks(b, m.tags, [1, 3])
    file = must(filed(b, a.gk["handle"], [1, 3]))
    hand(file, b)
    if how in ("give", "flaky"):
        return signs(b) and not moves(b)
    return lost(a, b) or false(b, file)


def late_store(w):
    a = first(w)
    b = Com(w, ops(w, "def", "d"), 2, 1, a)
    m = Move(a, b).start().add()
    b.ops[1].say("give_up", ek=b.ek(2))
    m.store([2])
    return shown(a, b.host(2))


def false_file(w, how):
    """A file that erases the committee which serves."""
    a = first(w, bad="a")
    rep = dict(report(a, ZERO), order=9)
    if how == "report":
        file = must(filed(other(a, a.gk), S=[1, 2], rep=rep))
    if how == "form":
        a.ops[1].say("approve", com=a.hash, key=kid(a.gk), j=2, S=[1, 2], msg=form(rep))
        file = dict(report=rep, sig=must(session(a, [1, 2], form(rep), msg=form(rep), form_=1)))
    if how == "junk":
        file = dict(report=rep, sig=w.rng.bytes(32))
    if how == "order":
        file = dict(a.file, order=9)
    if how == "own":
        file = a.file
    if how in ("key", "unknown"):
        c, D, _ = dealing(w, a.ops, corrupt=True) if how == "key" else (None, Dealer(w, True), None)
        rep = dict(rep, gk=dict(a.gk, pk=D.pk, th=H(w.tab[D.pk])))
        file = dict(report=rep, sig=w.forge(D.pk, form(rep)))
    if how == "table":
        b = Com(w, a.ops[1:] + ops(w, "d"), 2, 1, other(a, dict(a.gk, th=H(b"false"))), slip=True)
        file = move(a, ops(w, "efg"), order=2).file
        [h.take(file=file) for h in hosts(b)]
        return shown(a, *hosts(a))
    [h.take(file=file) for h in hosts(a)]
    return lost(a)


def stranger(w):
    c = Com(w, ops(w, "abc"), 2, 0, kind="deal")
    S = Dealer(w, True)
    [c.ops[j - 1].link(d=c.d, j=j, dealer=Dealer(w).ek) for j in c.all()]
    [c.host(j).dealt(**m) for j, m in S.deal(d=c.d, lines=c.lines, links={1: dict(ct=b"x", sig=b""), 2: dict(ct=b"y", sig=b"")}).items()]
    _, D, r = dealing(w, None, c=c)
    return not D.publish(reports=r)


def other_link(w):
    """A host has places in two dealings. The corrupt dealer of one hands a record to the place of the other, under the key of its own link."""
    c, S = Com(w, ops(w, "abc"), 2, 0, kind="deal"), Dealer(w, True)
    z, D = Com(w, [c.ops[1]] + ops(w, "xy"), 2, 0, kind="deal"), Dealer(w)
    links = {j: must(c.ops[j - 1].link(d=c.d, j=j, dealer=D.ek)) for j in c.all()}
    c.host(2).dealt(**S.deal(d=c.d, lines=c.lines, links={2: must(z.ops[0].link(d=z.d, j=1, dealer=S.ek))})[2])
    out = must(D.deal(d=c.d, lines=c.lines, links=links))
    return not D.publish(reports={j: x["stored"] for j, m in out.items() if (x := c.host(j).dealt(**m))})
