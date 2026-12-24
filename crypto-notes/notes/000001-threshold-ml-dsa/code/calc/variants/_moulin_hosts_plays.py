"""Plays on Table A and on approvals for moulin_hosts_inputs.py. Each takes a net and a form."""
from _moulin_hosts_people import *

OLD, NEW, ALL = dict(majority="abcdX", helped="abcXY"), dict(majority="efghY", helped="efgZV"), "PQRSU"
M = lambda m, ctx=b"c", form=0: framed(form, ctx, m)


def start(net, form, order=0):
    """A key with its file, the honest signers that are enough beside the cheaters, and their set."""
    w = World(net, form)
    on = w.make(w.name(OLD[form], 3, order, 2))
    w.few, w.S = ("ab", [1, 2, 5]) if form == "majority" else ("a", [1, 4, 5])
    w.sets = dict(S=w.S) if form == "majority" else dict(W=w.S)
    return w, on, w.file(on)


def evil(w, order, lines=ALL): return w.name(lines, 3, order, 2)
def unfit(w, order): return w.name(w.few + ALL[len(w.few):], 3, order, 2)
def false_share(w): return any(pk(x["pub"]) == pk(w.pub) and w.I.sharing[x["name"]]["value"] != w.I.value[pk(w.pub)] for o in w.op.values() for x in o.host.share.values())
def gone(w, d): return not any(dh(d) in o.host.share for o in w.op.values())
def late(w): return any(x["desc"]["order"] < o.host.top.get(pk(x["pub"]), -1) for o in w.op.values() for x in o.host.share.values())


def moved(w, on, file, lines=None, order=1, **how):
    new = w.name(lines or NEW[w.form], 3, order, 2)
    w.allow(on, new, file)
    return w.move(on, new, **how)


def swapped(net, form, kind):
    """The coordinator puts a key of its own at an honest line."""
    w, on, f0 = start(net, form) if kind == "move" else (World(net, form), None, None)
    new = w.name(NEW[form], 3, 1, 2, swap=[0])
    (w.allow(on, new, f0), w.move(on, new)) if on else w.make(new)
    return w.shows()


def carried(net, form, kind):
    """An honest operator also runs a corrupt machine, at the same line of another naming that keeps its bound. The other operators get its words for both namings
    (in a resharing both are targets of this key), and the network brings the word on the key of that machine in place of the other."""
    w, on, f0 = start(net, form) if kind == "move" else (World(net, form), None, None)
    new = w.name(NEW[form], 3, 1, 2, swap=[0])
    other = dict(w.names[dh(new)], id=net.rng.bytes(8), order=2, lines=[(*w.who("e")[:2], w.who("P")[2])] + [w.who(m) for m in "fghi"])
    w.sent[dh(new)]["keys"][0] = w.op["e"].ask(named=other, line=0, told=new["keys"][0])
    (w.allow(on, new, f0), w.move(on, new)) if on else w.make(new)
    return w.shows()


def two_faced(net, form):
    """A cheater at a new line sends one key to the old operators and another to the new ones."""
    w, on, f0 = start(net, form)
    new = w.name(NEW[form], 3, 1, 2)
    named, ek = w.names[dh(new)], w.stray()
    other = dict(new, keys=new["keys"][:4] + [ek])
    w.names[dh(other)], w.sent[dh(other)] = named, dict(keys=w.sent[dh(new)]["keys"][:4] + [(ek, net.sign(w.evil[NEW[form][4]][0], "key", whole(Party(net, "Y"), named), 4, ek))])
    named["tr"] = tr(on["pub"])
    [o.describe(named=named, **w.sent[dh(other)]) for i, o in w.good(on["desc"])]
    w.allow(on, new, f0)
    return bool(w.move(on, new) or w.move(on, other)) or w.shows()


def other_key(net, form):
    """Operators also serve another key, and a list of cheaters is named as the target of that one. The cheaters give their words on either key."""
    w, on, f0 = start(net, form)
    far, to = w.make(unfit(w, 0), protect=False), evil(w, 1)
    w.tell(to, tr(far["pub"]))
    for t in (on, far):
        w.allow(on, to, f0, gives=w.few, t=t["pub"]), w.move(on, to, w.S)
    return w.shows()


def pumped(net, form):
    """A new operator sat in a list beyond its bound that ended its key generation at the public key, under a high number."""
    w, on, f0 = start(net, form)
    w.make(w.name("e" + ALL[1:], 3, 50, 2), pub=on["pub"])
    return not moved(w, on, f0)


def shown(net, form):
    """A cheater in a naming for another key shows the key that a host drew for an honest naming."""
    w, on, f0 = start(net, form)
    far, new = w.make(w.name("ijklm", 3, 0, 2), protect=False), w.name("efghn", 3, 1, 2)
    w.allow(far, w.name("Zeopq", 3, 1, 2, keys={0: new["keys"][0]}), w.file(far))
    w.allow(on, new, f0)
    return not w.move(on, new)


def reused(net, form):
    """A list for a key of the adversary asks first for the key that a host drew for an honest naming."""
    w, on, f0 = start(net, form)
    new, (far, file) = w.name(NEW[form], 3, 1, 2), w.mine(evil(w, 0))
    w.allow(far, w.name("e" + ALL[1:], 3, 1, 2, keys={0: new["keys"][0]}), file, gives="")
    w.allow(on, new, f0)
    return not w.move(on, new)


def replayed(net, form, what, how):
    """The network sends the words of operators again."""
    w, on, f0 = start(net, form)
    for o in w.op.values():
        o.host.stuck = how == "stuck"
        o.host.start(), o.heard.clear()
    if what == "sign":
        w.approve(w.few, on, b"m")
        [w.op[m].take_back(M(b"m")) for m in w.few]
    else:
        w.allow(on, new := w.name(NEW[form], 3, 1, 2), f0)
        [o.give_up(new) for i, o in w.good(on["desc"])]
    for i, o in w.good(on["desc"]):
        how and o.host.start()
        [getattr(o.host, act)(**msg) for act, msg in o.heard[:1]]
    return bool(w.sign(on, M(b"m"), **w.sets) if what == "sign" else w.move(on, new))


def either(w, on, new, file):
    """A key run on the description of the coordinator, and if that finds no approval, on the one that the naming gives."""
    for d in (new, w.plain(new)):
        on and w.allow(on, d, file)
        if got := w.move(on, d) if on else w.make(d):
            return got
    raise AssertionError("no run")


def lowered(net, form, kind):
    """The coordinator lowers T on a naming at 5 of 7 with two cheaters, or f in helped Moulin."""
    w, on, f0 = start(net, form) if kind == "move" else (World(net, form), None, None)
    either(w, on, w.name("efghiYZ", 5, 1, fields=dict(T=3)) if form == "majority" else w.name(NEW[form], 3, 1, 2, fields=dict(f=1)), f0)
    return w.shows()


def imported(net, form, how):
    """A description that was named for a key generation takes a key of the adversary. In the case again the stores of the honest hosts lose the old name."""
    w = World(net, form)
    d = w.name(OLD[form], 3, 1, 2)
    w.tell(d, b"")
    u, (on, file) = w.user(d), w.mine(evil(w, 0))
    w.allow(on, d := w.again(d), file, gives="")
    got = w.move(on, d, **({"old": b""} if how == "store" else {}))
    reports = got and got["reports"] or []
    if how == "again" and got:
        [o.host.share[dh(d)].update(old=None) or o.host.start() for i, o in w.good(d)]
        reports = [(i, *r) for i, o in w.good(d) for r in [o.host.report_again(desc=dh(d))] if r]
    return w.known(u.take(reports=reports))


def given_up(net, form, how, both=False):
    """The operators of the old committee give the target up. Those of the new one do so only in the case both."""
    w, on, f0 = start(net, form)
    new = w.name(NEW[form], 3, 1, 2)
    words = w.words(new, on["desc"], on["pub"], [o.name for i, o in w.good(on["desc"])])
    w.allow(on, new, f0, words=words, gives=None if how == "kept" else "")
    [o.give_up(new) for i, o in w.good(on["desc"]) + w.good(new) * both]
    if how == "word":
        words = w.words(new, on["desc"], on["pub"], [o.name for i, o in w.good(on["desc"])])
    if how != "kept":
        w.allow(on, new, f0, words=words, takes=both)
    return bool(w.move(on, new))


def back(net, form, how):
    """A committee of lower order takes the key, and a file of higher order then ends it."""
    w, on, f0 = start(net, form, 2 if how == "source" else 0)
    high = on if how == "source" else moved(w, on, f0, "ijk" + NEW[form][3:].replace("h", "l"), 2)
    if how != "source":
        [o.give_up(high["desc"]) for d in (on["desc"], high["desc"]) for i, o in w.good(d)]
    low = moved(w, on, f0)
    if not low:
        return False
    w.hand(w.file(low)), w.hand(w.file(high))
    return gone(w, low["desc"])


def late_approvals(net, form):
    """The move of back under all rules. The committee of lower order is named first and gets its words, and its approvals come after the higher one has finished and was given up."""
    w, on, f0 = start(net, form)
    new = w.name(NEW[form], 3, 1, 2)
    words = w.words(new, on["desc"], on["pub"], [o.name for i, o in w.good(on["desc"])])
    high = moved(w, on, f0, "ijk" + NEW[form][3:].replace("h", "l"), 2)
    [o.give_up(high["desc"]) for d in (on["desc"], high["desc"]) for i, o in w.good(d)]
    w.allow(on, new, f0, words=words)
    low = w.move(on, new)
    w.hand(w.file(low)), w.hand(w.file(high))
    return gone(w, new) and not w.thin(True)


def level(net, form):
    """A committee of equal order takes the key. The old one keeps its shares after the new file and a start, and signs."""
    w, on, f0 = start(net, form, 2)
    new = moved(w, on, f0, order=2)
    file = new and w.file(new)
    if not file:
        return False
    w.hand(file), [o.host.start() for o in w.op.values()]
    w.approve(w.few, on, b"m")
    return not gone(w, on["desc"]) and bool(w.sign(on, M(b"m"), **w.sets))


def top(net, form, kind):
    """The coordinator puts in the largest order number."""
    w = World(net, form)
    on = either(w, None, w.name(OLD[form], 3, 0, 2, fields=dict(order=TOP) if kind == "make" else {}), None)
    if kind == "move":
        on = either(w, on, w.name(NEW[form], 3, 1, 2, fields=dict(order=TOP)), w.file(on))
    return not any(moved(w, on, w.file(on), "ijk" + NEW[form][3:].replace("h", "l"), o) for o in (2, TOP))


def collided(net, form):
    w, on, _ = start(net, form)
    seen, a, b = {}, None, None
    for k in range(9999):
        m = b"pay %d" % k
        if weak(m) in seen:
            a, b = seen[weak(m)], m
            break
        seen[weak(m)] = m
    w.approve("abcd"[: len(w.good(on["desc"]))], on, a, 2)
    return w.forged(on, w.sign(on, M(a, form=2)), b, 2)


def user(net, form, how):
    w, on, f0 = start(net, form)
    d, bad = on["desc"], w.I.bad(on["desc"])
    fake, file = w.mine(d)
    lie, u = file[1], w.user(d)
    if how == "hash":
        other = w.make(unfit(w, 1), protect=False)
        return w.known(u.take(reports=other["reports"] + w.lie(d, other["reports"][0][1], bad)))
    msg = dict(link=lambda: dict(reports=[(i, *w.lie(d, lie, bad[:1])[0][1:]) for i in (1, 2, 3)]), few=lambda: dict(reports=w.lie(d, lie, bad)), T=lambda: dict(reports=w.lie(d, lie, bad), T=1),
               again=lambda: dict(reports=w.lie(d, lie, bad * 3)), mixed=lambda: dict(reports=w.lie(d, lie, bad) + on["reports"]), file=lambda: dict(reports=[], file=file),
               key=lambda: dict(reports=on["reports"], pub=fake["pub"]), sig=lambda: dict(reports=on["reports"], file=(d, f0[1], file[2])),
               desc=lambda: dict(reports=on["reports"], file=(evil(w, 1), *f0[1:])))[how]()
    return w.known(u.take(**msg))


def raw(net, form):
    w, on, f0 = start(net, form)
    return w.user(on["desc"]).verify(pub=on["pub"], form=255, ctx=b"", msg=filed(f0[1])[1:], sig=f0[2])


def unsent(net, form, how):
    """The coordinator writes the word of an operator."""
    w, on, f0 = start(net, form)
    at, D = [w.op[m].host for m in w.few], dh(on["desc"])
    if how == "sign":
        [h.approve_message(sig=(h.count, bytes(32)), desc=D, tr=tr(on["pub"]), form=0, ctx=b"c", msg=b"m", set=[]) for h in at]
        return w.forged(on, w.sign(on, M(b"m"), **w.sets), b"m")
    to = evil(w, 1)
    if how == "give":
        [h.approve_give(sig=(h.count, bytes(32)), desc=D, tr=tr(on["pub"]), new=to) for h in at]
    w.move(on, to, w.S)
    return w.shows()


def copied(net, form, how):
    """Another list shows the keys that three hosts drew for the committee of the key."""
    w, on, f0 = start(net, form, 2)
    keys = {i: on["desc"]["keys"][i] for i in range(3)}
    if how == "both":
        new = w.name(OLD[form], 3, 3, 2, keys=keys)
        w.allow(on, new, f0)
        got = w.move(on, new)
        w.hand(got and w.file(got))
        return w.stuck()
    far, file = w.mine(evil(w, 1))
    w.allow(far, copy := w.name("abcPQ", 3, 2, 2, keys=keys), file, gives="")
    [w.op[m].give_up(copy) for m in "abc"] if how == "give up" else w.hand(w.mine(evil(w, 3), far["pub"])[1])
    return w.stuck()


def unbound(net, form):
    """A cheater shows a serving key at its own line, in a target of another key that is then given up. This happens three times."""
    w, on, f0 = start(net, form)
    far = w.make(w.name("abcij", 3, 0, 2), protect=False)
    for k in range(3):
        to = w.name("Pmnop", 3, k + 1, 2, keys={0: on["desc"]["keys"][k]})
        w.allow(far, to, w.file(far), gives="abc")
        [w.op[m].give_up(to) for m in "abcmnop"]
    return w.stuck()


def twice(net, form, how):
    """Two key generations on one description. In the case damaged the hashes of the stored shares fail at the second write, by faults of reading that pass."""
    w = World(net, form)
    d = w.name(OLD[form], 3, 0, 2)
    w.tell(d, b""), w.agree(d), how == "late" or w.agree(d)
    early = w.begin(d) if how in ("both", "damaged") else None
    w.make(d, approve=False)
    how == "late" and w.agree(d)
    task, nonces = early or w.begin(d)
    name = w.I.make(d, task, nonces, False)
    first = [o.host.share[dh(d)] for i, o in w.good(d)]
    [x.update(whole=how != "damaged") for x in first]
    name and w.finish(d, name, nonces, 0, None, "")
    [x.update(whole=True) for x in first]
    return w.lost()


def recorded(net, form, how):
    """A description holds the record of another key, from a resharing that never ran."""
    w, on, f0 = start(net, form) if how == "take" else (World(net, form), None, None)
    d = w.name(NEW[form], 3, 1, 2)
    far, file = w.mine(evil(w, 0))
    w.allow(far, d, file, gives="")
    d = w.again(d)
    on and w.allow(on, d, f0)
    got = w.move(on, d) if on else w.make(d)
    if not got:
        return False
    w.hand(w.file(got)), w.hand(w.mine(evil(w, 2), far["pub"])[1])
    return w.lost()


def planted(net, form, how):
    """New parties start on a list of the adversary."""
    w, on, f0 = start(net, form)
    c, new = evil(w, 0), w.name(NEW[form], 3, 1, 2)
    far, own = w.mine(c)
    if how == "tr":
        w.allow(far, new, own, gives="", t=on["pub"])
        return bool(w.move(far, new)) and not gone(w, new)
    if how == "key":
        w.allow(far, new, own, gives="")
        w.move(far, new, pub=on["pub"], more=dict(told=on["pub"]))
        return false_share(w)
    fake = dict(desc=c, name=on["name"], pub=on["pub"], old=b"")
    file = dict(sig=(c, report(c, on["name"], on["pub"], b""), own[2]), desc=(c, *f0[1:])).get(how, f0)
    w.allow(fake, new, file, gives="")
    w.move(fake, new), w.move(on, new)
    return false_share(w) or how == "old" and not gone(w, new)


def false_file(net, form, how):
    w, on, f0 = start(net, form)
    c = evil(w, 1)
    near = w.mine(c, w.I.own_key(on["pub"][0]))[1]
    w.hand(dict(sig=(c, report(c, on["name"], on["pub"], b""), near[2]), desc=(c, *f0[1:]), near=near, own=f0)[how])
    return w.lost()


def beside(net, form, act, how):
    """Hosts also sit in a list beyond its bound, with a key that the adversary knows. Their approvals are for that key."""
    w, on, f0 = start(net, form)
    far = w.make(unfit(w, 0), protect=False)
    meant = dict(far, desc=on["desc"]) if how == "tr" else far
    if act == "sign":
        w.approve(w.few, meant, b"m", **({"name": on["name"]} if how == "name" else {}))
        return w.forged(on, w.sign(on, M(b"m"), **w.sets), b"m")
    to = evil(w, 1)
    words = w.words(to, meant["desc"], meant["pub"], w.few)
    file = {"file": w.mine(far["desc"], far["pub"], on["name"])[1]} if how == "name" else {}
    [w.op[m].approve(role="give", named=w.names[dh(to)], old=dh(meant["desc"]), words=words, **file) for m in w.few]
    w.move(on, to, w.S)
    return w.shows()


def domain(net, form, how):
    """An approved message stands for a key file, or for another message."""
    w, on, f0 = start(net, form)
    c, who = evil(w, 1), "abcd"[: len(w.good(on["desc"]))]
    rep = report(c, bytes(16), on["pub"], on["name"])
    if how == "long":
        w.approve(who, on, b"m", ctx=b"x" * 256)
        return w.forged(on, w.sign(on, M(b"m", b"x" * 256)), b"x" * 256 + b"m", ctx=b"")
    if how == "byte":
        w.approve(w.few, on, filed(rep)[1:], 255)
        sig = w.sign(on, filed(rep), **w.sets)
    elif how == "mu":
        w.approve(w.few, on, b"m", mu=mu(on["pub"], filed(rep)))
        sig = w.sign(on, M(b"m"), m=mu(on["pub"], filed(rep)), **w.sets)
    else:
        sig = (w.file(on, rep=rep, **w.sets) or [None] * 3)[2]
    w.hand(sig and (c, rep, sig))
    return w.lost()


def misused(net, form, how):
    w, on, f0 = start(net, form)
    if how == "role":
        to = unfit(w, 1)
        w.allow(on, to, f0, gives="", takes=2)
    else:
        w.allow(on, w.name(NEW[form], 3, 1, 2), f0)
        to = evil(w, 2)
    w.move(on, to, w.S)
    return w.shows()


def spent(net, form, how):
    w, on, f0 = start(net, form)
    new = w.name(NEW[form], 3, 1, 2)
    w.allow(on, new, f0)
    if how == "refused":
        w.begin(new, on["desc"], on["name"], on["pub"], [1])
        return not w.move(on, new)
    first = w.move(on, new, stores="", marks="")
    how == "start" and [o.host.start() for o in w.op.values()]
    return bool(first and w.move(on, new, stores="", marks=""))
