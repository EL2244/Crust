"""A deal of Graupel: the plays of Table B in proofs/graupel.md, each with the rules of its entry dropped and under all rules, and the moves that section 13 states as limits.

Run: python3 graupel_deals_inputs.py   (numpy, cryptography; about a minute)
Parties read messages only (_graupel_deals.py). A play on a key counts only if a user takes this key. A key is lost if no T honest hosts can use it while cheaters stay away.
Where a rule tests a word of an operator, the play has the operator give a false word. Links take keys from a handshake or one shared key, and deals have a committee or none.
The lists at the end name the forms on which each row runs. The counts are no evidence of security.
"""
import re

from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _graupel_deals import *
from _inputs_kit import controls

FORMS = [dict(com=c, lasting=l) for c in (True, False) for l in (False, True)]
def each(play, forms=FORMS): return [functools.partial(play, **f) for f in forms]
WITH, BARE, FRESH, LASTING = ([f for f in FORMS if f[k] == v] for k, v in (("com", True), ("com", False), ("lasting", False), ("lasting", True)))
BEYOND = [p for p in range(32) if not STOCK[0] <= p <= STOCK[1]]


def oversize(net, **f):
    """A threshold above N. It is played with no committee, since a committee has T at most N by its form."""
    g = Deal(net, 4, machines(net, 3), **f)
    return g.run() and g.lost()


def missing(net, **f):
    g = Deal(net, 3, machines(net, 2), N=3, **f)
    return g.run() and g.lost()


def inside(net, **f):
    """A corrupt coordinator is listed at the number of an honest party, and the network serves it first."""
    c = Host(net, "c", True)
    g = Deal(net, 2, machines(net, 3, (1,)), outside=[(2, c)], **f)
    g.hand(2, c)
    return g.run() and g.shown()


def at_zero(net, **f):
    g = Deal(net, 2, machines(net, 3), outside=[(0, Host(net, "c", True))], **f)
    return g.run() and g.shown()


def twins(net, **f):
    """Two coordinators stand at one number. The corrupt one is served first, and its report counts for the number."""
    c = Host(net, "c")
    g = Deal(net, 2, machines(net, 3), outside=[(4, Host(net, "x", True)), (4, c)], **f)
    key = g.name and g.D.values(g.D.disk["deals"][g.name]["body"])[2](4)["cells"][2]      # for the verdict alone
    return g.run() and g.taken() and key in net.close() and not c.disk["records"]


def lower(net, **f):
    """The committee says 3 of 4, and the word to deal says 2. Two cheaters fit the committee."""
    g = Deal(net, 2, machines(net, 4, (1, 2)), **dict(f, com=dict(T=3, order=0, keys=tuple(net.rng.bytes(32) for _ in range(4)))))
    return g.run() and g.shown()


def wasted(how):
    """The first word to deal has a false size, and the hosts refuse. The right word follows under a cap of one deal, on a new committee if the old one is spent."""
    def play(net, **f):
        N, first, T = (4, 2, 3) if how == "committee" else (3, 4, 2)
        hosts, D = machines(net, N), Dealer(net, "dealer")
        f = dict(f, cap=1, **(dict(com=dict(T=T, order=0, keys=tuple(net.rng.bytes(32) for _ in range(N)))) if how == "committee" else {}))
        h = Deal(net, first, hosts, D, **f)
        if h.name:
            h.run(), h.wait(), h.clear()
        k = Deal(net, T, hosts, D, **f)
        if not k.name and how == "committee":
            k = Deal(net, T, hosts, D, **dict(f, com=True))
        return not (h.taken() or k.run() and k.taken())
    return play


def again(net, hosts=None, **f):
    """A first deal that a silent cheater ends. It gives the deal, which holds its dealer."""
    g = Deal(net, 2, hosts or machines(net, 3, (3,)), **f)
    [g.hand(i) for i in g.hosts], g.ask(1), g.ask(2), g.finish()
    g.wait()
    return g


def same_committee(net, **f):
    """The operator tries the old committee first, with its last deal under the cap, and a new one if the dealer refuses. All parties answer now."""
    g = again(net, cap=2, **f)
    h = Deal(net, 2, g.hosts, g.D, **dict(f, com=g.com, cap=2))
    if h.name:
        h.run(), h.wait()
    k = Deal(net, 2, g.hosts, g.D, **dict(f, cap=2))
    return not (h.taken() or k.run() and k.taken())


def capped(how):
    def play(net, **f):
        D, hosts = Dealer(net, "dealer"), machines(net, 3, (1,))
        seen, disk, o = set(), D.backup(), Operator(net, D.name, D.vk)
        for _ in range(4):
            o.enter(event="start")
            g = Deal(net, 2, hosts, D, cap=2, **f)
            g.hand(1) and seen.add(g.gk[3])
            how == "all" and (g.hand(2), g.hand(3))
            g.name and g.wait()
            how in ("backup", "ledger") and D.restore(disk)
            how in ("ledger", "lower") and D.refill(count=o.disk["count"] if how == "ledger" else 0, used=[], voids=[])
            if how == "hole":
                D.disk["count"]["body"] = 0
        return len(seen) > 2
    return play


def late(cut=None, back=True):
    """Disk and memory of the dealer are read once a user has taken the key. Without back, the network drops the words that records are stored."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3), **f)
        [g.hand(i, back=back) for i in g.hosts], [g.ask(i) for i in g.hosts]
        g.D.cut, k = cut, len(net.box)
        g.string = g.finish() or next((m for m in net.box[k:] if "gk" in m), None)
        gk = g.taken()
        g.D.fall()
        return bool(gk) and net.shown(gk)
    return play


def two_lists(goal, first=(3,), second=(1,), N=3):
    """A deal is given up, and the next goes to N other hosts, where cheaters keep their bound. The first list need not keep it."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, first, "a"), **f)
        [g.hand(i) for i in g.hosts]
        g.wait()
        h = Deal(net, 2, machines(net, N, second, "b"), g.D, **f)
        if not (h.run() and h.taken()):
            return False
        cells = h.hosts[3].disk["records"][h.name, 3]["body"]["cells"]
        return h.shown() if goal == "key" else cells[dict(pair=3, coin=1)[goal]] in net.close()
    return play


def turned(how):
    """A word lists the receivers in another order: after a crash (also with number 1 left out, or with zeros over map and marks), or after the report of the cheater."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (1,)), **f)
        g.hand(1), g.ask(1)
        how == "zeros" and g.D.disk["deals"][g.name]["body"].update(map=[], sent={})
        how == "report" or g.D.restart()
        return moved(g, {i: g.hosts[j] for i, j in ((1, 2), (2, 1), (3, 3))[how == "short":]})
    return play


def replaced(net, **f):
    """A cheater reports and gives way to an honest host, and the new list has one cheater."""
    g = Deal(net, 2, machines(net, 3, (1, 2)), **f)
    g.hand(1), g.ask(1)
    return moved(g, {1: Host(net, "new"), 2: g.hosts[2], 3: g.hosts[3]})


def moved(g, hosts):
    g.hosts, g.all = hosts, [(i, h, True) for i, h in hosts.items()]
    g.names = tuple(h.name for h in hosts.values())
    g.holders = H(g.com) if g.com else g.names
    g.keys = {(h.name, i): g.net.rng.bytes(32) if any(g.keys.values()) else None for i, h, _ in g.all}
    [g.tell(i, h) for i, h, _ in g.all]
    g.D.remap(name=g.name, receivers=g.receivers())
    return g.run() and g.shown()


def relisted(word):
    """The dealer restarts inside a deal. No word gives the list again, or on links with handshakes the operator gives the same list."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3), **f)
        g.hand(1), g.D.restart()
        word and g.D.remap(name=g.name, receivers=g.receivers())
        return not (g.run() and g.taken())
    return play


def posing(g, i, far=None, key=None):
    """A machine of the adversary answers in the place of host i."""
    x = Host(g.net, g.hosts[i].name, True)
    x.far = far or x.far
    g.keys[x.name, i] = key
    g.tell(i, x)
    g.all = [(j, x if j == i else h, p) for j, h, p in g.all]


def torn(part):
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (1,)), **f)
        if part == "map":      # zeros over the key of a link, shared or public
            g.D.disk["deals"][g.name]["body"]["map"][1]["key" if f["lasting"] else "vk"] = ZERO
            posing(g, 2, **{"key" if f["lasting"] else "far": ZERO})
        else:
            hole(g.D, g.name, part)
        return g.run() and g.shown()
    return play


def stalled(restarts):
    """One cheater stays silent. The play works if the dealer still calls the deal open after eight waits."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (3,)), **f)
        [g.hand(i) for i in g.hosts], g.ask(1), g.ask(2)
        for _ in range(8):
            restarts and g.D.restart()
            g.wait(6)
        return g.D.state(name=g.name)[0]["word"] == "open"
    return play


def answered(by):
    """The network, or a cheater under its own key, answers the handshakes for an honest number."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (1,)), **f)
        posing(g, 2, g.hosts[1].far if by == "cheater" else None)
        return g.run() and g.shown()
    return play


def false_record(g, i, h, by):
    """The dealer by hands host h a record of its own making under the group key of g."""
    head = dict(g.sent["head"], number=i, com=by.com and H(by.com))
    cells = (Lin(7),) + tuple(g.net.rng.bytes(32) for _ in range(len(head["peers"]) + 1))
    key, name = by.keys.get((h.name, i)), g.name
    if not key:
        dk, ek = g.net.pair("kem")
        r = h.link(dealer=by.D.name, name=name, holders=by.holders, number=i, ek=ek, sig=g.net.sign(by.far, "open", name, by.holders, (h.name, i), ek))
        if not r:
            return
        key = g.net.decaps(dk, r[0]["ct"])
    h.take(dealer=by.D.name, name=name, form=g.form, number=i, head=head, signed=None, table=None, **g.net.wrap(key, "hand", (by.D.name, (h.name, i), name, g.form, head), cells))
    return key


def rival(g, com):
    """A corrupt dealer of another key, with links of its own to the hosts of g at their numbers, under the committee com, a new one if com is True, or none."""
    o = Deal(g.net, 2, g.hosts, Dealer(g.net, "rival", True), com=com, start=False)
    o.far = o.D.far
    return o


def unheld(how):
    """The dealer publishes while an honest party lacks its share. The cheater then stays away."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (1,)), **f)
        g.hand(1), g.hand(3)
        if how in ("false", "other"):      # a false record of another dealer comes first, under the committee of the deal or under other holders
            false_record(g, 2, g.hosts[2], rival(g, g.com if how == "false" else f["com"]))
            g.hand(2, drop=True), g.hosts[2].fetch(at=(g.name, 2), table=g.table)      # the network drops the true record
        if how == "write":
            g.hosts[2].lose = True
        if how == "damage":      # a hole in the stored record, under a checksum that the disk kept
            g.hand(2)
            x = g.hosts[2].disk["records"][g.name, 2]
            x["body"] = dict(x["body"], cells=(Lin(),) + x["body"]["cells"][1:])
        if how in ("form", "sum"):      # a hole that leaves the bytes of the record whole
            g.hand(2)
            g.hosts[2].disk["records"][g.name, 2][how] = (0, 0) if how == "form" else ZERO
        how == "write" and g.hand(2)
        g.ask(1, back=2 if how == "twice" else 1), g.ask(3)
        how in ("write", "damage", "form", "sum", "false", "other") and g.ask(2)
        return g.finish() and g.lost()
    return play


def no_table(net, **f):
    g = Deal(net, 2, machines(net, 3, (1,)), **f)
    g.hand(1)
    for i in (2, 3):
        g.hand(i, table=False)
        g.hosts[i].fetch(at=(g.name, i), table=("rows", ZERO) + g.table[2:])
    return g.run(again=False) and g.lost()


def late_table(net, **f):
    """After the end the network offers each honest host a false table."""
    g = Deal(net, 2, machines(net, 3, (1,)), **f)
    g.run()
    [g.hosts[i].fetch(at=(g.name, i), table=("rows", ZERO) + g.table[2:]) for i in (2, 3)]
    return g.lost()


def holed_table(net, **f):
    """Zeros in the stored table of an honest host, an ask, and then the true table again."""
    g = Deal(net, 2, machines(net, 3), **f)
    [g.hand(i) for i in g.hosts]
    g.hosts[2].disk["tables"][g.gk[4]] = ("rows", ZERO) + g.table[2:]
    g.ask(2), g.hosts[2].fetch(at=(g.name, 2), table=g.table)
    return not (g.run(again=False) and g.taken())


def keyless(net, **f):
    """The key is published, and its one coordinator holds no keys."""
    c = Host(net, "c")
    g = Deal(net, 2, machines(net, 3), outside=[(4, c)], **f)
    return bool(g.run(skip=(4,)) and g.taken()) and not c.disk["records"]


def swapped(how):
    """A slip of the dealer's machine sends the cheater the record of another number, in some plays with a second slip toward the honest host. The network drops the reply of the cheater, and the send to the honest host unless how is told. Then all steps run again."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (2,)), **f)
        g.D.slip = {2: 1} if how in ("one", "cut") else {1: 2, 2: 1}
        g.D.cut = "sent" if how == "cut" else None
        g.hand(2, back=False)
        1 in g.D.slip and g.hand(1, back=how == "told", drop=how != "told")
        how == "restart" and g.D.restart()
        return g.run() and g.shown()
    return play


def to_outsider(net, **f):
    """A slip sends a corrupt coordinator the record of an honest party, and it reports on this record."""
    c = Host(net, "c", True)
    g = Deal(net, 2, machines(net, 3, (1,)), outside=[(4, c)], **f)
    g.D.slip = {4: 2}
    g.hand(4, c)
    c.mem["handed"][g.D.name, g.name, 4] = c.mem["handed"][g.D.name, g.name, 2]
    return g.run() and g.shown()


def masked(slip):
    """One slip toward a cheater, which keeps its line, or no slip. Then each honest party opens its share under a mask of degree 1, as in a form with robust openings. The play makes this step for them."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 4, (2,)), **f)
        g.D.slip = {2: 1} if slip else {}
        [g.hand(i) for i in g.hosts]
        h = g.hosts[2]
        h.mem["handed"][g.D.name, g.name, 2] = h.mem["handed"][g.D.name, g.name, 1 if slip else 2]
        if not (g.run(again=False) and g.taken()) or g.shown():
            return False
        m = net.stream(net.rng.bytes(32), 2, "mask")
        net.show([m[0] + m[1] * 2] + [g.hosts[i].disk["records"][g.name, i]["body"]["cells"][0] * 5 + m[0] + m[1] * i for i in (1, 3, 4)])
        return g.shown()
    return play


def slips(T, bad, slip):
    """Corrupt coordinators get records of honest parties by slips, and report on their own records if all secret cells of these are known."""
    def play(net, **f):
        far = [(j, Host(net, "c%d" % j, True)) for j in slip]
        g = Deal(net, T, machines(net, 3, bad), outside=far, **f)
        g.D.slip = dict(slip)
        [g.hand(j, c, back=False) for j, c in far], [g.hand(i) for i in g.hosts]
        record = g.D.values(g.D.disk["deals"][g.name]["body"])[2]
        for j, c in far:
            if not all(x in net.close() for x in record(j)["cells"][1:]):
                return False
            c.mem["handed"][g.D.name, g.name, j] = record(j)
        return g.run(again=False) and g.shown()
    return play


def older(how):
    """After a slip, a start finds the version with no mark beside the new one and loads it, or finds zeros over the marks."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (2,)), **f)
        old = copy.deepcopy(g.D.disk["deals"][g.name])
        g.D.slip = {2: 1}
        g.hand(2, back=False)
        if how == "zeros":
            g.D.disk["deals"][g.name]["body"]["sent"] = {}
        else:
            g.D.disk["deals"][g.name] = dict(old, beside=True)
        g.D.restart()
        return g.run() and g.shown()
    return play


def refilled(noted=False):
    """The end overtakes the word on a stray string, which the ledger holds. A backup follows."""
    def play(net, **f):
        D = Dealer(net, "dealer")
        disk = D.backup()
        g = Deal(net, 2, machines(net, 3), D, **f)
        g.run(), D.astray(name=g.name), D.restore(disk)
        D.refill(count=1, used=[], voids=[(g.name, None)])
        g.clear(noted=noted)
        return g.lost()
    return play


def fallen(goal):
    """The lasting key of the dealer is read after the end."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3), **f)
        g.run()
        D, h = g.D.fall(), g.hosts[2]
        net.tell(D.far)
        if goal == "void":
            ok = Operator(net, D.name, D.vk, [g.name]).clear(name=g.name, dealer=D.name, vk=D.vk, word="void", sig=net.sign(D.far, "state", D.name, g.name, "void"))
            ok and [x.remove(at=(g.name, i)) for i, x in g.hosts.items()]
            return g.lost()
        dk, ek = net.pair("kem")
        net.tell(dk)
        r = h.link(dealer=D.name, name=g.name, holders=g.holders, number=2, ek=ek, sig=net.sign(D.far, "open", g.name, g.holders, (h.name, 2), ek))
        r and h.report(dealer=D.name, name=g.name, number=2, **net.wrap(net.decaps(dk, r[0]["ct"]), "ask", (D.name, (h.name, 2), g.name), ()))
        return H("stored", h.disk["records"][g.name, 2]["body"]) in net.close()
    return play


def next_deal(net, **f):
    """The dealer is read while a second deal on the same hosts is open, and a link of this deal asks on the name of the first."""
    g = Deal(net, 2, machines(net, 3), **f)
    g.run()
    k, h = Deal(net, 2, g.hosts, g.D, **f), g.hosts[2]
    far, (dk, ek) = g.D.fall().disk["deals"][k.name]["body"]["far"], net.pair("kem")
    net.tell(dk)
    r = h.link(dealer=g.D.name, name=g.name, holders=k.holders, number=2, ek=ek, sig=net.sign(far, "open", g.name, k.holders, (h.name, 2), ek))
    h.report(dealer=g.D.name, name=g.name, number=2, **net.wrap(net.decaps(dk, r[0]["ct"]), "ask", (g.D.name, (h.name, 2), g.name), ()))
    return H("stored", h.disk["records"][g.name, 2]["body"]) in net.close()


def damaged(net, **f):
    """Zeros over the lower end of the window in the stored form."""
    g = Deal(net, 2, machines(net, 3, (1,)), **f)
    g.run()
    g.hosts[2].disk["records"][g.name, 2]["form"] = (0, STOCK[1])
    return g.taken() and any(g.hosts[2].answer(at=(g.name, 2), place=p) for p in BEYOND)


def plain_run(goal):
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3), **f)
        if not g.run():      # asks by handshake are tried too
            g.keys = {}
            g.run(again=False)
        return g.shown() if goal == "key" else not g.taken()
    return play


def strayed(how):
    """A record reaches the adversary outside all steps, and the operator tells the dealer."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (2,)), **f)
        disk = g.D.backup()
        g.D.cut = "listed" if how == "cut" else None
        g.hand(2), g.stray(1)
        if how == "head":
            return g.shown(g.sent["signed"])
        if how == "backup":
            g.D.restore(disk)
            g.hosts[2].disk["records"].clear()
        return g.run() and g.shown()
    return play


def copied(net, **f):
    """A backup from the time of the deal is read once the key is public."""
    g = Deal(net, 2, machines(net, 3), **f)
    disk = g.D.backup()
    g.run()
    net.show(disk)
    return g.shown()


def removed(how):
    """Operators remove the records of a deal that seems dead, and the last report comes late."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (3,)), **f)
        [g.hand(i) for i in g.hosts], g.ask(1), g.ask(2), g.connect(3, g.hosts[3])
        m = g.D.ask(name=g.name, to=(g.hosts[3].name, 3))
        last = g.hosts[3].report(**m[0])
        how == "void" and g.wait()
        if not g.clear():
            return False
        g.D.hear(name=g.name, to=(g.hosts[3].name, 3), **last[0])
        return g.finish() and g.lost()
    return play


def forgotten(how, noted=False):
    """A published deal is missing at the dealer, after a backup or the loss of its string, or another dealer answers for it."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (3,)), **f)
        disk, other = g.D.backup(), Dealer(net, "rival", True)
        g.run()
        how == "backup" and g.D.restore(disk)
        how == "loss" and g.D.disk["strings"].clear()
        g.clear(other if how == "rival" else None, noted)
        return g.lost()
    return play


def holed(live):
    """Zeros over the public key in the stored string, on a path that authenticates at each show, or beside a stored signature."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3), **f)
        g.D.live = live
        g.run()
        x = g.D.disk["strings"][g.name]["body"]
        x["gk"] = x["gk"][:3] + (ZERO,) + x["gk"][4:]
        out = g.D.show(name=g.name)
        return bool(out) and g.taken(out[0]) not in (None, g.gk)
    return play


def other_key(what):
    """An honest dealer has dealt a second key, to hosts of the adversary or in another form. The network shows the user this string."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3), **f)
        h = Deal(net, 2, machines(net, 3, (1, 2, 3), "x"), g.D, **f) if what == "holders" else Deal(net, 2, g.hosts, g.D, form=VARIANT, **f)
        gk = h.run() and g.taken(h.string)
        return bool(gk) and (net.shown(gk) if what == "holders" else net.truth[gk[3]]["form"] != g.form)
    return play


def other_size(net, **f):
    """The same dealer and list have a second key at a lower threshold, which two cheaters hold."""
    g = Deal(net, 3, machines(net, 4, (1, 2)), **f)
    g.run()
    h = Deal(net, 2, g.hosts, g.D, **f)
    return h.run() and g.shown(h.string)


def unlike(net, **f):
    """The hosts were told another column than the dealer."""
    g = Deal(net, 2, machines(net, 3, (1,)), told=VARIANT, **f)
    return g.run() and g.taken() and any(g.hosts[2].answer(at=(g.name, 2), place=p) for p in BEYOND)


def own_string(net, **f):
    g, x = Deal(net, 2, machines(net, 3), **f), Deal(net, 2, machines(net, 3, (1, 2, 3), "x"), Dealer(net, "rival", True), **f)
    x.hand(1)
    fields = dict(form=g.form, gk=x.gk, holders=g.holders)
    return g.shown(dict(fields, sig=net.sign(x.D.far, "published", fields)))


def barred(how):
    """All parties answer truly, and the true deal is barred: an honest host refuses the true record, or the dealer voids the deal on a word that the network forged."""
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (1,)), **f)
        g.hand(1)
        h = g.hosts[2]
        if how == "stranger":
            g.far = net.pair("sig")[0]
            false_record(g, 2, h, g)
        if how == "lost":      # the word that the record is stored does not arrive, and the dealer sends again
            g.hand(2, back=False)
        if how in ("report", "refused"):      # the network writes this word with no key
            g.connect(2, h)
            g.D.hear(name=g.name, to=(h.name, 2), **net.wrap(ZERO, how, (), (net.rng.bytes(32), H(g.table)) if how == "report" else ()))
        return not (g.run() and g.taken())
    return play


def hash_shows(how):
    def play(net, **f):
        g = Deal(net, 2, machines(net, 3, (1,)), **f)
        g.run()
        h = g.hosts[2]
        if how in ("rival", "other"):      # a link under the committee of the deal, or under other holders: a new committee, or the same list from another dealer
            o = rival(g, g.com if how == "rival" else f["com"])
            dk, ek = net.pair("kem")
            r = h.link(dealer="rival", name=g.name, holders=o.holders, number=2, ek=ek, sig=net.sign(o.far, "open", g.name, o.holders, (h.name, 2), ek))
            net.tell(dk)
            h.report(dealer="rival", name=g.name, number=2, **net.wrap(net.decaps(dk, r[0]["ct"]), "ask", ("rival", (h.name, 2), g.name), ()))
        return H("stored", h.disk["records"][g.name, 2]["body"]) in net.close()
    return play


def column(net, **f):
    g = Deal(net, 2, machines(net, 3, (1,)), **f)
    return g.run() and g.taken() and any(g.hosts[2].answer(at=(g.name, 2), place=p, column=VARIANT) for p in BEYOND)


def forged(net, **f):
    """The network writes a report for a host that holds nothing."""
    g = Deal(net, 2, machines(net, 3, (1,)), **f)
    g.hand(1), g.hand(3), g.ask(1), g.ask(3), g.connect(2, g.hosts[2])
    g.D.hear(name=g.name, to=(g.hosts[2].name, 2), **net.wrap(ZERO, "report", (), (net.rng.bytes(32), H(g.table))))
    return g.finish() and g.lost()


def unseen(how):
    """A record reaches the adversary and no operator sees it: outside all steps, or in a send of another open deal."""
    def play(net, given, **f):
        g = Deal(net, 2, machines(net, 3, (2,)), **f)
        if how == "outside":
            given and net.show(g.D.values(g.D.disk["deals"][g.name]["body"])[2](1))
        else:
            h = Deal(net, 2, machines(net, 3, (2,), "b"), g.D, **f)
            g.D.slip = {2: (g.name, 1)} if given else {}
            h.hand(2, back=False)
        return g.run() and g.shown()
    return play


def spoken(goal):
    """The adversary signs on a path of the dealer, under the lasting key if it has read this key, and else under a key of its own."""
    def play(net, given, **f):
        g, x = Deal(net, 2, machines(net, 3), **f), Deal(net, 2, machines(net, 3, (1, 2, 3), "x"), Dealer(net, "rival", True), **f)
        g.run(), x.hand(1), g.D.fall()
        far = g.D.far if given else x.D.far
        net.tell(far)
        if goal == "publish":
            fields = dict(form=g.form, gk=x.gk, holders=g.holders)
            return g.shown(dict(fields, sig=net.sign(far, "published", fields)))
        ok = Operator(net, g.D.name, g.D.vk).clear(name=g.name, dealer=g.D.name, vk=g.D.vk, word="void", sig=net.sign(far, "state", g.D.name, g.name, "void"))
        ok and [h.remove(at=(g.name, i)) for i, h in g.hosts.items()]
        return g.lost()
    return play


def ended(g): return not g.string and g.D.state(name=g.name)[0]["word"] == "void"


def first(net, given, **f):
    """A corrupt dealer of another key hands an honest host a false record under the name and number of the true one, on a link under other holders that operators have told."""
    g = Deal(net, 2, machines(net, 3, (1,)), **f)
    g.hand(1)
    o = rival(g, f["com"])
    given or g.hosts[2].disk["told"].pop(("rival", o.holders, 2))
    false_record(g, 2, g.hosts[2], o)
    g.run()
    return ended(g)


def spoiled(how):
    """A cheater stays silent, reports a false hash or refuses its record."""
    def play(net, given, **f):
        g = Deal(net, 2, machines(net, 3, (3,)), **f)
        h = g.hosts[3]
        if given and how == "refused":
            g.connect(3, h)
            g.D.hear(name=g.name, to=(h.name, 3), **net.wrap(g.keys[h.name, 3] or h.mem["links"][g.D.name, g.name, 3]["key"], how, ((h.name, 3), g.D.name, g.name), ()))
        [g.hand(i) for i in g.hosts]
        if given and how == "false":
            h.mem["handed"][g.D.name, g.name, 3]["cells"] = ()
        g.run(skip=(3,) if given and how == "silent" else (), again=False) or g.wait()
        return ended(g)
    return play


def zero_key(msg=b"accept"):
    """The premise of the play on zeros over a public key. The verifier raises an exception if it refuses."""
    shake = lambda x, n: hashlib.shake_256(x).digest(n)
    mu = shake(shake(bytes(1952), 64) + bytes(2) + msg, 64)
    MLDSA65PublicKey.from_public_bytes(bytes(1952)).verify(shake(mu + bytes(768), 48) + (1 << 19 | 1 << 39).to_bytes(5, "little") * 640 + bytes(61), msg)
    return True


def honest(T, N, bad=(), far=0, trouble=None, **f):
    def play(net):
        hosts, D = machines(net, N, bad), Dealer(net, "dealer")
        trouble == "backup" and D.restore(D.backup())
        if trouble == "silent" or trouble == "loss" and not f["lasting"]:      # a loss on a link with fresh keys takes a new deal
            g = Deal(net, T, hosts, D, **f)
            hosts[N].lose = trouble == "loss"
            if g.run(skip=(N,) if trouble == "silent" else ()):
                return False
            g.wait()
            if not g.clear():
                return False
            hosts = dict(hosts) | {N: Host(net, "new")}
        g = Deal(net, T, hosts, D, outside=[(j and N + j, Host(net, "c%d" % j)) for j in range(far)], **f)
        if trouble == "restarts":
            for i, h, _ in g.all:
                g.hand(i, h, back=False), D.restart(), h.restart(), g.ask(i, h)
        if trouble == "loss" and f["lasting"]:
            hosts[N].lose = True
            if (g.hand(N), g.ask(N)) != ("stored", "none"):
                return False
        if trouble == "backup":      # no deal starts under the note, until the operator gives count and lists again
            if g.name:
                return False
            D.refill(count=0, used=[], voids=[])
            g.start()
        if trouble in ("written", "published"):
            D.cut = trouble
        gk = g.run() and g.taken()
        D.fall()
        return bool(gk) and g.works(gk) and not net.shown(gk) and bool(hosts[N].answer(at=(g.name, N), place=5)) and all(h.disk["records"] for _, h, _ in g.all)
    return play


def walk(net, steps=150):
    """Random acts and faults. True if a key that a user takes shows or is lost, or the cap is passed."""
    r, D, deals = net.rng, Dealer(net, "dealer"), []
    pick = lambda xs: xs[r.integers(len(xs))]
    f = pick(FORMS)
    for t in range(steps):
        if not deals or r.random() < 0.04:
            g = Deal(net, 2, machines(net, 3, (int(r.integers(1, 4)),), "w%d-" % t), D, cap=4, time=50, **f)
            g.name and deals.append(g)
        g, i, x = deals[-1], int(r.integers(1, 4)), r.random()
        h = g.hosts[i]
        net.clock += 1
        if x < (0.1 if (g.name, i) in h.disk["records"] else 0.4):
            g.hand(i, back=r.random() < 0.7)
        elif x < 0.65:
            g.ask(i, back=int(r.integers(3)))
        elif x < 0.8:
            D.cut = pick([None, None, "written", "published"])
            g.string or g.finish()
            D.cut = None
        elif x < 0.82:
            D.restart()
        elif x < 0.88:
            h.restart()
        elif x < 0.9 and (g.name, i) not in h.disk["records"]:
            h.lose = True
        elif x < 0.91 and g.name in D.disk["deals"]:
            hole(D, g.name, pick(PARTS[1:4]))
        elif x < 0.93:      # the next record on this link is that of another number
            D.slip = {i: i % 3 + 1}
            D.cut = pick([None, "sent", "listed"])
            g.hand(i, back=False)
            D.slip, D.cut = {}, None
        elif x < 0.94:
            D.restore(D.backup()) if r.random() < 0.2 else D.disk["strings"].pop(g.name, None)
            D.refill(count=len(deals), used=D.disk["used"], voids=[])
        elif x < 0.96:
            D.tick(name=g.name)
        else:
            g.clear()
    [g.string or g.finish() for g in deals]
    D.fall()
    net.published = sum(bool(g.taken()) for g in deals)
    return len(deals) > 4 or any(g.shown() or g.lost() for g in deals)


TABLE = (
    ("sizes, sizes in the loader", "start, T at most N, at dealer and loader, with no committee: a key that no set can use", each(oversize, BARE)), ("each number", "each number has a receiver: the same", each(missing)),
    ("own numbers", "numbers of further receivers: the key", each(inside)), ("distinct numbers", "distinct: the keys of this number show, and its honest coordinator holds none", each(twins)), ("no share outside", "no share for them: the key", each(at_zero)),
    ("a secret of its own", "a secret of their own, after one slip for each honest party (one at 3 of 3, two at 2 of 3): the key", each(slips(3, (1, 2), {4: 3})) + each(slips(2, (1,), {0: 2, 4: 3}))),
    ("secret keys in private", "shared keys of links in private: the key", each(plain_run("key"), LASTING)),
    ("committee sizes, sizes at the host, known sizes", "T of the committee, at dealer, host and user: the key", each(lower, WITH)),
    ("sizes", "T at most N, at the dealer alone, with no committee: no key under the cap", each(wasted("sizes"), BARE)), ("committee sizes", "T of the committee, at the dealer alone: the same", each(wasted("committee"), WITH)),
    ("new committee", "a new committee: the same", each(same_committee, WITH)),
    ("cap", "the cap: a cheater sees more keys", each(capped("all"))), ("count apart", "the count apart: the same", each(capped("all"))), ("count first", "the count first: the same", each(capped("one"))),
    ("fresh seed", "no lasting secret: the key, at a late read", each(late())), ("seed once", "one deal for a seed, where another N gives another name: the key", each(two_lists("key", N=4))),
    ("new key", "a new key: the key", each(two_lists("key", (1, 2)))), ("new polynomial", "new polynomials: the key", each(two_lists("key", (1, 2)))),
    ("new pair keys", "new pair keys: the key of an honest pair", each(two_lists("pair", (3,)))), ("new coin keys", "new coin keys: an honest coin key", each(two_lists("coin", (3,)))),
    ("map stored, mark durable", "the map in the store, with the marks and no committee: the key", each(turned("crash"), BARE)),
    ("map stored", "the map in the store, at a restart, with no word that gives it again: the true deal is barred", each(relisted(False))),
    ("map stays", "no word changes the map, with no committee: the key", each(replaced, BARE) + each(turned("report"), BARE)),
    ("end stored", "the end in the store, under restarts inside the set time: the deal stays open", each(stalled(True))), ("time", "the set time: the same", each(stalled(False))),
    ("checksum", "the checksum, against zeros over the seed of the polynomial or the marks: the key", each(torn("polynomial")) + each(older("zeros"))), 
    ("checksum covers the map", "over the map too, against zeros over the key of a link: the key", each(torn("map"))),
    ("checksum, map stays", "with the fixed map, against zeros over map and marks, with no committee: the key", each(turned("zeros"), BARE)),
    ("old versions go", "old versions go: the key, at a late read", each(late())), ("two versions void", "two versions void the deal: the key", each(older("version"))),
    ("other end", "send, the other end of a handshake: the key", each(answered("network"), FRESH)), ("key of the number", "its key for this number: the key", each(answered("cheater"), FRESH)),
    ("one record for a number", "one record for a number: the key", each(swapped("one")) + each(swapped("swap"))), ("mark durable", "the mark durable: the key", each(swapped("restart"))),
    ("mark first", "the mark first: the key", each(swapped("cut"))),
    ("each number once", "report, each number once: a lost key", each(unheld("twice"))), ("match record", "the hash of the record, after a slip toward a coordinator, or toward a cheater before a masked opening: the key", each(to_outsider) + each(masked(True))),
    ("a key for one record stays", "a key for one record outlasts the word stored: no deal ends", each(plain_run("stall"), LASTING)),
    ("match record, load before a report", "with the load: a lost key", each(unheld("damage"))),
    ("match record, own dealer", "with the own dealer, beside a false record under the same committee: a lost key", each(unheld("false"), WITH)),
    ("match record, own dealer, holders at a report", "with the own dealer and the holders, beside a false record under other holders: a lost key", each(unheld("other"))),
    ("match record, match table, tag of the receiver", "both hashes, with the tag: a lost key", each(forged)),
    ("match table, hash of the table, table before a report, table under its hash", "the three tests of the table, with its write under its own hash: a lost key", each(no_table)),
    ("tag of the receiver", "the tag, against a forged report or refusal: the true deal is barred", each(barred("report")) + each(barred("refused"))),
    ("a stray string voids", "the word on a stray string: the key", each(strayed("told"))),
    ("all parties", "end, all parties: a lost key", each(unheld("short"))), ("further receivers", "further receivers: a coordinator with no keys", each(keyless)),
    ("label", "the label of the string, at a dealer that also signs the public part of a record: the key", each(strayed("head"))), ("form in the string", "the form in it, with no committee: a key of another form", each(other_key("form"), BARE)),
    ("holders in the string", "the holders in it: a key of the adversary", each(other_key("holders"))),
    ("erasure first", "erasure before the string leaves: the key, at a late read", each(late("published"))), ("secrets go", "secrets go: the same", each(late())),
    ("keys of links go", "keys of links go, shared ones, or in memory those of handshakes whose word stored was dropped: the same", each(late(), LASTING) + each(late(back=False), FRESH)), ("a void ends all", "a void ends all: a lost key", each(removed("void"))),
    ("string loads", "the checksum on the string, on a path with no stored signature: a key that nobody dealt", each(holed(True))), ("void by its entry", "void by its entry, for a key that the ledger does not hold as published: a lost key", each(forgotten("backup")) + each(forgotten("loss"))),
    ("erasure at a start", "a start ends an erasure: the key, at a late read", each(late("written"))), ("listed voids go at a start", "and a void: the key", each(strayed("cut"))),
    ("voids from replies", "voids from replies alone, for such a key: a lost key", each(refilled())), ("the ledger counts starts", "the ledger counts starts: a cheater sees more keys", each(capped("ledger"))),
    ("no lower count", "no lower count: the same", each(capped("lower"))), ("count loads", "a count that fails: a cheater sees more keys", each(capped("hole"))),
    ("no start under the note", "no start under the note on a backup: the same", each(capped("backup"))), ("no open deal in a backup", "no open deal in a backup: the key, at a late read", each(copied)),
    ("no open deal in a backup, note on a backup", "with the note: the key", each(strayed("backup"))),
    ("the named dealer", "take, the named dealer of a handshake: the true deal is barred", each(barred("stranger"), FRESH)), ("form of the link", "the form of the link: a response outside the window", each(unlike)),
    ("own key for the links", "a key of the deal for the links: a hash shows to a reader of the lasting key of the dealer", each(fallen("ask"))), ("key beside the record", "this key beside the record, with no committee: the same, to a reader of a later deal", each(next_deal, BARE)),
    ("key beside the record, holders at a report", "with the holders at a report, under a new committee: the same", each(next_deal, WITH)),
    ("checksum beside the record", "the checksum on the form: a response outside the window", each(damaged)),
    ("an equal record", "an equal record, on shared keys: the true deal is barred", each(barred("lost"), LASTING)),
    ("hash of the table, table under its hash", "the hash of the table, with its write under its own hash, against false bytes after the end: a lost key", each(late_table)),
    ("own dealer", "report, the record of this dealer, against a link of another under the same committee: its hash shows", each(hash_shows("rival"), WITH)),
    ("own dealer, holders at a report", "with the holders, against a link under other holders: the same", each(hash_shows("other"))), ("private report", "a private link: the same", each(hash_shows("network"))),
    ("report from the store", "from the store: a lost key", each(unheld("write"))), ("load before a report", "the load, against zeros over the stored form or checksum: a lost key", each(unheld("form")) + each(unheld("sum"))),
    ("table before a report", "the test of the table, against zeros in the store: the true deal is barred", each(holed_table)),
    ("void first", "remove, void first: a lost key", each(removed("open"))), ("dealer of the record", "from the dealer of the record, for a key that the ledger does not hold as published: a lost key", each(forgotten("rival"))),
    ("not published", "no key that the ledger holds as published: a lost key", each(fallen("void"))),
    ("path", "user, the path: a key of the adversary", each(own_string)), ("known form", "the form, with no committee: a key of another form", each(other_key("form"), BARE)), ("known sizes", "T and N, with no committee: a key of two cheaters", each(other_size, BARE)),
    ("known holders", "the holders: a key of the adversary", each(other_key("holders"))), ("column from the operator", "the column: a response outside the window", each(column)))
IDLE = (
    ("sizes at the host", "the sizes at the host alone", each(lower, WITH)), ("sizes in the loader", "the sizes in the loader alone", each(oversize, BARE)),
    ("map stored", "the stored map alone, for a key that shows", each(turned("crash"), BARE) + each(turned("short"), BARE)), ("map stays", "the fixed map alone, against zeros over map and marks", each(turned("zeros"), BARE)),
    ("match table", "the table in a report alone", each(no_table)), ("table before a report", "the test before a report alone, for a lost key", each(no_table)),
    ("hash of the table", "the hash of the table alone", each(late_table) + each(no_table)), ("table under its hash", "the write of the table under its own hash alone", each(late_table) + each(no_table)),
    ("a mismatch voids", "the void at a mismatch", each(to_outsider) + each(masked(True))), ("a refusal voids", "the void at a refusal", each(swapped("told"))), ("number of the link", "the number of the link", each(swapped("told"))),
    ("note on a backup", "the note against old deals alone", each(strayed("backup"))),
    ("own dealer", "the own dealer alone, against a link under other holders", each(hash_shows("other"))), ("key beside the record", "the key beside the record alone, under a new committee", each(next_deal, WITH)),
    ("holders at a report", "the holders at a report alone", each(hash_shows("other")) + each(next_deal, WITH)),
    ("match record", "the hash of the record, before a masked opening with no slip", each(masked(False))),
    ("map stored", "the stored map at a restart, on handshakes, if a word gives the same list again", each(relisted(True), FRESH)),
    ("an equal record", "the row on an equal record, on handshakes, where no record is sent twice", each(barred("lost"), FRESH)),
    ("a secret of its own", "a secret of their own, after fewer slips than honest parties", each(slips(2, (1,), {4: 2})) + each(slips(2, (1,), {0: 3}))),
    ("string loads", "the checksum on a string that is stored with its signature", each(holed(False))),
    ("form in the string", "the form in the string, under committees", each(other_key("form"), WITH)), ("known form", "the form at the user, under committees", each(other_key("form"), WITH)),
    ("known sizes", "T and N at the user, under committees", each(other_size, WITH)),
    ("void by its entry", "void by its entry, for a key that the ledger holds as published", each(forgotten("backup", True)) + each(forgotten("loss", True))),
    ("voids from replies", "voids from replies, for such a key", each(refilled(True))), ("dealer of the record", "the dealer of the record, for such a key", each(forgotten("rival", True))))
LIMITS = (
    ("a read of the lasting key of the dealer", "a user takes a key of the adversary", each(spoken("publish"))),
    ("this read", "a key that the ledger does not hold as published is lost", each(spoken("remove"))),
    ("a record that leaves unseen outside all steps", "the key shows", each(unseen("outside"))), ("a record in a send of another deal", "the key shows", each(unseen("deal"))),
    ("a link from a corrupt dealer of another key", "its false record ends the deal before the key is public", each(first)),
    ("a cheater that is silent, reports falsely or refuses", "the deal is void", each(spoiled("silent")) + each(spoiled("false")) + each(spoiled("refused"))))
HONEST = [honest(T, N, bad, far, trouble, **f) for T, N, bad, far in ((2, 3, (1,), 0), (3, 5, (1, 2), 2), (4, 4, (), 1)) for trouble in (None, "silent", "restarts", "loss", "written", "published", "backup") for f in FORMS]

if __name__ == "__main__":
    passed = []

    def check(text, ok):
        row = re.search(r": (\d+) of (\d+), and \d+ under the rule", text)
        ok = ok and (not row or row[1] == row[2])      # each play of a row must work
        passed.append(ok)
        print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, HONEST, Deals)
    check("a stock verifier of ML-DSA-65 takes a response of zeros under the public key of zeros", zero_key())
    for given, text, plays in LIMITS:
        on, off = (sum(bool(p(Deals(i), x)) for i, p in enumerate(plays)) for x in (True, False))
        check("under all rules, with %s, %s: %d of %d, and %d without" % (given, text, on, len(plays), off), (on, off) == (len(plays), 0))
    nets = [Deals(seed) for seed in range(200)]
    breaches = sum(map(walk, nets))
    check("200 walks under all rules, with %d published keys: %d breaches" % (sum(n.published for n in nets), breaches), breaches == 0)
    tried = ("checksum", "one record for a number", "mark durable", "mark first", "erasure at a start", "void first", "void by its entry", "report from the store", "each number once", "cap", "old versions go", "keys of links go")
    found = [r for r in tried if any(walk(Deals(seed, [r])) for seed in range(60))]
    check("walks find a breach without %d of %d rules: %s" % (len(found), len(tried), ", ".join(found)), len(found) > 0)
    print("%d rows with %d plays, %d idle rows with %d plays, and %d limits with %d plays" % tuple(x for rows in (TABLE, IDLE, LIMITS) for x in (len(rows), sum(len(p) for _, _, p in rows))))
    raise SystemExit(0 if all(passed) else 1)
