"""The coordinator and the order of honest acts for graupel_hosts_inputs.py. It relays messages, and a play can stop it after any round or withhold replies."""
import itertools

from _graupel_hosts_roles import *


class Stop(Exception):
    """A move cannot go on."""


def must(x):
    if not x:
        raise Stop
    return x


def ops(w, names, bad=""):
    w.ops = getattr(w, "ops", {})
    w.ops.update({n: Operator(w, n, n in bad) for n in names})
    return [w.ops[n] for n in names]


def spread(word, to):
    """A word goes to these operators. Words that an honest one hands on reach all, so the first handing is enough."""
    for o in list(to):
        more = o.notice(**word)
        if more and not o.corrupt and H(more[0]["com"], more[0]["e"]) not in o.net.relayed:
            o.net.relayed.add(H(more[0]["com"], more[0]["e"]))
            [spread(x, o.net.ops.values()) for x in more]


def leaders(who, key): return [o.net.ops[x["name"]] for o in who if not o.corrupt for x in o.coms(key).get(o.leading(key), dict(lines=[]))["lines"]]


class Com:
    """A committee on these operators' hosts. of is a committee that holds the key. swap puts other keys at some lines, and said changes fields of the description. With slip the operators test nothing."""

    def __init__(c, w, who, T, order, of=None, kind=None, swap=None, said=None, slip=False, wait=False):
        c.w, c.ops, c.of, c.key, c.gk, c.file, c.stand = w, list(who), of, of and of.key, None, None, {}
        c.lines = [dict(name=o.name, op=o.vk, host=o.host.lvk) for o in who]
        c.n = dict(kind=kind or ("move" if of else "keygen"), key=c.key, T=T, order=order, lines=c.lines)
        if slip:
            keys = [must(o.say("draw", kind=c.n["kind"], key=c.key, order=order))["ek"] for o in who]
        else:
            c.name()
            keys = [must(o.draw(n=c.n))["ek"] for o in who]
        c.d = dict(dict(T=T, order=order, keys=[(swap or {}).get(j, ek) for j, ek in enumerate(keys, 1)]), **(said or {}))
        c.hash = com(c.d)
        if not slip and not wait:
            c.approve()

    def lead(c):
        """The leading committee, as an honest operator of the source holds it."""
        o = next((o for o in c.of.ops[::-1] if not o.corrupt), c.of.ops[0])
        h = o.leading(c.key)
        return (h, o.coms(c.key)[h]) if h in o.coms(c.key) else (c.of.hash, dict(order=c.of.d["order"], T=c.of.d["T"], lines=c.of.lines))

    def near(c): return list({o.name: o for o in c.ops + (c.of.ops + [c.w.ops[x["name"]] for x in c.lead()[1]["lines"]] if c.of else [])}.values())

    def speakers(c):
        """These operators, and those of each committee that leads in the ledger of an honest one among them, but for the names in silent."""
        return [o for o in {o.name: o for o in c.near() + leaders(c.near(), c.key)}.values() if o.name not in c.w.silent]

    def name(c):
        if c.of:
            [o.enter() for o in c.of.ops]
            h, e = c.lead()
            who = [c.w.ops[x["name"]] for x in e["lines"]]
            lists = [(o.enter(), o.lists(c.key))[1] for o in who]
            [o.join(key=c.key, com=h, e=e, lists=lists) for o in c.ops if c.key not in o.ledger["coms"]]
        named = {o.name: o.named(n=c.n) for o in c.speakers()}
        must(all(named.get(o.name, True) for o in c.near()))

    def confirms(c): return [x for x in (o.confirm(n=c.n, d=c.d, j=j) for j, o in enumerate(c.ops, 1)) if x]

    def approve(c, words=None, by=None):
        """Each operator of an old or new line approves, and its word goes to all operators."""
        words = c.confirms() if words is None else words
        said = [x for x in (o.approve(n=c.n, d=c.d, words=words) for o in by or c.speakers()) if x]
        for x in must(said) if c.key else []:
            spread(x, c.w.ops.values())

    def op(c, j): return c.stand.get(j, c.ops[j - 1])
    def host(c, j): return c.op(j).host
    def ek(c, j): return c.d["keys"][j - 1]
    def all(c): return range(1, len(c.ops) + 1)
    def good(c): return [j for j in c.all() if not c.ops[j - 1].corrupt]
    def got(c, gk): c.gk, c.key = gk, key_of(gk)


def column(out, me, field): return {j: m[field][me] for j, m in out.items() if m and j != me and me in m[field]}


class Keygen:
    def __init__(k, c, slip=False):
        k.c, k.w = c, c.w
        for j, o in enumerate(c.ops, 1):
            o.say("keygen", d=c.d, j=j) if slip else o.keygen(d=c.d, j=j)
        k.g = {j: must(c.host(j).kg_start(com=c.hash, j=j)) for j in c.all()}
        k.run = {j: g["run"] for j, g in k.g.items()}

    def mask(k):
        nonces = {j: g["nonce"] for j, g in k.g.items()}
        out = {j: must(k.c.host(j).kg_mask(run=k.run[j], nonces=nonces, caps=column(k.g, j, "caps"))) for j in k.c.all()}
        k.opened = must(k.w.open(out[1]["sid"]))
        return k

    def upload(k):
        up = {j: must(k.c.host(j).kg_upload(run=k.run[j], **k.opened)) for j in k.c.all()}
        k.last = {j: must(k.c.host(j).kg_echo(run=k.run[j], points=column(up, j, "points"))) for j in k.c.all()}
        k.tags = {}
        return k

    def store(k, who=None):
        for j in who or k.c.all():
            x = k.c.host(j).kg_store(run=k.run[j], tags=column(k.last, j, "tags"))
            if x:
                k.tags[j] = x
                k.c.got(x["gk"])
        return k


class Move:
    def __init__(m, a, b, S=None, tell="both", gk=None, table=None):
        m.a, m.b, m.w, m.S = a, b, a.w, list(S or list(a.all())[:a.d["T"]])
        m.f = dict(gk=gk or a.gk, old=a.d, new=b.d, S=m.S)
        m.table = table or m.w.tab[m.f["gk"]["pk"]]
        if tell in ("both", "old"):
            m.tell("old")
        if tell in ("both", "new"):
            m.tell("new")

    def tell(m, side, who=None, slip=False):
        """With slip the operators speak with no test of their own."""
        c = m.a if side == "old" else m.b
        return [(c.op(j).say("request", side=side, j=j, **m.f) if slip else c.op(j).request(side=side, j=j, **m.f)) for j in who or (m.S if side == "old" else c.all())]

    def at(m, x): return m.a.host(x) if x <= 128 else m.b.host(x - 128)

    def start(m):
        m.g = {j: must(m.a.host(j).rs_start(side="old", j=j, **m.f)) for j in m.S}
        m.g.update({128 + i: must(m.b.host(i).rs_start(side="new", j=i, table=m.table, **m.f)) for i in m.b.all()})
        m.run = {x: g["run"] for x, g in m.g.items()}
        return m

    def add(m):
        nonces = {x: g["nonce"] for x, g in m.g.items()}
        joined = {x: must(m.at(x).rs_join(run=m.run[x], nonces=nonces, caps=column(m.g, x, "caps"))) for x in m.g}
        dealt = {j: must(m.at(j).rs_deal(run=m.run[j], tags=column(joined, j, "tags"))) for j in m.S}
        m.last = {x: must(m.at(x).rs_add(run=m.run[x], tags=column(dealt, x, "tags"), points=column(dealt, x, "points"))) for x in m.g if x > 128}
        m.tags = {}
        return m

    def store(m, who=None):
        for i in who or m.b.all():
            x = m.b.host(i).rs_store(run=m.run[128 + i], tags=column(m.last, 128 + i, "tags"))
            if x:
                m.tags[i] = x
                m.b.got(x["gk"])
        return m


def marks(c, tags=None, who=None):
    tags = tags or {j: c.host(j).send_tags(com=c.hash, j=j) for j in c.all()}
    return {j: c.host(j).mark(com=c.hash, j=j, tags=column(tags, j, "tags")) for j in who or c.all()}


def report(c, origin): return dict(order=c.d["order"], com=c.hash, gk=c.gk, origin=origin)


def session(c, S, m, **request):
    """A batch and R1 at the signers S. It gives a signature on m or None."""
    nonce, S = c.w.rng.bytes(8), sorted(S)
    bids = [c.host(j).batch(com=c.hash, j=j, S=S, nonce=nonce) for j in S]
    if not all(bids) or len({b["bid"] for b in bids}) > 1:
        return None
    for j in S:
        c.host(j).r1(bid=bids[0]["bid"], j=j, **request)
    return c.w.finish(bids[0]["bid"], S, c.gk["pk"], m)


def filed(c, origin=ZERO, S=None, rep=None):
    rep = rep or report(c, origin)
    for crowd in [S] if S else itertools.combinations(c.all(), c.d["T"]):
        sig = session(c, crowd, form(rep), report=rep)
        if sig:
            c.file = c.w.show(dict(report=rep, sig=sig))
            return c.file


def signs(c, among=None, msg=b"hello"):
    """T of these parties sign an approved message under an honest coordinator."""
    for S in itertools.combinations(among or c.good(), c.d["T"]):
        for j in S:
            c.ops[j - 1].say("approve", com=c.hash, key=kid(c.gk), j=j, S=list(S), msg=msg)
        if session(c, S, b"\x00" + msg, msg=msg):
            return True
    return False


def first(w, names="abc", bad="", T=2, order=0, mark=True):
    c = Com(w, ops(w, names, bad), T, order)
    k = Keygen(c).mask().upload().store()
    if mark:
        marks(c, k.tags), must(filed(c))
    return c


def move(a, who, T=2, order=None, S=None, file=True):
    b = Com(a.w, who, T, a.d["order"] + 1 if order is None else order, a)
    m = Move(a, b, S).start().add().store()
    if file:
        marks(b, m.tags), must(filed(b, a.gk["handle"]))
    return b


def hand(file, *coms, close=True, but=(), quiet=()):
    """The operators' path: each honest operator that gets the file hands it to the hosts and operators in its ledger. Then each operator closes, and those that hand again do so to all.
    The file does not reach the names in but, and the operators in quiet hand it to their own host alone."""
    w = coms[0].w
    lead = next(o for c in coms for o in c.ops if not o.corrupt)
    key, names, told = key_of(file["report"]["gk"]), [], []
    heard = lambda n, to: [to] if to and not w.ops[n].corrupt and n not in quiet else []

    def follow(todo):
        while todo:
            to = todo.pop()
            for n in to["hosts"]:
                if n not in but and n not in names:
                    names.append(n), w.ops[n].host.take(file=file)
                if n not in but and n in to["ops"] and n not in told:
                    told.append(n)
                    todo += heard(n, w.ops[n].keep(file=file))
                    w.ops[n].hand(key=key)

    follow([must(lead.keep(file=file))])
    if close:
        more = [to for n in names for to in heard(n, w.ops[n].close(file=file if n in told else w.ops[n].host.show(key=key)))]
        names.clear(), follow(more)


def boot(*hosts): return [h.boot() for h in hosts]
def hosts(c, who=None): return [c.host(j) for j in who or c.good()]


def dealing(w, who, T=2, corrupt=False, skip=(), c=None, handle=None, only=None, slip=False):
    c, D = c or Com(w, who, T, 0, kind="deal"), Dealer(w, corrupt)
    links = {j: must(c.ops[j - 1].linked(c.d, j, D.ek) if slip else c.ops[j - 1].link(d=c.d, j=j, dealer=D.ek)) for j in only or c.all()}
    out = must(D.deal(d=c.d, lines=c.lines, links=links, **({} if handle is None else dict(handle=handle))))
    reports = {j: c.host(j).dealt(**m) for j, m in out.items() if j not in skip}
    return c, D, {j: x["stored"] for j, x in reports.items() if x}


def moves(c, among=None):
    """T of these parties move the key to three newcomers, or to two and an honest operator of a committee that leads in some ledger. The new committee then signs. It gives this committee, or False."""
    w = c.w
    for S in itertools.combinations(among or c.good(), c.d["T"]):
        [o.enter() for o in c.ops]
        for old in [[]] + [[o] for o in {o.name: o for o in leaders(c.ops, c.key) if not o.corrupt}.values()]:
            try:
                tag = "m%d" % len(w.ops)
                top = max(e["order"] for o in old + [c.ops[j - 1] for j in c.good()] for e in o.coms(c.key).values())
                new = move(c, old + ops(w, [tag + x for x in "xyz"[len(old):]]), 2, top + 1, list(S))
                if signs(new):
                    return new
            except Stop:
                pass
    return False
