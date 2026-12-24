"""Plays on hosts of Gyre for second_hosts_inputs.py, at 3 of 4 with one cheater. A play reads messages, public records and the machines that have fallen."""
from functools import partial as P

from _second_gyre import *


def make(seed, drop):
    n = World(seed, drop)
    n.keep, n.dealt = False, {}      # keep: hosts keep their master seeds, as in the first part of (c)
    return n


def machines(net, names, bad=""): return [Host(net, x, x in bad or x[0] == "x") for x in names]


class Held:
    """A record with its hosts, and the name of a sharing once one is stored."""

    def __init__(k, hosts, label, src=None, key=None):
        k.hosts, k.net, k.key, k.name = hosts, hosts[0].net, key or src.key, None
        c = dict(label=label, origin=src.name if src else ZERO, parent=named(src.record) if src else ZERO, f=1, T=3, vks=tuple(h.label(label=label)[0]["vk"] for h in hosts))
        got = [h.seed(com=c)[0] for h in hosts]
        k.record = c | dict(eks=tuple(x["ek"] for x in got), sigs=tuple(x["sig"] for x in got))

    def task(k, nxt=None): return dict(kind="move" if nxt else "sign", record=k.record, name=k.name, key=k.key, next=nxt and nxt.record)
    def say(k, kind, t, *points): [k.hosts[i - 1].word(kind=kind, task=t, point=i) for i in points or range(1, 5)]
    def holders(k): return sum(bool(e["share"]) and e["share"]["key"] == k.key for h in k.hosts if not h.corrupt for e in h.disk["labels"].values())


def born(hosts, label=10, key=None, name=None):
    net = hosts[0].net
    K = Held(hosts, label, key=key or H(net.rng.bytes(32)))
    s, r = (Lin(5), Lin(6)) if key else (net.secret(1)[0], net.stream(net.rng.bytes(32), 1, "poly")[0])
    K.name, net.key = name or H(net.rng.bytes(32)), getattr(net, "key", s)
    [h.first(record=K.record, point=i, name=K.name, key=K.key, value=s + r * i) for i, h in enumerate(hosts, 1)]
    return K


def scene(net, bad="a", keep=False):
    net.keep = keep
    return born(machines(net, "abcd", bad))


def batch(K, t, who=None, played=()):
    """Hellos, dealings and the lock. A played member objects to each dealer. Gives the name and the processes."""
    who = who or dict(enumerate(K.hosts, 1))
    hello = {i: x[0] for i, h in who.items() for x in [h.join(task=t, point=i)] if x}
    c = t["record"]
    obj = {(l, j): who[l].sign(who[l].disk["labels"][c["label"]], "objection", c["eks"][l - 1], c["vks"][j - 1]) for l in played for j in hello if j != l}
    dealt = {i: who[i].deal(at=x["hello"][0], hellos={j: (y["hello"], y["sig"]) for j, y in hello.items()}, objections=obj) for i, x in hello.items()}
    if not hello or None in dealt.values():
        return None, {}
    [who[i].lock(at=x["hello"][0], parcels={j: y[0]["parcels"][i] for j, y in dealt.items()}) for i, x in hello.items()]
    return next(iter(dealt.values()))[0]["sid"], {i: (who[i], x["hello"][0]) for i, x in hello.items()}


def use(live, msg, signed=()):
    echo = {i: x[0]["sig"] for i, (h, at) in live.items() for x in [h.echo(at=at, msg=msg, signed=signed)] if x}
    return {i: x[0] for i, (h, at) in live.items() for x in [h.use(at=at, echoes=echo)] if x}


def sign(K, who=None, played=(), msg="m", approve=True):
    """True if a signature comes out."""
    t, who = K.task(), who or dict(enumerate(K.hosts, 1))
    [h.word(kind="join", task=t, point=i) for i, h in who.items()]
    sid, live = batch(K, t, who, played)
    [h.approve(record=named(K.record), name=K.name, key=K.key, msg=msg) for h in who.values() if approve is True or h.corrupt]
    use(live, msg, () if approve is True else approve())
    return bool(sid) and K.net.spans(sum(K.net.dealt[sid], Lin()) + K.net.key * challenge(sid, msg))


class Move:
    def __init__(m, K, hosts, label):
        m.K, m.L = K, Held(hosts, label, K)
        m.t, m.given, m.receipts = K.task(m.L), {}, {}

    def give(m, *points):
        m.sid, live = batch(m.K, m.t, {i: m.K.hosts[i - 1] for i in points or range(1, 5)})
        m.given = use(live, None)
        m.L.name = made(m.sid, m.K.key)
        return m

    def take(m, *points):
        for j in points or range(1, 5):
            x = m.L.hosts[j - 1].take(task=m.t, point=j, sid=m.sid, gifts={i: (g["sums"], g["sig"], g["gifts"][j]) for i, g in list(m.given.items())[:3]})
            m.receipts.update({j: x[0]["receipt"]} if x else {})
        return m

    def show(m, hosts): [h.proof(task=m.t, sid=m.sid, givers={i: (g["sums"], g["sig"]) for i, g in list(m.given.items())[:2]}, receipts=m.receipts) for h in hosts]
    def agreed(m): return sum(h.corrupt or ("join", h.name, digest(m.t)) in h.net.words for h in m.K.hosts) >= 3

    def whole(m, *takers):
        m.K.say("join", m.t), m.L.say("take", m.t)
        return m.give().take(*takers)


def ghost(host, K, i):
    """What the adversary runs after a fall: an identity key that the disk still shows, with no seed and no share."""
    x, c = Host(host.net, host.name, True), K.record
    for m in host.fall().disk["left"]:
        if isinstance(m, bytes) and flow(32, "sig", host.net.F(m, "identity")) == c["vks"][i - 1]:
            x.disk["labels"][c["label"]] = dict(master=m, vk=c["vks"][i - 1], link=x.fresh(), ek=c["eks"][i - 1], words=[], share=dict(record=c, point=i, name=K.name, key=K.key, value=Lin(0)))
            return x


def forge(m, ghosts, value):
    """Gifts of a known value, signed by played keys on the task of the move."""
    net, out = m.K.net, {}
    for i, x in ghosts.items():
        gifts = {j: x.sealed(None, ek, x.fresh(), value, m.sid, i, j, "gift") for j, ek in enumerate(m.L.record["eks"], 1)}
        sums = {j: H(g) for j, g in gifts.items()}
        out[i] = dict(sums=sums, gifts=gifts, sig=x.sign(x.disk["labels"][m.K.record["label"]], "given", digest(m.t), m.sid, sums))
    m.given = out
    return m


def role(net, how):
    """Holders b and c get a word of another kind, or on another task. No honest holder has a word to join the move toward two foreign lines."""
    K = scene(net)
    a, b, c, d = K.hosts
    if how == "erase":
        Move(K, K.hosts, 11).whole()
    m = Move(K, [b, c] + machines(net, ["x1", "x2"]), 12)
    if how in ("take", "restart"):
        m.L.say("take", m.t)
    if how == "erase":
        K.say("erase", m.t, 2, 3)
    if how in ("task", "batch"):
        K.say("join", Move(K, machines(net, "efgh"), 13).t if how == "task" else K.task(), 2, 3)
    how == "restart" and [h.restart() for h in (b, c)]
    m.give(1, 2, 3)
    return net.fixes() and not m.agreed()


def endorsed(hosts, K, name=None, key=None): return [(x["vk"], x["sig"]) for h in hosts for x in h.endorse(record=named(K.record), name=name or K.name, key=key or K.key, msg="m") or []]


def impostor(net, name, signed=False):
    """Strangers give b and c worthless shares under the live key, under the true name or another, and their callers approve for this record."""
    K0 = scene(net)
    K = Move(K0, machines(net, "efgh", "e"), 11).whole()
    S = born(machines(net, ["x1", "x2", "x3", "x4"]), 20, K0.key, H("false"))
    m = Move(S, K.L.hosts[1:3] + machines(net, ["x5", "x6"]), 21)
    m.L.say("take", m.t)
    m.sid = K.sid if name else H("another")
    forge(m, dict(enumerate(S.hosts[:3], 1)), Lin(9)).take(1, 2)
    word = lambda: [h.approve(record=named(m.L.record), name=made(m.sid, K0.key), key=K0.key, msg="m") for h in K.L.hosts[1:3]] and ()
    both = lambda: endorsed(K.L.hosts[:1], K.L) + endorsed(K.L.hosts[1:3], m.L, made(m.sid, K0.key))
    out = sign(K.L, dict(enumerate(K.L.hosts[:3], 1)), approve=both if signed else word)
    return out and not any(w[0] == "approve" and w[2] == named(K.L.record) for w in net.words)


def sibling(net, signed):
    """The callers of b and c approve for another key of the same record, which these hosts do not hold."""
    K, other = scene(net), dict(name=H("other name"), key=H("other key"))
    word = lambda: [h.approve(record=named(K.record), msg="m", **other) for h in K.hosts[1:3]] and ()
    both = lambda: endorsed(K.hosts[:1], K) + endorsed(K.hosts[1:3], K, **other)
    out = sign(K, dict(enumerate(K.hosts[:3], 1)), approve=both if signed else word)
    return out and not any(w[0] == "approve" and w[4] == K.name for w in net.words)


def handed(net):
    """Newcomer h gets no gifts, and is handed a known share under the true name and record."""
    m = Move(scene(net, ""), machines(net, "efgh", "e"), 11).whole(1, 2, 3)
    m.L.hosts[3].handed(record=m.L.record, point=4, name=m.L.name, key=m.L.key, value=Lin(4))
    sign(m.L)
    return net.fixes()


def late(net, keep=False, live=False):
    """All old holders erase on the proof, and then all of them fall."""
    K = scene(net, "", keep)
    sign(K)
    if live:
        K.say("join", K.task())
        batch(K, K.task())
    m = Move(K, machines(net, "efgh", "e"), 11).whole()
    m.show(K.hosts)
    assert not K.holders()
    [h.fall() for h in K.hosts]
    return net.fixes()


def late_holders(net):
    """d erases and falls, while b and c have not seen the proof."""
    K = scene(net)
    Move(K, machines(net, "efgh"), 11).whole().show(K.hosts[3:])
    x = ghost(K.hosts[3], K, 4)
    x and sign(K, {1: K.hosts[0], 2: K.hosts[1], 4: x}, (4,))
    return net.fixes()


def late_newcomer(net, keep=False, closed=False):
    """h stays silent, the key moves on without it, and all old holders erase and fall."""
    K = scene(net, "", keep)
    m = Move(K, machines(net, "efgh", "e"), 11).whole(1, 2, 3)
    Move(K, machines(net, "ijkl"), 12).whole().show(K.hosts)
    closed and m.L.hosts[3].give_up(label=11)
    xs = {i: ghost(h, K, i) for i, h in enumerate(K.hosts[:3], 1)}
    all(xs.values()) and forge(m, xs, Lin(4)).take(4)
    sign(m.L)
    return net.fixes()


def receipts(net):
    """The gifts are held back, the target is given up, and its machines fall and sign receipts."""
    K = scene(net, "")
    m = Move(K, machines(net, "efgh"), 11)
    K.say("join", m.t)
    m.give()
    [h.give_up(label=11) for h in m.L.hosts]
    xs = [ghost(h, m.L, j) for j, h in enumerate(m.L.hosts, 1)]
    if all(xs):
        m.receipts = {j: x.sign(x.disk["labels"][11], "stored", m.L.name, named(m.L.record)) for j, x in enumerate(xs, 1)}
        m.show(K.hosts)
    return not K.holders()


def rule_b(net):
    """On hosts that keep master seeds, two retired keys show a move to strangers under a higher label."""
    K = scene(net, "", True)
    m = Move(K, machines(net, "efgh"), 11).whole()
    m.show(K.hosts)
    n = Move(K, machines(net, ["x1", "x2", "x3", "x4"]), 12)
    n.sid = H("made up")
    forge(n, {i: ghost(h, K, i) for i, h in enumerate(K.hosts[:2], 1)}, Lin(1)).take().show(m.L.hosts)
    return not m.L.holders()


def copies(net, seeds=False):
    """Strangers copy the link keys of a record into a record of their own and show a move out of it, to the holders, or to newcomers whose seeds have no name yet."""
    K = scene(net, "")
    m, xs = Move(K, machines(net, "efgh"), 11), machines(net, ["x1", "x2", "x3", "x4"])
    V, S = m.L if seeds else K, Held.__new__(Held)
    c = dict(V.record, vks=tuple(x.label(label=V.record["label"])[0]["vk"] for x in xs))
    c["sigs"] = tuple(x.sign(x.disk["labels"][c["label"]], "link", ek, purpose(c)) for x, ek in zip(xs, c["eks"]))
    S.hosts, S.net, S.key, S.name, S.record = xs, net, K.key, K.name, c
    n = Move(S, machines(net, ["x5", "x6", "x7", "x8"]), 12)
    n.sid = H("made up")
    forge(n, dict(enumerate(xs[:3], 1)), Lin(1)).take().show(V.hosts)
    return not m.whole().receipts if seeds else not K.holders()


def unasked(net, how):
    """A newcomer is sent gifts with no word to take: true ones, or those of strangers on a task of their own."""
    K = scene(net)
    m = Move(K, machines(net, "efgh", "e"), 11)
    if how == "true":
        K.say("join", m.t)
        m.give().take().show(K.hosts)
        return net.fixes() or K.holders() + m.L.holders() < 3
    S = born(machines(net, ["x1", "x2", "x3", "x4"]), 20, K.key, K.name)
    m.K, m.t, m.sid = S, S.task(m.L), H("made up")
    return bool(forge(m, dict(enumerate(S.hosts[:3], 1)), Lin(2)).take().receipts.keys() - {1})


def public(net):
    """Three signed approvals serve a member whose caller said nothing."""
    K = scene(net, "")
    return sign(K, approve=lambda: endorsed(K.hosts[:3], K)) and not net.fixes()


def chain(net, bad, keep):
    """Three moves with proofs and restarts, and one cheater in each record."""
    K = scene(net, "abcd"[bad], keep)
    ok = sign(K, msg="m0")
    for o, names in enumerate(("efgh", "ijkl", "mnop"), 1):
        m = Move(K, machines(net, names, names[(bad + o) % 4]), 10 + o)
        K.say("join", m.t), m.L.say("take", m.t)
        [h.restart() for h in K.hosts + m.L.hosts]
        m.give().take().show(K.hosts + m.L.hosts)
        ok = ok and not K.holders() and sign(m.L, msg="m%d" % o)
        K = m.L
    return ok and not net.fixes()


def abandoned(net):
    """A silent newcomer is left out, and the first name goes by Rule B on words to erase."""
    K = scene(net)
    m = Move(K, machines(net, "efgh"), 11).whole(1, 2, 3)
    n = Move(K, m.L.hosts[:3] + machines(net, "i"), 12).whole()
    m.L.say("erase", n.t, 1, 2, 3), m.L.hosts[3].give_up(label=11)
    n.show(K.hosts + m.L.hosts)
    return m.L.holders() == 3 and not K.holders() and sign(n.L) and not net.fixes()


def onto(net):
    K = scene(net)
    m = Move(K, K.hosts, 11).whole()
    m.show(K.hosts)
    return K.holders() == 3 and sign(m.L) and not net.fixes()


honest = ([P(chain, bad=b, keep=k) for b in range(4) for k in (False, True)] + [abandoned, onto, public]
          + [lambda n: not late(n, True), lambda n: not late_newcomer(n, True, True), lambda n: late_newcomer(n, True)])
note = "11 honest runs and 3 controls on hosts that keep master seeds: late falls show nothing, and a late newcomer gives the key while the old record is open and not once it is closed"
table = [
    ("word kind, word share", "the kind of a word and the share that it serves: the key, on words to take or to erase", [P(role, how=h) for h in ("take", "erase")]),
    ("word task", "the task in a word: the key, on a word for another move or for a batch", [P(role, how=h) for h in ("task", "batch")]),
    ("kinds stay, places stay", "words keep their kinds and their places at a start, both: the key", [P(role, how="restart")]),
    ("approval record", "an approval names the record: a forgery, under the true name", [P(impostor, name=True)]),
    ("approval record, approval name", "record and name: a forgery, under another name", [P(impostor, name=False)]),
    ("approval name", "the name: a forgery, on a word for another key of the record", [P(sibling, signed=False)]),
    ("signed record", "a signed approval is made for the record in the word: a forgery", [P(impostor, name=True, signed=True)]),
    ("signed name", "and for the name: the same", [P(sibling, signed=True)]),
    ("own output", "a host stores its own output only: the key", [handed]),
    ("link seed goes", "the link seed goes with the share: the key, from late falls", [late]),
    ("processes end", "an erasure ends processes: the same", [P(late, live=True)]),
    ("bytes wiped", "the bytes of a link seed are wiped: the same, on hosts that keep master seeds", [P(late, keep=True)]),
    ("master goes", "the master seed goes: the key, by late holders or a late newcomer", [late_holders, late_newcomer]),
    ("proof record", "a proof erases a share only under its record: the key is lost, on a record of strangers", [copies]),
    ("master goes", "[limit] the master seed goes at a give-up: the key is lost, on receipts of a closed target", [receipts]),
    ("erase word", "[limit] Rule B asks for a word: the key is lost, on hosts that keep master seeds", [rule_b]),
    ("proof line", "[limit] a seed with no name goes only if the record lists both its keys: a move cannot end", [P(copies, seeds=True)]),
]
every = [P(role, how=h) for h in ("take", "erase", "restart")]
idle = [
    ("word kind", "the kind alone", every),
    ("word share", "the share alone", every),
    ("kinds stay", "the kinds at a start alone", every[2:]),
    ("places stay", "the places at a start alone", every[2:]),
    ("take word", "the word to take", [P(unasked, how=h) for h in ("true", "false")]),
    ("words go", "erasing words", [late, late_holders, late_newcomer]),
    ("bytes wiped", "wiped bytes, on hosts that erase master seeds", [late, late_holders]),
]
