"""Validators that vote on links, with tests of the rules that they keep.

Links are ideal: a tag that only the sender can form names both ends. The network may hold, lose, reorder and repeat messages.
The engine keeps rules (a) to (c), enters a view when it is told to, and sends its nullify vote again at each further timeout.
"""
from _inputs_kit import *


class Linked(Party):
    """A validator with its engine. The disk holds the journal: own votes, own ready messages and accepted subjects."""

    def __init__(s, net, name, sk, dom, members, book, disk=None):
        super().__init__(net, name)
        s.sk, s.dom, s.members, s.book = sk, dom, list(members), book
        s.N = len(members)
        s.f = (s.N - 1) // 3
        s.T = s.N - s.f
        s.disk = disk or dict(epoch=1, view=1, cast={}, took={}, ready=set())
        s.got, s.ready, s.echoed, s.offers = {}, s.disk["ready"], set(), {}
        for b in s.sent("vote") + s.sent("ready"):
            s.file(s.name, b)

    def restart(s):
        disk = wire(s.disk)
        if not s.keeps("the journal holds ready messages"):
            disk["ready"] = set()
        return Linked(s.net, s.name, s.sk, s.dom, s.members, s.book, disk)

    def body(s, word, kind, view, proposal): return dict(dom=s.dom, word=word, kind=kind, view=view, proposal=proposal if kind == "notarize" else None)

    def sent(s, word):
        """The own messages that the journal holds."""
        held = s.ready if word == "ready" else [(k, view, p) for view, mine in s.disk["cast"].items() for k, p in mine.items()]
        return [s.body(word, *x) for x in sorted(held, key=repr)]

    def out(s, word, kind, view, proposal):
        """Messages to all peers. The own message is counted too."""
        body = s.body(word, kind, view, proposal)
        s.file(s.name, body)
        return [sealed(s.net, s.sk, s.name, p, body) for p in s.members if p != s.name]

    def cast(s, kind, view, proposal=None):
        """The engine: rules (a) to (c) on the journal."""
        mine = s.disk["cast"].setdefault(view, {})
        if kind in mine or kind == "finalize" and ("nullify" in mine or ("notarize", view) not in s.disk["took"]) or kind == "nullify" and "finalize" in mine:
            return []
        mine[kind] = proposal
        s.net.cast.setdefault((s.dom, kind, view, proposal), set()).add(s.name)
        return s.out("vote", kind, view, proposal)

    def slot(s, word, kind, view, proposal):
        return (word if s.keeps("filed under the word") else None, kind if kind == "notarize" or s.keeps("filed under the kind") else None, view,
                proposal if s.keeps("filed under the proposal") else None)

    def file(s, who, b):
        e, v = b["view"]
        view = (e if s.keeps("the epoch in a view") else s.disk["epoch"], v if s.keeps("the number in a view") else s.disk["view"])
        got = s.got.setdefault(s.slot(b["word"], b["kind"], view, b["proposal"]), [])
        if who not in got or not s.keeps("once for each sender"):
            got.append(who)
        s.seen = getattr(s, "seen", set()) | {(b["kind"], view, b["proposal"])}
        return view

    def leader(s, view): return s.members[-view[1] % s.N]

    def subjects(s):
        """The subjects that the filed messages may serve, each with the proposal toward which it counts."""
        for kind, view, p in sorted(getattr(s, "seen", ()), key=repr):
            own = s.disk["cast"].get(view, {}).get("notarize")
            if kind == "notarize":
                yield kind, view, p, (p if s.keeps("filed under the proposal") else own)
                continue
            for k in (kind,) if s.keeps("filed under the kind") else ("nullify", "finalize"):
                to = None if k == "nullify" else s.disk["took"].get(("notarize", view)) or (None if s.keeps("toward the accepted notarization") else own)
                if k == "nullify" or to is not None:
                    yield k, view, None, to

    def settle(s):
        now = (s.disk["epoch"], s.disk["view"])
        out, more = s.cast("notarize", now, s.offers[now]) if now in s.offers else [], True
        while more:
            more = False
            for kind, view, p, to in list(s.subjects()):
                if kind == "notarize" and to is None:
                    continue
                votes, readies = (len(s.got.get(s.slot(w, kind, view, p), ())) for w in ("vote", "ready"))
                if (kind, view) not in s.disk["took"] and (votes >= (s.N if s.keeps("N votes to accept") else s.T)
                                                           or not s.keeps("the engine assembles nothing") and votes >= s.T
                                                           or readies >= (s.T if s.keeps("T ready messages to accept") else s.f + 1)):
                    out, more = out + s.accept(kind, view, to), True
                if (kind, view, to) not in s.ready and (votes >= s.T - (not s.keeps("T votes to be ready")) or readies >= s.f + s.keeps("f + 1 ready messages to be ready")):
                    out, more = out + s.get_ready(kind, view, to), True
            for (kind, view), to in list(s.disk["took"].items()):
                if (kind, view, to) not in s.ready and s.keeps("ready on its own acceptance"):
                    out, more = out + s.get_ready(kind, view, to), True
        return out

    def get_ready(s, kind, view, to):
        s.ready.add((kind, view, to))
        return s.out("ready", kind, view, to)

    def accept(s, kind, view, to):
        s.disk["took"][kind, view] = to
        return s.cast("finalize", view, to) if kind == "notarize" else []

    @step("epoch", "view")
    def enter(s, epoch, view):
        s.disk.update(epoch=epoch, view=view)
        return s.settle()

    @step("proposal")
    def propose(s, proposal):
        """The engine of the leader."""
        now = (s.disk["epoch"], s.disk["view"])
        if s.leader(now) != s.name:
            raise Refused("leader")
        return s.cast("notarize", now, proposal) + s.settle()

    @step()
    def start(s):
        said = [p for p in s.members if p != s.name] if s.keeps("it says that it has entered") else []
        return [dict(link=s.name, to=p, dom=s.dom, tag=s.net.sign(s.sk, "entered", s.name, p, s.dom)) for p in said]

    @step("link", "to", "dom", "tag")
    def entered(s, link, to, dom, tag):
        if to != s.name or link not in s.members or dom != s.dom or not s.net.valid(s.book[link], tag, "entered", link, to, dom):
            raise Refused("link")
        return s.again(link) if s.keeps("sent again at the word of entry") else []

    def again(s, peer):
        held = (s.sent("vote") if s.keeps("votes are sent again") else []) + (s.sent("ready") if s.keeps("ready messages are sent again") else [])
        return [sealed(s.net, s.sk, s.name, peer, b) for b in held]

    @step()
    def timeout(s):
        """A nullify vote, or the same bytes again."""
        now = (s.disk["epoch"], s.disk["view"])
        if "nullify" in s.disk["cast"].get(now, {}):
            return [sealed(s.net, s.sk, s.name, p, s.body("vote", "nullify", now, None)) for p in s.members if p != s.name]
        return s.cast("nullify", now) + s.settle()

    @step("peer")
    def up(s, peer):
        """A link comes up."""
        if peer not in s.members or peer == s.name:
            raise Refused("link")
        return s.again(peer) + s.settle()

    @step("link", "to", "body", "tag", "sender?")
    def take(s, link, to, body, tag, sender=None):
        if to != s.name or link not in s.book or not s.net.valid(s.book[link], tag, "link", link, to, body, sender):
            raise Refused("link")
        if body.keys() != {"dom", "word", "kind", "view", "proposal"} or body["word"] not in ("vote", "ready") or (body["proposal"] is None) == (body["kind"] == "notarize"):
            raise Refused("form")
        who = link if s.keeps("the sender from the link") or sender is None else sender
        s.need(the_sender_is_a_member=who in s.members, the_domain_is_equal=body["dom"] == s.dom,
               the_kind_of_a_message_is_one_of_three=body["kind"] in ("notarize", "finalize", "nullify"))
        view = s.file(who, body)
        if (body["word"], body["kind"]) == ("vote", "notarize") and s.keeps("a proposal is handed on") and (who == s.leader(view) or not s.keeps("from the leader only")):
            s.offers.setdefault(view, body["proposal"])
        echo, key = [], (body["kind"], body["view"], body["proposal"])
        if body["word"] == "vote" and not s.keeps("only the engine votes") and key not in s.echoed:
            s.echoed.add(key)
            echo = s.out("vote", *key)
        return echo + s.settle()

    @step("kind", "view", "proposal", "names")
    def certificate(s, kind, view, proposal, names):
        s.need(no_certificate_from_a_peer=False)
        if len(set(names) & set(s.members)) < s.T or (kind, view) in s.disk["took"]:
            raise Refused("names")
        return s.accept(kind, view, proposal) + s.settle()


def sealed(n, sk, frm, to, body, sender=None):
    m = dict(link=frm, to=to, body=body, tag=n.sign(sk, "link", frm, to, body, sender))
    return m if sender is None else dict(m, sender=sender)


class Links:
    """The network and the cheaters. It reads messages, and only the judges below read the journals."""

    def __init__(w, n, N, bad, strangers=0, doms=(b"one",)):
        n.cast = {}
        w.n, w.N, w.f, w.dom = n, N, (N - 1) // 3, doms[0]
        w.T, w.names = N - w.f, ["v%d" % i for i in range(N)]
        w.bad, w.good = w.names[N - bad:], w.names[:N - bad]
        w.out = ["s%d" % i for i in range(strangers)]
        keys = {x: n.pair("sig") for x in w.names + w.out}
        w.sk, book = {x: keys[x][0] for x in w.bad + w.out}, {x: k[1] for x, k in keys.items()}
        w.on = {d: {x: Linked(n, x, keys[x][0], d, w.names, book) for x in w.good} for d in doms}
        w.v, w.held = w.on[w.dom], []

    def run(w, msgs, hold=lambda m: False, on=None):
        """Delivers messages and their answers. Held messages wait."""
        todo, on = list(msgs), on or w.v
        while todo:
            m = todo.pop(0)
            if m["to"] in on:
                if hold(m):
                    w.held.append(m)
                else:
                    todo += (on[m["to"]].take if "body" in m else on[m["to"]].entered)(**m) or []

    def release(w, on=None):
        held, w.held = w.held, []
        w.run(held, on=on)

    def each(w, what, who=None, on=None, **m): return [x for v in (who or w.good) for x in getattr((on or w.v)[v], what)(**m) or []]

    def links(w): w.run([m for x in w.good for p in w.good if p != x for m in w.v[x].up(peer=p) or []])
    def restart(w, who): w.v.update({x: w.v[x].restart() for x in who})

    def lie(w, word, kind, view, proposal, to, frm=None, sender=None):
        body = dict(dom=w.dom, word=word, kind=kind, view=view, proposal=proposal)
        return [sealed(w.n, w.sk[c], c, t, body, sender) for c in (frm or w.bad) for t in to]

    def lead(w, proposal, to, view=(1, 1)):
        """The false leader of view 1 shows a proposal to some validators."""
        return w.lie("vote", "notarize", view, proposal, to, w.bad[-1:])

    def scatter(w, to, view=(1, 1)): return [m for x in to for m in w.lead(H("for", x), [x], view)]

    def stuck(w, view):
        """All time out twice, and the view is neither final nor nullified."""
        w.run(w.each("timeout"))
        w.run(w.each("timeout"))
        return not w.held and set(w.took("finalize", view) + w.took("nullify", view)) == {False}

    def bare(w):
        """An honest validator has accepted a subject with no cover."""
        return any(len(w.n.cast.get((d, k, view, to), set())) + len(w.bad) < w.T for d, on in w.on.items() for v in on.values() for (k, view), to in v.disk["took"].items())

    def took(w, kind, view): return [v.disk["took"].get((kind, view), False) for v in w.v.values()]
    def alone(w, kind, view): return not w.held and 0 < sum(x is not False for x in w.took(kind, view)) < len(w.good)
