"""Parts of helped_quantum_inputs.py: the coordinator, which sees every message, and the judge of the game."""
from _helped_quantum_keys import *


def every(net, xs, show=None):
    xs = list(xs)
    (show or net.show)(xs)
    if any(x is None for x in xs):
        raise Refused("stalled")
    return xs


def run_batch(net, bs, task, pause=lambda macs: None, holders=()):
    """holders lists the hosts whose K stands in the products, NS shows for each."""
    products = lambda xs: [net.lend(x[i * NS:(i + 1) * NS], b.host, y) for b, x in zip(bs, xs) if x is not None for i, y in enumerate(holders)]
    nonces = every(net, (b.nonce(task=task) for b in bs))
    dealt = every(net, (b.deal(nonces=nonces) for b in bs))
    shown = every(net, (b.show(dealt={i: d[b.me] for i, d in enumerate(dealt) if b.me in d}) for b in bs), products)
    lanes = through({j + 1: x for j, x in enumerate(shown)}, 0)
    macs = every(net, (b.echo(lanes=lanes) for b in bs))
    pause(macs)
    last_echo(net, bs, macs)


def last_echo(net, bs, macs): every(net, (b.passes(macs={i: m[b.me] for i, m in enumerate(macs) if i != b.me}) for b in bs))


class Key:
    """One key generation. ok says that all parties have stored. told changes the copies of ciphertexts that travel with the messages, and forms gives single parties another form."""

    def __init__(k, net, helpers, holders=None, T=2, h=1, form=BASE, task=None, told=None, forms={}, swap=None, listed=None):
        k.net, k.helpers, k.holders, k.T, k.h, k.task = net, helpers, holders or helpers, T, h, task or net.rng.bytes(16)
        com = dict(helpers=listed or [x.ek for x in helpers], holders=listed or [x.ek for x in k.holders], T=T, h=h, form=form)
        k.p, k.ok = [Process(x, k.task, com | dict(form=forms.get(i, form)), i) for i, x in enumerate(helpers + (holders or []))], False
        try:
            k.first = (swap or (lambda first: first))(every(net, (p.start() for p in k.p)))
            k.run(told)
        except Refused:
            pass

    def run(k, told=None):
        net, ps, first = k.net, k.p, k.first
        copies = lambda me, cts: {} if not told else dict(told={q: (told("own", cts(me, q)), told("peer", cts(q, me))) for q in ps[me].peers})
        links = every(net, (p.links(cts={q: first[q]["cts"][p.me] for q in p.peers}, fresh={q: first[q]["fresh"] for q in p.peers}, **copies(p.me, lambda a, b: first[a]["cts"][b])) for p in ps))
        dealt = every(net, (p.deal(links={q: links[q][p.me] for q in p.peers}, **copies(p.me, lambda a, b: links[a][b][0])) for p in ps))
        hs = [p for p in ps if p.helps]
        every(net, (p.take(dealt={i: d[p.me] for i, d in enumerate(dealt) if p.me in d}) for p in hs))
        run_batch(net, [p.circuit for p in hs], hs[0].circuit.task)
        k.s1 = through({p.me + 1: p.circuit.out[:NS] for p in hs[:k.h + 1]}, 0)      # for the judge alone
        t = every(net, (p.public() for p in hs))
        every(net, (p.products(lists=[x["t"] for x in t], macs={i: x["macs"][p.me] for i, x in enumerate(t) if i != p.me}) for p in hs))
        run_batch(net, [p.second for p in hs], hs[0].second.task, holders=k.holders)
        last = every(net, (p.last() for p in hs), k.last)
        kids = every(net, [p.helper_end(echo={i: x["echo"][p.me] for i, x in enumerate(last) if i != p.me}) for p in hs]
                     + [p.holder_end(pk=last[0]["pk"], dg=last[0]["dg"], parts=[(x["masked"], x["sent"].get(p.me - p.M), x["macs"][p.me - p.M]) for x in last]) for p in ps if not p.helps])
        k.kid, k.ok = kids[0], len(set(kids)) == 1

    def last(k, xs):
        for x in filter(None, xs):
            masked = x.get("masked", [])
            k.net.show(x | dict(masked=list(masked[:NS])))
            [k.net.lend(masked[(i + 1) * NS:(i + 2) * NS], y) for i, y in enumerate(k.holders)]

    def fallen(k, x):
        """Which listed keys the game counts as fallen. These two rules are rules of counting, and change no step."""
        return x.kind != "played" and x.corrupt and (x.kind == "machine" or k.net.keeps("made keys fall" if x.kind == "made" else "other keys fall"))

    def counts(k):
        """A whole helper has sent its point of the public key, and the committee is in bounds."""
        return (any(p.sent and p.host.kind == "machine" and not p.host.corrupt for p in k.p)
                and sum(map(k.fallen, k.helpers)) <= k.h and sum(map(k.fallen, k.holders)) <= k.T - 1)

    def found(k): return hasattr(k, "s1") and k.counts() and k.net.sums(k.s1) == NS

    def signer(k, j):
        x = k.holders[j]
        return x.open.get(k.kid) or Signer(x, k.kid)

    def batch(k, groups=2, task=None, pause=lambda macs: None):
        """The callers of all helpers start a batch. Gives its task, or None."""
        task, bs = task or k.net.rng.bytes(16), []
        for x in k.helpers:
            if (k.kid, task) in x.disk["batches"] and not x.corrupt:
                return None
            x.disk["batches"].add((k.kid, task))
            rec = x.load(k.kid)
            bs.append(Batch(x, rec, rec["helpers"], k.kid, task, x.seed("batch"), groups * EACH))
        try:
            run_batch(k.net, bs, task, pause)
        except Refused:
            return None
        for x, b in zip(k.helpers, bs):
            x.runs[task] = b
        return task

    def hand(k, task, S, groups=(0,), nonces=None, senders=None):
        """A request and the messages of its senders (all helpers, if none are named), or None."""
        S = list(S)
        nonces = nonces or k.net.show([k.signer(j).nonce() for j in S])
        if task is None or None in nonces or any(task not in x.runs for x in k.helpers):
            return None
        req = dict(groups=list(groups), S=S, nonces=nonces, senders=list(senders or range(len(k.helpers))))
        sent = [k.helpers[a].runs[task].hand(**req) for a in req["senders"]]
        for a, m in zip(req["senders"], sent):
            for row in m["rows"].values() if m else ():
                k.net.show([list(row[:EACH]), m["macs"]])
                [k.net.lend(row[EACH + n:EACH + n + 1], k.helpers[a], k.holders[i]) for n, i in enumerate(S)]
        if None in sent:
            return None
        bs = [x.runs[task] for x in k.helpers]
        true = {g: through({b.me + 1: b.out[g * EACH:(g + 1) * EACH] for b in bs[:k.h + 1]}, 0) for g in groups}      # for the judge alone
        return dict(req=req, rid=bs[0].rid, sent=sent, true=true, lab=H("label", k.kid, bs[0].rid, *req.values()))

    def take(k, hand, who=None):
        return bool(hand) and all([(who or {}).get(j, k.signer(j)).take(rid=hand["rid"], mac=functools.reduce(xor, (m["macs"][j] for m in hand["sent"])), **hand["req"]) for j in hand["req"]["S"]])


class Attempt:
    def __init__(a, k, hand, group=0, who=None):
        a.k, a.net, a.at, a.S, a.true = k, k.net, dict(lab=hand["lab"], group=group), hand["req"]["S"], hand["true"][group]
        a.own, a.who = through({i + 1: m["rows"][group] for i, m in zip(hand["req"]["senders"], hand["sent"])}, 0), {j: (who or {}).get(j) or k.signer(j) for j in a.S}

    def ask(a, what, show=None, **msg): return every(a.net, (getattr(x, what)(**a.at, **{f: v(j) if callable(v) else v for f, v in msg.items()}) for j, x in a.who.items()), show)

    def locks(a, xs):
        for x in xs:
            if x is not None:
                a.net.show(list(x[:NS]))
                [a.net.lend(x[NS + n:NS + n + 1], a.k.holders[i]) for n, i in enumerate(a.S)]

    def two(a, msg, shift=0):
        """Rounds 1 and 2 on an approved message. shift changes the claim on E. Gives the sum of round 2, or None."""
        for x in a.who.values():
            x.approved.add((msg, tuple(a.S)))
        try:
            a.E = a.own[:1] + sum(a.ask("one", msg=msg))
            claim = (lambda j: a.E + shift(j)) if callable(shift) else a.E + shift
            a.psi, a.msg, a.claim = a.own[1:NS + 1] + sum(a.ask("two", E=claim)), msg, claim
            return a.psi
        except Refused:
            return None

    def three(a, shift=0):
        """Round 3. The coordinator reads each lock as a seed. True if the view then fixes the masks."""
        try:
            out = a.own[NS + 1:] + sum(a.ask("three", a.locks, psi=a.psi + shift))
        except Refused:
            return False
        d = H("chain", H("chain", H("chain", (a.at["lab"], a.at["group"]), (a.msg,)), (a.claim,)), (a.psi + shift,))
        a.seeds = {j: x.c.get(0, 0) for j, x in zip(a.S, out[NS:]) if set(x.c) <= {0}}
        a.net.tell(*(lock(d, j, g) for j, g in {**a.seeds, **getattr(a, "guess", {})}.items()))
        return a.net.sums(a.true[NS + 1:]) == NS

    def signs(a, msg):
        return a.two(msg) is not None and a.three() and (a.E == a.true[:1]).all() and (a.psi == a.true[1:NS + 1] + ball(msg, a.E) * a.k.s1).all()


def hosts(net, n, first=0, **k): return [Host(net, first + i, **k) for i in range(n)]


def unnamed(net):
    """True if whole parties hash a hidden secret of ML-KEM with no ciphertext, or beside another than its own."""
    known = net.close()
    for who, label, secrets, public in net.calls:
        if label in ("pair", "run") and not who.corrupt:
            cts = public[-1] if isinstance(public[-1], tuple) else (None, None)
            if any(s not in known and s in net.places and net.places[s] != ct for s, ct in zip(secrets, cts)):
                return True
    return False


def load(net, labels, keys):
    """The most hidden strings that whole parties have put under one address: label, numbers and, if the input holds it, the run's name."""
    known, names, at = net.close(), {p.name for k in keys for p in k.p}, {}
    for who, label, secrets, public in net.calls:
        if label in labels and not who.corrupt and secrets[0] not in known:
            one = 1 if label in ("nonce", "signer-nonce", "draw") else 2
            place = public if label == "nonce-seed" else (public[:one], [x for x in public if isinstance(x, bytes) and x in names])
            at.setdefault(repr((label, place)), set()).add(secrets[0])
    return max(map(len, at.values()), default=0)
