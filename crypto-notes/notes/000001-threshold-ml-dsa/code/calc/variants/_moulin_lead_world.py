"""A committee, a network and cheaters for moulin_lead_inputs.py."""
from _moulin_lead_desk import *


class World:
    def __init__(w, net, T, N, bad=(), f=None, host=0, stuck=False):
        """stuck makes the source of the coordinator repeat: on bytes that nobody else holds if it is True, and else on the given bytes, which all know."""
        same = net.rng.bytes(32) if stuck is True else stuck
        w.net, w.I, w.bad, w.seen, w.replies, w.signed, w.helped = net, Ideal(net), set(bad), [], [], 0, f is not None
        w.pk = w.I.key()
        w.m = {i: Member(net, w.I, "p%d" % i, i in w.bad) for i in range(1, N + 1)}
        w.desc, w.name = w.committee(w.m, T, (T - 1) // 2 if f is None else f, w.pk, w.I.secret[w.pk])
        w.lead = Lead(net, w.I, w.m[host].memory if host else None, (lambda: same) if stuck else None)
        w.second = net.pair("sig")  # a coordinator in the list of the hosts that lies
        w.serve(w.desc, w.pk)
        w.lead.take_sharing(desc=w.desc, file=key_file(w.I, w.desc, w.name, w.pk))

    def serve(w, desc, pk):
        """The operators set the hosts and the coordinator for this committee."""
        [x.leads.update((w.lead.lk, w.second[1])) for x in w.m.values()]
        w.lead.operator(tr=H("tr", pk), links={i: x.lk for i, x in w.m.items()}, desc=H(desc))

    def greet(w, i, sk, lk):
        """Another coordinator starts a channel to party i."""
        a = w.net.rng.bytes(32)
        up = w.m[i].hello(fr=frame(w.net, sk, 0, a, lk, b"", 0, -1, dict(desc=H(w.desc)), i))
        return a + (up["body"]["bytes"] if up else bytes(32))

    def committee(w, m, T, f, pk, secret, order=0, old=b""):
        """A stored sharing of secret under pk among the members m."""
        desc, name, co = dict(T=T, f=f, order=order, helped=w.helped, keys=[w.net.rng.bytes(32) for _ in m]), w.net.rng.bytes(32), poly(w.net.rng, secret, f)
        keys = {frozenset(p): w.net.rng.bytes(32) for p in itertools.combinations(m, 2)}
        for i, x in m.items():
            x.shares[H(desc)] = dict(name=name, pk=pk, old=old, helped=w.helped, T=T, f=f, N=len(m), i=i, x=value(co, i), keys={j: keys[frozenset((i, j))] for j in m if j != i})
        return desc, name

    def approve(w, M, but=()): [x.approved.add((w.lead.sname, M)) for i, x in w.m.items() if i not in but]
    def as_(w, i, fr, body): return frame(w.net, w.m[i].sk, *(fr[k] for k in ("sender", "chan", "lead", "batch", "phase", "round")), body)

    def carry(w, frames, call, adv):
        """One round. Cheaters speak after the honest parties, and the network may add frames. What the adversary sends comes first."""
        ups, frames = {}, {i: adv.down(w, i, fr, call) for i, fr in frames.items()}
        w.replies += frames.values()
        w.I.now += 1
        for i in sorted(frames, key=lambda i: i in w.bad):
            for x in adv.inject(w, i, frames[i]):
                ups.setdefault(i, []).append(getattr(w.m[i], x[0])(fr=x[1]))
            if i in w.bad:
                adv.before(w, i, frames[i], ups)
            up = getattr(w.m[i], call)(fr=frames[i])
            ups.setdefault(i, []).append(up)
        sent = {i: next((x for x in u if x and x["chan"] == frames[i]["chan"]), None) for i, u in ups.items()}
        for msg in adv.extra(w, frames, sent):
            w.lead.take(**msg)
        for i, fr in sent.items():
            if i not in w.bad and fr:
                w.lead.take(fr=adv.up(w, i, fr))
        for i in sorted(w.bad & set(sent)):
            fr = sent[i] and adv.cheat(w, i, sent[i], sent)
            fr and w.lead.take(fr=fr)
        w.seen += [x for x in sent.values() if x]
        return sent

    def batch(w, adv, helpers=0, **more):
        """It gives the number of a ready batch, or None, "none" or "failed"."""
        got = w.lead.open(helpers=helpers, **more)
        return w.drive(adv, *got) if isinstance(got, tuple) else got

    def drive(w, adv, id, frames):
        call = "hello"
        while True:
            sent = w.carry(frames, call, adv)
            adv.after(w, id, 0, sent)
            if w.lead.live[id]["due"]:
                return id if adv.skips or w.lead.complaints(id=id) is True else "failed"
            frames, call = w.lead.close(id=id), "open" if call == "hello" else "reply"
            if frames == "failed":
                return frames

    def phase(w, id, adv, M, n=1, request="r", three=False, **more):
        """It gives the list of attempts that signed, or None, "retired" or "failed"."""
        got = w.lead.request(id=id, n=n, M=M, request=request, three=three, **more)
        if got is None and w.lead.live[id]["due"]:
            got = w.lead.request(id=id, n=n, M=M, request=request, three=three, **more) if w.lead.complaints(id=id) is True else "failed"
        if not isinstance(got, tuple):
            return got
        (phase, w.kind, frames), call = got, "request"
        while True:
            sent = w.carry(frames, call, adv)
            adv.after(w, id, phase, sent)
            if w.lead.live[id]["due"] and w.lead.live[id]["phases"][phase]["done"]:
                return [] if adv.skips or w.lead.complaints(id=id) is True else "failed"
            frames, call = w.lead.online(id=id, phase=phase), "reply"
            if not isinstance(frames, dict):
                w.signed += sum(frames) if isinstance(frames, list) else 0
                return frames

    def life(w, adv, most, n=1, helpers=0, three=False, **more):
        """Batches and phases on one message, until it is signed, no set is left, or most batches have run."""
        w.helped or w.approve(b"m")
        for _ in range(most):
            id = w.batch(adv, helpers, **more)
            if id in ("none", "ended"):
                return id
            if w.helped and isinstance(id, int):  # only the signers of this batch approve
                [x.approved.clear() for x in w.m.values()]
                w.approve(b"m", set(w.m) - set(w.lead.log[id]["G"]))
            while isinstance(id, int):
                got = w.phase(id, adv, b"m", n, three=three)
                if not isinstance(got, list):
                    break
                if any(got):
                    w.lead.live.pop(id)
                    return "signed"
        return "open"

    def failures(w): return [x["found"] for x in w.lead.log if "found" in x]
    def named(w, good=None):
        w.lead.settle()
        good = set(w.m) - w.bad if good is None else good
        return bool(w.lead.plan.id & good) or any(p <= good for p in w.lead.plan.disp)
    def late(w): return any(set(x["silent"]) - w.bad for x in w.failures())
    def over(w):
        p = w.lead.plan
        return sum(any(x.values()) for x in w.failures()) > bound(p.T, p.N, p.f, len(w.bad))


class Calm:
    """A network that delivers, and cheaters that follow the steps. Plays change single hooks."""
    skips = False

    def __init__(a, **hooks): a.__dict__.update(hooks)
    def down(a, w, i, fr, call): return fr
    def up(a, w, i, fr): return fr
    def inject(a, w, i, fr): return ()
    def extra(a, w, frames, sent): return ()
    def before(a, w, i, fr, ups): pass
    def cheat(a, w, i, fr, sent): return fr
    def after(a, w, id, phase, sent): pass


def false_tags(w, i, fr, to): return w.as_(i, fr, dict(fr["body"], tags={j: w.net.rng.bytes(32) if j in to else t for j, t in fr["body"]["tags"].items()}))


def moved(w, i, fr, shifts):
    """Cheater i shifts its shares, and tags what it sends."""
    r = next(x for x in w.m[i].runs.values() if x["chan"] == fr["chan"])
    x = r["phases"][fr["phase"]] if fr["phase"] else r
    x["own"] = [(v + d) % PRIME for v, d in zip(fr["body"]["share"], shifts)]
    body = dict(fr["body"], share=x["own"])
    if "tags" in body:
        body["tags"] = w.m[i].tags(x, fr["round"], x["own"], r["task"]["W"])
    return w.as_(i, fr, body)


def through(i, zeros): return math.prod(i - z for z in zeros) % PRIME


class Wild(Calm):
    """Cheaters that pick a move at random in each round."""

    def cheat(a, w, i, fr, sent):
        r, body = w.net.rng, fr["body"]
        kind = r.choice(["true"] * 9 + ["silent", "form", "complain", "tags", "share", "line", "round"])
        good = [j for j in sent if j not in w.bad]
        if kind == "silent":
            return None
        if kind == "form":
            return w.as_(i, fr, {})
        if kind == "complain":
            return w.as_(i, fr, ("complaint", int(r.choice(good))))
        if kind == "tags" and "tags" in body:
            return false_tags(w, i, fr, {int(x) for x in r.choice(good, int(r.integers(1, 3)))})
        if kind in ("share", "line") and "share" in body and any(x["chan"] == fr["chan"] for x in w.m[i].runs.values()):
            return moved(w, i, fr, [int(r.integers(1, PRIME)) if kind == "share" else through(i, good[:w.lead.f]) for _ in body["share"]])
        if kind == "round" and body.get("vals"):
            return w.as_(i, fr, dict(body, vals=[(v + 5000 * (r.random() < .5)) % PRIME for v in map(int, body["vals"])]))
        return fr


class Noisy(Wild):
    """Beside these, a network that repeats old frames in both directions, and tells of notices and false times."""

    def extra(a, w, frames, sent):
        w.lead.time(now=w.I.now + 99)
        return [dict(fr=x) for x in [w.seen[k] for k in w.net.rng.integers(0, len(w.seen), 3)] + [x for x in sent.values() if x][:1]] if w.seen else ()

    def inject(a, w, i, fr):
        old = [x for x in w.replies if x is not fr and (x["chan"], x["phase"], x["round"]) != (fr["chan"], fr["phase"], fr["round"])]
        pick = [old[k] for k in w.net.rng.integers(0, len(old), 2)] if old else []
        return [("hello" if x["round"] < 0 else "reply" if x["round"] else "request" if x["phase"] else "open", x) for x in pick]

    def after(a, w, id, phase, sent): w.lead.notice(id=id, phase=phase, i=int(w.net.rng.choice(list(sent))))
