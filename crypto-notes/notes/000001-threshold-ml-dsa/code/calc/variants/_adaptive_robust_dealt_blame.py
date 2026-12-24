"""Committees, honest runs and the plays on blame in batches and blocks, for adaptive_robust_inputs.py."""
from _adaptive_robust_dealt_pipe import *


def shares(net, N, f, key):
    poly = {0: [key]} | {x: [int(net.rng.integers(P))] for x in range(1, f + 1)}
    return {j: at(poly, j)[0] for j in range(1, N + 1)}


def packed(net, f=1, corrupt=True, links=False):
    """N = 3f + 1 members, of which the last f cheat. An honest coordinator is party 1, and a corrupt one is party N."""
    N = 3 * f + 1
    net.bad, net.key = set(range(N - f + 1, N + 1)), int(net.rng.integers(1, P))
    sig, kem, sh = {j: net.pair("sig") for j in range(1, N + 1)}, {j: net.pair("kem") for j in range(1, N + 1)}, shares(net, N, f, net.key)
    rec = dict(f=f, vk={j: x[1] for j, x in sig.items()}, ek={j: x[1] for j, x in kem.items()}, links=links)
    rec["digest"] = H(rec)
    disk = {j: dict(me=j, rec=rec, sk=sig[j][0], dk=kem[j][0], share=sh[j]) for j in sig}
    return Lead(net, disk[N if corrupt else 1], {j: Member(net, disk[j], j in net.bad) for j in disk}, corrupt)


def pipe(net, f=1, corrupt=True, form=lambda j: "named", sig=None, key=None, bad=None):
    N = 3 * f + 1
    net.bad, net.key = set(range(N - f + 1, N + 1) if bad is None else bad), key or int(net.rng.integers(1, P))
    sig, sh, name = sig or {j: net.pair("sig") for j in range(1, N + 1)}, shares(net, N, f, net.key), net.rng.bytes(32)
    net.disk = {j: dict(me=j, pur=dict(f=f, vk={i: x[1] for i, x in sig.items()}, form=form(j)), sk=sig[j][0], share=sh[j], name=name) for j in sig}
    p = {j: Process(net, net.disk[j], j in net.bad) for j in sig}
    j = N if corrupt else 1
    return Hub(net, dict(me=j, rec=p[j].rec, sk=sig[j][0]), p, corrupt)


def fine(L): return [j for j in sorted(L.p) if j not in L.net.bad]
def last(B, j, kind): return max(k for k, x in enumerate(B["got"][j]) if x["kind"] == kind)
def named_by(L, accused, verdicts, **more): return bool(Judge(L.net, L.rec).count(accused=accused, verdicts=[v for v in verdicts if v], **more))
def liars(L, accused): return [L.p[c].verdict(accused) for c in L.net.bad]
def framed(L, case): return named_by(L, case["accused"], [L.p[v].replay(**case) for v in fine(L) if v != case["accused"]] + liars(L, case["accused"]))
def pair(L, accused, a, b, **more): return bool(a and b and Judge(L.net, L.rec).two_bodies(accused=accused, one=a, two=b, **more))
def scan(L, accused, msgs): return any(pair(L, accused, a, b) for k, a in enumerate(msgs) for b in msgs[:k] if a["kind"] == b["kind"])
def world(kind): return dict(packed=packed, pipe=pipe)[kind]
def begin(L, b=0): return L.open(b) if isinstance(L, Hub) else L.start()


def signs(L, B, msg=b"m"):
    [L.p[j].approved.add(msg) for j in L.p]
    nonce = at({j: [(c.o[1][0] + c.X["l"]) % P if isinstance(c, Core) else (c.B["o"][1][0] + c.X()["l"]) % P] for j in fine(L)[:L.f + 1] if j in B["M"] for c in [(getattr(L.p[j], "batches", 0) or L.p[j].blocks)[B["name"]]["core"]]}, 0)[0]
    return L.use(B, msg) == (nonce + coin("c", B["V"], msg) * L.net.key) % P


def dead(net, kind, f=1, level=1, corrupt=True, b=0, L=None, liar=None):
    """A batch or block that a lie of the last party, or of liar, kills, with all seeds shown."""
    L = L or world(kind)(net, f, corrupt)
    L.p[liar or 3 * f + 1].lie[level] = 1
    B = begin(L, b)
    B and L.run(B, [1, 2] + list(range(f + 3, 3 * f + 2)))
    return L, B or {}


def clean(L, B): return not any(framed(L, L.case(B, j, k)) for j in fine(L) for k in range(len(B["got"][j])) if j in B.get("seeds", ())) and not any(scan(L, j, B["got"][j]) for j in fine(L))


def calm(kind, f=1):
    def play(net):
        L = world(kind)(net, f, False)
        B = begin(L)
        return L.run(B) and signs(L, B) and clean(L, B) and not scan(L, 1, L.replies)
    return play


def caught(kind, f=1, level=1):
    def play(net):
        L, B = dead(net, kind, f, level, False)
        c = 3 * f + 1
        k = [k for k, x in enumerate(B["got"][c]) if x["kind"] == "terms"][level - 1]
        return named_by(L, c, [L.p[v].replay(**L.case(B, c, k)) for v in fine(L)[:f + 1]]) and clean(L, B) and not scan(L, 1, L.replies)
    return play


def victim(net, f=1, early=False, also=None, corrupt=True):
    """A false item toward party f + 2, which recovers. A lie in the terms then kills the block."""
    L, v = pipe(net, f, corrupt), f + 2
    c = 3 * f + 1
    L.p[c].lie.update({"items": lambda it: [it[x].__setitem__(0, (it[x][0] + 5) % P) for x in (v, also) if x], 2: 1})
    B, g = L.open(0), sorted({1, v} | set(range(f + 3, c + 1)) | {2})[-2 * f - 1:]
    g = g if v in g else sorted([v] + g[1:])
    if early:
        L.send(B, v, dict(what="level", level=1, list=g))
    L.recover(B, v)
    L.run(B, g)
    return L, B, v


def recovered(f):
    def play(net):
        L, B, v = victim(net, f, True, corrupt=False)
        c = 3 * f + 1
        return B["fit"][v]["kind"] == "proof" and named_by(L, c, [L.p[x].replay(**L.case(B, c, last(B, c, "terms"))) for x in fine(L)[:f + 1]]) and clean(L, B)
    return play


def two_relays(net, f=1, cut=True):
    """The tags of one echo come in two relays. The first is then replaced."""
    L = packed(net, f)
    B, g = L.start(), list(range(1, 2 * f + 2))
    tags = L.tags(B["fit"], 1)
    a, b = sorted(tags)[:f], sorted(tags)[f:2 * f]
    L.send(B, 1, dict(what="relay1", tags={j: tags[j] for j in a}, group=g))
    L.send(B, 1, dict(what="relay1", tags={j: tags[j] for j in b}, group=g))
    L.kill(B)
    case = L.case(B, 1, last(B, 1, "terms"))
    if cut:
        case["taken"][2] = (3, dict(what="relay1", tags={}, group=g))
    return framed(L, case)


def alter(kind, change, f=1, which="terms"):
    """A true case on honest party 1 (or on the victim of a false item), with one field changed."""
    def play(net):
        L, B = dead(net, kind, f)
        case = L.case(B, 1, [k for k, x in enumerate(B["got"][1]) if x["kind"] == which][0])
        change(L, B, case)
        return framed(L, case)
    return play


def other_group(L, B, case):
    n, m = case["taken"][-1]
    case["taken"][-1] = n, dict(m, **{"group" if "group" in m else "list": list(range(1, 2 * L.f + 2))})


def false_seed(L, B, case): case["seed"] = dict(case["seed"], body=dict(case["seed"]["body"], seed=L.net.rng.bytes(32)))
def old_seed(L, B, case): case["seed"] = dead(L.net, None, L.f, b=1, L=L)[1]["seeds"][1]
def false_key(L, B, case): case["keys"][max(L.p)] = L.net.rng.bytes(32)
def other_task(L, B, case): case["taken"][0] = (1, dict(case["taken"][0][1], task=H("another") if isinstance(L, Hub) else dict(digest=H("another"))))


def key_complaint(net, f=1, later=False):
    """A dealer masks a false batch key toward party 1, and later shows the true one."""
    L = packed(net, f)
    L.p[3 * f + 1].lie["parcels"] = lambda par: par[1].update(masked=net.rng.bytes(32))
    B = L.start()
    if later and not L.send(B, 1, dict(what="relay1", tags=L.tags(B["fit"], 1), group=list(range(1, 2 * f + 2)))):
        return False
    L.kill(B)
    return framed(L, L.case(B, 1, 2 if later else 1))


def complained(what):
    """A false batch key or item toward party 1. No message of an honest party draws a proof, and a false item names its dealer."""
    def play(net):
        L = packed(net, 1, False)
        L.p[4].lie["parcels"] = lambda par: par[1].update(masked=net.rng.bytes(32)) if what == "key" else par[1]["item"].__setitem__(0, (par[1]["item"][0] + 1) % P)
        B = L.start()
        L.run(B)
        return B["fit"][1]["kind"] == "complaint" and named_by(L, 4, [L.p[v].replay(**L.case(B, 4, 0)) for v in (1, 2)]) and clean(L, B)
    return play


def objects(how, f=1):
    """On links, a cheater masks a false key toward party 1, which objects and is answered. The objection comes to the replay of a later batch, or is left out."""
    def play(net):
        L, c = packed(net, f, True, True), 3 * f + 1
        L.p[c].lie["parcels"] = lambda par: par[1].update(masked=net.rng.bytes(32))
        B = L.start()
        if how == "old":
            del L.p[c].lie["parcels"]
            ob, B = B["objections"][1], L.start()
        L.kill(B)
        return framed(L, dict(L.case(B, 1, last(B, 1, "tags")), objections=ob if how == "old" else {}))
    return play


def objector(f, false):
    """An honest coordinator on links. The liar objects falsely, or masks a false key toward party 2, and then lies in its terms. The terms name it, and the deal does not."""
    def play(net):
        L, c = packed(net, f, False, True), 3 * f + 1
        L.p[c].lie.update(dict(object=[2]) if false else dict(parcels=lambda par: par[2].update(masked=net.rng.bytes(32))))
        L, B = dead(net, None, f, L=L)
        on = lambda kind: named_by(L, c, [L.p[v].replay(**L.case(B, c, [x["kind"] for x in B["got"][c]].index(kind))) for v in fine(L)])
        return set(B["objections"]) == {c if false else 2} and on("terms") and not on("deal") and clean(L, B) and not scan(L, 1, L.replies)
    return play


def pool(L, B):
    """The leaves with a true path, among those of recoveries and of all disclosures."""
    seen = [B["leaves"]] + [m["body"]["leaves"] for ms in B["heard"].values() for m in ms if m["kind"] == "seed"]
    return {x: y for d in seen for x, y in d.items() if leads(L.p[L.me], B, *x, y)}


def proved(L, B, c):
    """True if verdicts on some message of c, or two of its bodies, name it."""
    mine, more = [k for k, x in enumerate(B["got"][c]) if "sig" in x], dict(leaves=pool(L, B)) if isinstance(L, Hub) else {}
    return any(named_by(L, c, [L.p[v].replay(**L.case(B, c, k) | more) for v in fine(L)]) for k in mine) or scan(L, c, [B["got"][c][k] for k in mine])


def free(kind, how, f=1):
    """An honest coordinator. The liar signs its false terms on another request field, view or kind, or with no valid signature. The move works if the lie kills the run and nothing proves it."""
    def play(net):
        L, c = world(kind)(net, f, False), 3 * f + 1
        seal = L.p[c].seal

        def bad(k, view, request, body):
            if k != "terms":
                return seal(k, view, request, body)
            out = seal(how if how in ("points", "empty", "proof") else k, H(view) if how == "view" else view, H(request) if how == "request" else request, body)
            return dict(out, sig=net.rng.bytes(32)) if how == "signature" else out
        L.p[c].seal = bad
        L, B = dead(net, None, f, L=L)
        return c in B.get("seeds", ()) and not proved(L, B, c)
    return play


def unproved(L, B, c): return c in B.get("seeds", ()) and not proved(L, B, c)
def hushed(L, B): return bool(set(fine(L)) & (B or {}).get("silent", set()))
def junk(net): return [net.rng.bytes(32), net.rng.bytes(32)]


def bend(L, j, **change):
    """Party j changes its bodies of these kinds before it signs them."""
    seal = L.p[j].seal
    L.p[j].seal = lambda k, view, request, body: seal(k, view, request, change[k](body) if k in change else body)


def refusing(net, kind, step, f):
    """An honest coordinator. A cheater refuses this step and each later one, up to the request for votes."""
    L, c, on = world(kind)(net, f, False), 3 * f + 1, []
    real = L.p[c].deliver

    def deliver(name, number, msg):
        on.extend([1] * (msg["what"] == step))
        return real(name=name, number=number, msg=msg) if not on or msg["what"] in ("vote", "seeds", "disclose") else None
    L.p[c].deliver = deliver
    return dead(net, None, f, 0, L=L) + (c,)


def refuses(kind, step, f): return lambda net: unproved(*refusing(net, kind, step, f))
def left(step, f): return lambda net: (lambda L, B, c: B["silent"] == {c} and "seeds" not in B and signs(L, B))(*refusing(net, "packed", step, f))


def behind(net, what, how, f):
    """An honest coordinator. The answer of the liar to the last reply fails. It then signs a false notice or false ends on a history with no such reply, which no replay takes."""
    L, c = packed(net, f, False), 3 * f + 1
    p = L.p[c]
    real = p.deliver

    def deliver(name, number, msg):
        B = p.batches.get(name)
        run, V = (B["run"], B["core"].V) if B else (0, 0)
        out = real(name=name, number=number, msg=msg)
        if msg["what"] == "sums2" and how:
            B["run"], B["old"] = run, V
            return dict(signature=dict(out, sig=net.rng.bytes(32)), request=p.seal(out["kind"], out["view"], H(out["request"]), out["body"]), refusal=None)[how]
        if msg["what"] == "relay2":
            e = [int(x) for x in net.rng.integers(P, size=3)]
            return p.seal(what, B.get("old", V), out["request"], dict(points=e, sig=hedged(p, "ends", name, V, e)) if what == "ends" else {})
        return out
    p.deliver = deliver
    return dead(net, None, f, 0, L=L) + (c,)


def late(what, how, f): return lambda net: unproved(*behind(net, what, how, f))
def noticed(f): return lambda net: (lambda L, B, c: proved(L, B, c) and clean(L, B))(*behind(net, "notice", None, f))
def misfit(f): return lambda net: (lambda L, B, c: "seeds" not in B and signs(L, B))(*behind(net, "ends", None, f))


def unanswered(f):
    """An honest coordinator on links. A dealer masks a false key toward party 2 and refuses its objection. The move works if the batch still waits for party 2, which has answered all that it was sent."""
    def play(net):
        L, c = packed(net, f, False, True), 3 * f + 1
        L.p[c].lie["parcels"], real = lambda par: par[2].update(masked=net.rng.bytes(32)), L.p[c].deliver
        L.p[c].deliver = lambda name, number, msg: None if msg["what"] == "objected" else real(name=name, number=number, msg=msg)
        B = L.start()
        return not L.run(B) and B.get("open") == [2] and len(B["got"][2]) == B["n"][2]
    return play


def crossed(how, f):
    """An honest coordinator on links. The liar objects to party 2, toward which its item is false, or its key and then its answer. Party 2 complains, nobody is silent, and the liar is named."""
    def play(net):
        L, c = packed(net, f, False, True), 3 * f + 1
        L.p[c].lie.update(object=[2], parcels=lambda par: par[2].update(masked=net.rng.bytes(32)) if how == "key" else par[2]["item"].__setitem__(0, (par[2]["item"][0] + 1) % P))
        bend(L, c, answers=lambda b: dict(answers={l: dict(x, masked=net.rng.bytes(32)) for l, x in b["answers"].items()}))
        B = L.start()
        return not L.run(B) and B["fit"][2]["kind"] == "complaint" and not B.get("silent") and proved(L, B, c) and clean(L, B)
    return play


def skipped(step, how, f):
    """An honest coordinator of a block. The liar gives no answer to the headers or to the first reply, and signs its false terms on a history with no such message."""
    def play(net):
        L, c, taken = pipe(net, f, False), 3 * f + 1, []
        p = L.p[c]
        real = p.deliver

        def deliver(name, number, msg):
            run = p.blocks[name]["run"] if name in p.blocks else 0
            out = real(name=name, number=number, msg=msg)
            if msg["what"] == step and "old" not in p.blocks[name]:
                p.blocks[name].update(run=run, old=1)
                return dict(out, sig=net.rng.bytes(32)) if how == "signature" else None
            taken.append(msg)
            return p.seal(out["kind"], L.view(None, taken), out["request"], out["body"])
        p.deliver = deliver
        return unproved(*dead(net, None, f, 2, L=L), c)
    return play


def aside(step, f):
    """An honest coordinator of a block. A cheater outside the list refuses the headers or the first list, and answers all else. It is silent, and the block signs."""
    def play(net):
        L, c, once = pipe(net, f, False), 3 * f + 1, []
        real = L.p[c].deliver

        def deliver(name, number, msg):
            if msg["what"] == step and not once:
                return once.append(1)
            return real(name=name, number=number, msg=msg) or L.p[c].seal("empty", 0, 0, {})
        L.p[c].deliver = deliver
        B = L.open(0)
        return L.run(B, fine(L)) and B["silent"] == {c} and signs(L, B)
    return play


def second(net):
    """An honest coordinator among seven, and false items toward two honest parties. Each shows first on the proof of the other, and its leaf misses the sum. Both recover, nobody is silent, and the block signs."""
    L = pipe(net, 2, False)
    L.p[7].lie["items"], L.early = lambda it: [it[x].__setitem__(0, (it[x][0] + 5) % P) for x in (4, 5)], (4, 5)
    B = L.open(0)
    return L.run(B, fine(L)) and net.refused.count(("lead", "accept", "sum of a shown leaf")) == 2 and signs(L, B) and not B.get("silent")


def short(kind, how, f):
    """An honest coordinator, and a list of f + 1 honest parties and the cheaters. One signs its ends or its vote falsely inside a true answer, or gives no vote."""
    def play(net):
        L, c = world(kind)(net, f, False), 3 * f + 1
        who, real = fine(L)[:f + 1] + sorted(net.bad), L.p[c].deliver
        if how == "none":
            L.p[c].deliver = lambda name, number, msg: None if msg["what"] == "vote" else real(name=name, number=number, msg=msg)
        bend(L, c, **{how: lambda b: dict(b, sig=junk(net))})
        L.p[c].lie[1] = int(how != "ends")
        B = L.open(0, served=who) if kind == "pipe" else L.start(who)
        L.run(B)
        return hushed(L, B)
    return play


def header(kind, how, f):
    """An honest coordinator. A dealer signs its header falsely inside a true answer, or sends an item that misses its hash."""
    def play(net):
        L, c, v = world(kind)(net, f, False), 3 * f + 1, f + 2
        off = lambda x: [(x[0] + 1) % P] + x[1:]
        item = lambda b: dict(b, items=b["items"] | {v: off(b["items"][v])}) if kind == "pipe" else dict(b, parcels=b["parcels"] | {v: dict(b["parcels"][v], item=off(b["parcels"][v]["item"]))})
        bend(L, c, deal=item if how == "item" else lambda b: dict(b, sig=junk(net)))
        return hushed(L, begin(L))
    return play


def nameless(f, hide):
    """An honest coordinator. The liar signs the name falsely inside a true answer, so no honest party shows the leaves that they share. It may show its own dealing only."""
    def play(net):
        L, c = pipe(net, f, False), 3 * f + 1
        bend(L, c, name=lambda b: dict(sig=junk(net)), seed=lambda b: dict(b, leaves={x: y for x, y in b["leaves"].items() if not hide or x[0] == c and x[2] == "work"}))
        L, B = dead(net, None, f, L=L)
        return unproved(L, B, c) if hide else hushed(L, B)
    return play


def seedless(kind, f):
    """An honest coordinator. The liar leaves its seed out of its disclosure."""
    def play(net):
        L, c = world(kind)(net, f, False), 3 * f + 1
        bend(L, c, seed=lambda b: {k: x for k, x in b.items() if k != "seed"})
        return unproved(*dead(net, None, f, L=L), c)
    return play


def greeting(f):
    """An honest coordinator. A cheater signs its hello falsely."""
    def play(net):
        L = packed(net, f, False)
        bend(L, 3 * f + 1, hello=lambda b: dict(b, sig=junk(net)))
        return hushed(L, L.start())
    return play


def between(net, how, use):
    """An honest coordinator among seven. Party 6 lies in its terms, which read its channel to party 7. Both show a false leaf of this channel or leave it out, or only party 7 shows a false one."""
    L, x = pipe(net, 2, False), (6, 7, use)
    for j in (7,) if how == "one" else (6, 7):
        bend(L, j, seed=lambda b: dict(b, leaves={k: y for k, y in b["leaves"].items() if k != x} if how == "none" else b["leaves"] | {x: dict(b["leaves"][x], leaf=net.rng.bytes(32))}))
    return dead(net, None, 2, L=L, liar=6) + (6,)


def shielded(how, use): return lambda net: unproved(*between(net, how, use))
def unshielded(use): return lambda net: (lambda L, B, c: B["silent"] == {7} and proved(L, B, c) and clean(L, B))(*between(net, "one", use))


def showing(net, how):
    """An honest coordinator among seven. Dealer 7 gives party 4 a false item. Party 6 is the first to show its leaf, with a false path, with another item of the same sum, or with a false item that it kept quiet."""
    L = pipe(net, 2, False)
    L.early = (6,)
    L.p[7].lie["items"] = lambda it: [it[x].__setitem__(0, (it[x][0] + 5) % P) for x in ((4, 6) if how == "sum" else (4,))]
    seal = L.p[6].seal
    if how == "sum":
        L.p[6].seal = lambda k, view, request, body: seal("empty", view, request, {}) if k == "proof" else seal(k, view, request, body)
    B = L.open(0)
    bend(L, 6, shown=lambda b: dict(path=dict(b, path=b["path"][::-1]), item=dict(b, item=balanced(B, 7, b["item"])), sum=b)[how])
    return L, B, L.run(B, [1, 2, 3, 4, 5])


def stuck(how): return lambda net: (lambda L, B, ok: not ok and 7 in L.p[4].blocks[B["name"]]["core"].miss)(*showing(net, how))
def served(how): return lambda net: (lambda L, B, ok: ok and ("lead", "accept", how + " of a shown leaf") in net.refused and signs(L, B) and not hushed(L, B))(*showing(net, how))


def spared(f):
    """The terms of a liar on another request field are no answer, and the batch signs with another group."""
    def play(net):
        L, c = packed(net, f, False), 3 * f + 1
        seal = L.p[c].seal
        L.p[c].seal = lambda k, view, request, body: seal(k, view, H(request) if k == "terms" else request, body)
        L, B = dead(net, None, f, L=L)
        return B["silent"] == {c} and "seeds" not in B and signs(L, B)
    return play


def objecting(net, how, f):
    """An honest coordinator. The liar objects under fresh encapsulations (to party 2, or to another cheater), to nobody, to itself, or to party 2 with no valid signature."""
    L, c = packed(net, f, False, how not in ("fresh", "friend")), 3 * f + 1
    L.p[c].lie["object"], seal = dict(empty=[], itself=[c], friend=[c - 1]).get(how, [2]), L.p[c].seal
    if how == "unsigned":
        L.p[c].seal = lambda k, view, request, body: seal(k, view, request, dict(objections={2: net.rng.bytes(32)}) if k == "lack" else body)
    return L, c


def loose(how, f):
    """After its objection the liar sends false terms. The move works if they kill the batch and no cheater is proved false."""
    def play(net):
        L, c = objecting(net, how, f)
        L, B = dead(net, None, f, L=L)
        return net.bad <= set(B.get("seeds", ())) and not any(proved(L, B, x) for x in net.bad)
    return play


def passed_on(how, f): return lambda net: 2 in objecting(net, how, f)[0].start().get("silent", ())


def unlisted(f):
    """The liar objects to party 2, which is honest and not on the list."""
    def play(net):
        L, c = packed(net, f, False, True), 3 * f + 1
        L.p[c].lie["object"] = [2]
        return 2 in L.start([j for j in L.p if j != 2]).get("silent", ())
    return play


def barred(how, f):
    """An objection of another form is no answer, and the batch signs with another group."""
    def play(net):
        L, c = objecting(net, how, f)
        L, B = dead(net, None, f, L=L)
        return B["silent"] == {c} and "seeds" not in B and signs(L, B)
    return play


def no_input(L, B, case): case.update(dict(leaves={}) if isinstance(L, Hub) else dict(keys={}))
def no_change(L, B, case): pass
def other_kind(L, B, case): case["seed"] = B["got"][1][last(B, 1, "vote")]


def on_use(net):
    """Party 1 locks, lacks the approval and then has it. The others try to kill the batch."""
    L = packed(net)
    B = L.start()
    L.run(B)
    L.send(B, 1, dict(what="use", msg=b"m"))
    L.p[1].approved.add(b"m")
    L.send(B, 1, dict(what="use", msg=b"m"))
    L.kill(B)
    B["seeds"] |= {j: L.p[4].seal("seed", B["name"], 0, dict(seed=net.rng.bytes(32))) | dict(by=j) for j in L.p}
    return framed(L, L.case(B, 1, last(B, 1, "tags"))) or scan(L, 1, B["got"][1])


def leaf_lie(how, f=1):
    """The coordinator holds back the signature of the cheater on the name, and the cheater shows another leaf of its channel to party 1."""
    def play(net):
        L = pipe(net, f)
        c = 3 * f + 1
        B, g = L.open(0), [1] + list(range(f + 2, c + 1))
        L.all(B, dict(what="level", level=1, list=g))
        L.kill(B, hide=[c])
        core, case = L.p[c].blocks[B["name"]]["core"], L.case(B, 1, last(B, 1, "terms"))
        x = core.shown(c, 1, "pad")
        if how == "root":
            k, nm = net.rng.bytes(32), names(L.p[c], core.B, c, 1)
            x = dict(leaf=leaf(L.p[c], k, nm, "hub", 0, "pad"), path=tree(L.p[c], k, nm, "hub", 0))
            case["roots"] = {(c, 1, "pad"): H(x["path"])}
        case["leaves"][c, 1, "pad"] = dict(x, **dict(path={}, place=dict(leaf=core.lf(c, 1, "work")), root={}).get(how, {})) if how != "path" else dict(x, leaf=net.rng.bytes(32))
        return framed(L, case)
    return play


def balanced(B, i, item):
    """Another item with the same weighted sum."""
    g = coin("gamma", B["V0"], i, B["heads"][i]["hashes"])
    return [(item[0] + 1) % P] + item[1:-1] + [(item[-1] - g) % P]


def own_item(f):
    def play(net):
        L, B = dead(net, "pipe", f)
        i = next(i for i in B["dealers"] if i != 1 and B["items"][i, 1])
        case = L.case(B, 1, last(B, 1, "terms"))
        case["items"][i, 1] = balanced(B, i, B["items"][i, 1])
        return framed(L, case)
    return play


def on_victim(how, f=1):
    def play(net):
        c = 3 * f + 1
        L, B, v = victim(net, f, how == "kind", c - 1 if how == "sum" else None)
        case = L.case(B, v, last(B, v, "proof" if how == "kind" else "terms"))
        if how == "item":
            case["items"][c, c - 1] = balanced(B, c, B["items"][c, c - 1])
        if how == "count":
            case["leaves"] = {x: y for x, y in case["leaves"].items() if x[0] != c or x[2] != "work" or x[1] in [v] + list(range(1, f + 1))}
        return framed(L, case)
    return play


def hellos(net):
    L = packed(net)
    task = dict(digest=L.rec["digest"])
    return pair(L, 1, L.p[1].hello(task=task), L.p[1].hello(task=task))


def lives(net, what="life"):
    """An honest restart."""
    L = pipe(net)
    two = L.p[1], Process(net, net.disk[1])
    return pair(L, 1, *[x.announce() if what == "life" else x.send_channel(life=L.p[2].life, co="hub", range=0) for x in two])


def again(f):
    """Party 1 answers one round for two groups."""
    def play(net):
        L = packed(net, f)
        B = L.start()
        a = L.send(B, 1, dict(what="relay1", tags=L.tags(B["fit"], 1), group=list(range(1, 2 * f + 2))))
        return pair(L, 1, a, L.send(B, 1, dict(what="again", group=[1] + list(range(3, 2 * f + 3)))))
    return play


def views(kind):
    def play(net):
        L, B = dead(net, kind)
        t = [x for x in B["got"][1] if x["kind"] == "terms"]
        return pair(L, 1, t[0], t[1]) or scan(L, 1, B["got"][1] + dead(net, None, b=1, L=L)[1]["got"][1])
    return play


def twice(kind):
    def play(net):
        L, B = dead(net, kind)
        return pair(L, 1, B["got"][1][2], B["got"][1][2])
    return play


def forged(kind, rec=False):
    def play(net):
        L, B = dead(net, kind)
        m, sk = B["got"][1][last(B, 1, "terms")], L.p[4].sk
        R = dict(L.rec, vk=L.rec["vk"] | {1: L.rec["vk"][4]})
        make = lambda t: dict(m, body=dict(terms=t), sig=net.sign(sk, *line(L, R["digest"], m["kind"], m["view"], m["request"], dict(terms=t))))
        return pair(L, 1, make([1]), make([2]), rec=R) if rec else pair(L, 1, m, make([1]))
    return play


def repeat(kind):
    """The request for a vote comes again under its number."""
    def play(net):
        L, B = dead(net, kind)
        k = last(B, 1, "vote")
        n, m = B["taken"][1][k]
        return pair(L, 1, B["got"][1][k], L.p[1].deliver(name=B["name"], number=n, msg=m))
    return play


def skip(kind):
    """Numbers with gaps, and numbers that fall."""
    def play(net):
        L = world(kind)(net)
        B = begin(L)
        m = dict(what="vote")
        got = [L.send(B, 1, m, number=x) for x in (9, 7, 8)]
        return scan(L, 1, B["got"][1] + [x for x in got if x])
    return play


def replies(kind, how="calm"):
    """An honest coordinator, beside a cheater whose tag on a use is false."""
    def play(net):
        L = world(kind)(net, 1, False)
        B = begin(L)
        L.run(B)
        if how in ("relays", "restart"):
            [x.approved.add(b"m") for x in L.p.values()]
            got = {j: L.send(B, j, dict(what="use", msg=b"m")) for j in B["M"]}
            tags = L.tags(got, 2) | {4: b"x" * 32}
            L.send(B, 2, dict(what="relay3", tags={j: tags[j] for j in (1, 4)}))
            if how == "restart" and not L.restart(B):
                return False
            L.send(B, 2, dict(what="relay3", tags={3: tags[3]}))
        if how == "refused":
            L.p[2].approved.add(b"n")
            [L.send(B, 2, dict(what="use" if kind == "packed" else "echo", msg=x)) for x in (b"m", b"n")]
        if how == "two":
            L.run(begin(L, 1))
        return scan(L, 1, L.replies + B["got"][1])
    return play


def verdicts(how, f=1):
    def play(net):
        L, B = dead(net, "packed", f)
        c, v = 3 * f + 1, liars(L, 1)
        if how == "accused":
            v = [dict(L.p[x].replay(**L.case(B, c, [k for k, y in enumerate(B["got"][c]) if y["kind"] == "terms"][0])), accused=1) for x in (2,)] + v
        v += dict(signed=[dict(by=2, accused=1, sig=net.rng.bytes(32))], twice=v[:1]).get(how, [])
        return named_by(L, 1, v, **(dict(rec=dict(L.rec, f=0)) if how == "record" else {}))
    return play


def split(kind, f=1):
    """One answer holds the values of two attempts. All that party 2 has sent goes to the judge."""
    def play(net):
        L = world(kind)(net, f, False)
        B = begin(L)
        L.run(B, [1, 2] + list(range(f + 3, 3 * f + 2)) if f > 1 else [1, 2, 3])
        return scan(L, 2, B["heard"][2])
    return play


def masked(f, victims):
    """On links a dealer masks a false key toward honest members, beside an honest coordinator."""
    def play(net):
        L = packed(net, f, False, True)
        L.p[3 * f + 1].lie["parcels"] = lambda par: [par[v].update(masked=net.rng.bytes(32)) for v in victims]
        return set(victims) <= L.start().get("silent", set())
    return play


def own_tests(which, f=1):
    """An honest party complains of a false item, or sends a notice."""
    def play(net):
        L = packed(net, f)
        if which == "complaint":
            L.p[3 * f + 1].lie["parcels"] = lambda par: par[1]["item"].__setitem__(0, (par[1]["item"][0] + 1) % P)
        B = L.start()
        if which == "notice":
            L.send(B, 1, dict(what="relay1", tags={}, group=list(range(1, 2 * f + 2))))
        L.kill(B)
        return framed(L, L.case(B, 1, last(B, 1, which)))
    return play
