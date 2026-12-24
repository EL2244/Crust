"""Two options of majority Moulin, on messages.

Run:  python3 moulin_options_keys_inputs.py   (under a minute)

A short batch on linear forms, so that the rank of the view says whether the key shows. Hashes, tags and signatures are ideal, the key run is ideal but for one test, and no ML-DSA signature is made.
The key has f + 1 values. A play on the key counts as soon as one sum on a key shows, and the last lines say how much of the key each such play fixed.
Each row is played at f = 1 and f = 2, or at f = 2 alone where it needs two cheaters or two copied parties.
"""
import copy
import functools
import itertools
import sys

from _inputs_kit import controls
from _moulin_options_keys_lead import *

bad, seen, JUNK = [], [], bytes(range(32))


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def both(play, *a, fs=(1, 2)): return [lambda W, f=f: play(W, f, *a) for f in fs]


def falls(W, C, part="all"):
    """True if the view fixes any sum on a key. The sums on the f + 1 values of the key of C are noted under the name of the part that the move should reach, and judged at the end."""
    hit = bool(W.sums())
    seen.extend([(part, len(C["key"]), W.sums(C))] * hit)
    return hit


def alone(n, sums):
    """True if no two keys with values in [-4, 4] give the same sums."""
    return sum(all(sum(a * b for a, b in zip(w, d)) % PRIME == 0 for w in sums) for d in itertools.product(range(-8, 9), repeat=n)) == 1


def start(W, f, opts, N=0, low=True, **k): return W.committee(N or 2 * f + 1, 2 * f + 1, range(1, f + 1) if low else range((N or 2 * f + 1) - f + 1, (N or 2 * f + 1) + 1), opts.split(), **k)
def truth(L, k): return read({j: L.p[j].runs[L.chan[j]]["out"][k] for j in [j for j in L.W if j in L.C["good"]][:L.f + 1]})
def through(pts, js): return {j: read(pts, j) for j in js}


def garble(*pairs):
    def edit(common, private):
        for i, j in pairs:
            private[j]["tags"][i] = JUNK
            private[j]["sigs"].pop(i, None)
    return edit


def mint(L, i, j, x, phase=0):
    """The tag from i that j expects on x, if the adversary knows its key."""
    B = L.p[j].runs.get(L.chan[j])
    R = B and (B["ph"].get(phase) if phase else B)
    return L.net.tag(L.p[j].tkey(B, i, j), R["label"], i, j, R["th"], x) if R and L.p[j].tkey(B, i, j) in L.net.close() else JUNK


def signed(L, sk, t): return dict(lst=[(t[2], L.net.tuple(*t))], sig=L.net.sign(sk, "tuples", [(t[2], L.net.tuple(*t))]))
def asked(L, i, j, phase, rnd, **k): return next((g for p, r, g in L.call(i, "ask", phase=phase, rnd=rnd, to=j, **k) or ()), dict(lst=[], sig=JUNK))


def commit(W, f, how):
    """Honest v discloses, and the others pass the commit point all the same."""
    v, opts = 2 * f + 1, "keys tagkeys" if how in ("end", "earlier", "stay") else "sign"
    C = start(W, f, opts, false=v * (how == "listed"), weak=v * (how == "weak"))
    c, rest, old = C["bad"][0], C["good"][:-1], {}
    if not C["p"][c].store:
        return False
    sk = C["p"][c].store[C["name"]]["sk"]
    for i in rest * (how == "earlier"):
        Lead(W, C).open().upto("dealt").reply(edit=garble((v, i)))
    if how == "replay":
        E = Lead(W, C).open().upto("commit")
        old = {i: asked(E, v, i, 0, 5) | dict(th=E.B["th"]) for i in rest}
    L = Lead(W, C).open().upto("dealt")
    for i in rest * (how == "stay"):
        common, private = L.form()
        garble((v, i))(common, private)
        L.hand(i, 0, common, private)
    L.upto("check")
    if how == "wait":
        L.reply(edit=garble((c, v))).end([v])
        L.take(0, {v: L.call(v, "forward", phase=0, sender=c, **signed(L, sk, L.tuples[0, 4, c, v]))}).reply()
        return falls(W, C)
    L.reply(to=C["all"][:-1])
    t = lambda i, a=v: ("commit", a, i, L.B["th"], None)
    got = {i: dict(listed=lambda: signed(L, W.evil[0], t(i)), message=lambda: signed(L, W.evil[0], t(i)) | dict(vk=W.evil[1]), weak=lambda: signed(L, ZERO, t(i)), signer=lambda: signed(L, sk, t(i)) | dict(signer=c),
                   tuple=lambda: asked(L, v, i, 0, 5, tuple=t(i)), replay=lambda: old[i]).get(how, lambda: signed(L, sk, t(i, c)))() for i in rest}
    L.end([v])

    def edit(common, private):
        for i in rest:
            private[i]["tags"][v] = mint(L, v, i, None)
            private[i]["tags"][c] = JUNK if how == "two" else private[i]["tags"].get(c)
    L.reply(edit=edit, to=C["all"][:-1])
    [L.call(i, "forward", phase=0, sender=c if how == "two" else v, **got[i]) for i in rest]
    return falls(W, C)


def copies(W, f, how):
    """Under the sealed layer, copies of v open roots while the first process goes on: one for each honest peer, or for the first one where the copy takes another task."""
    C = start(W, f, "layer keys tagkeys" if how == "setting" else "layer keys sign")
    v, E = C["good"][0], Lead(W, C).open() if how == "earlier" else None
    L = Lead(W, C, opts={"layer", "keys", "tagkeys"} if how == "options" else None).invite().listed()
    if how == "task":
        L.p[v].copy(L.chan[v], b"other")
    L.task(C["all"])
    if v not in L.last[0]:
        return False

    def edit(common, private, j):
        x = E.last[0][j]["hashes"][v] if E else JUNK
        private[v]["hashes"][j], private[v]["tags"][j] = x, E.last[0][j]["tags"][v] if E else mint(L, j, v, x)
    if how == "task":
        L.call(v, "task", b"other", task=L.t | dict(K=1))
        B, (common, private) = L.p[v].runs[b"other"], L.form()
        for c in C["bad"]:
            private[v]["hashes"][c] = H("rk", B["rk"][c])
            private[v]["tags"][c] = W.tag(B["keys"][c], "deal", c, v, B["th"], private[v]["hashes"][c])
        L.hand(v, 0, common, private, b"other")
    for j in C["good"][1:] * (how != "task"):
        L.side(v, garble((j, v)))
        L.side(v, functools.partial(edit, j=j))
    L.upto("entry")
    return falls(W, C, "root" if how == "task" else "all")


def retask(W, f, new):
    """After a true invitation the task names other options. Copies of v open roots under tag keys, or disclose with no layer."""
    C = start(W, f, "layer keys sign")
    v = C["good"][0]
    L = Lead(W, C).invite().listed().task(C["all"], opts=set(new.split()))
    if v not in L.last[0]:
        return False

    def edit(common, private, j): private[v]["hashes"][j], private[v]["tags"][j] = JUNK, mint(L, j, v, JUNK)
    for j in C["good"][1:] * ("layer" in new):
        L.side(v, garble((j, v)))
        L.side(v, functools.partial(edit, j=j))
    if "layer" not in new:
        L.p[v].copy(L.chan[v], b"copy")
        L.call(v, "end", b"copy")
    L.upto("entry")
    return falls(W, C)


def shared(W, f):
    """Copies of parties 3 and 4 take a second task on the same list, beside another good party, and all of it disclose. A second list swaps the good parties."""
    C = start(W, f, "layer keys", 6)
    for good, other in ((5, 6), (6, 5)):
        A = Lead(W, C).invite().listed()
        B = copy.copy(A)
        B.chan, B.raw, B.last, B.hist, B.tuples, B.tags = {j: A.chan[j] + b"+" * (j != other) for j in C["all"]}, {}, {}, {}, {}, {}
        [A.p[j].copy(A.chan[j], B.chan[j]) for j in (1, 2, 3, 4)]
        B.task([1, 2, 3, 4, other]).end()
        A.task([1, 2, 3, 4, good]).upto("entry")
    return falls(W, C)


def again(W, f, how):
    """v comes to the run keys of a batch that commits, and discloses them."""
    C = start(W, f, "keys")
    L, v = Lead(W, C).open(), C["good"][0]
    if how == "task":
        L.call(v, "task", task=L.t, second=b"second"), L.call(v, "end", b"second")
    L.upto("entry")
    if how == "list":
        Lead(W, C).invite().listed(L.lst).task(L.S, to=[v]).end([v])
    return falls(W, C)


def ghosts(W, f, how):
    """The adversary plays all peers of party 1, on keys of another committee or on empty keys."""
    Y = start(W, f, "keys tagkeys", 3 * f + 1 if how == "cross" else 0, low=False)
    S, fake = Y["all"][:2 * f + 1], lambda j: dict(dsc=Y["dsc"], j=j, kh=Y["kh"], s=[0] * (f + 1), pair=dict.fromkeys(Y["all"], ZERO), sk=ZERO)
    if how == "cross":
        L = Lead(W, W.committee(4 * f + 1, 4 * f + 1, S[1:], ["keys", "tagkeys"], {1: Y["p"][1]}))
        for j in S[1:]:
            L.p[j].store[Y["name"]], L.p[j].setting[H(Y["dsc"])] = fake(j), Y["opts"]
        L.invite(S).listed().f = f
        L.task(S, dsc=H(Y["dsc"]), name=Y["name"], kh=Y["kh"])
    else:
        L = Lead(W, Y)
        for j in Y["good"][1:]:
            L.p[j] = p = Signer(W, j, True)
            p.store[Y["name"]], p.setting[H(Y["dsc"])], p.fake = fake(j), Y["opts"], set(S)
            [L.p[c].fake.add(j) for c in Y["bad"]]
        L.invite().listed({j: n for j, n in L.lst.items() if j == 1 or j in Y["bad"]})
        [L.call(j, "listed", lst=L.lst) for j in Y["good"][1:]]
        L.task(S)
    L.upto("entry")
    return falls(W, Y)


def steered(W, f, how):
    """Honest i takes a false value of w in a phase."""
    C = start(W, f, "keys tagkeys" if how == "direction" else "sign")
    L, (i, k), c = Lead(W, C).open().upto(None), C["good"][:2], 1
    true, phase = truth(L, f + 3), L.request(0)
    L.reply(phase, garble((i, k)) if how == "direction" else garble())
    was = {j: m["body"] for j, m in L.last[phase].items() if "body" in m}
    moved = c if how != "entry" else k
    pts = {j: was[j][0] for j in C["good"] if j != k} | {moved: was[moved][0] + 1}
    new = {c: pts[c]} if how == "fit" else through(pts, C["bad"] + [k])

    def edit(common, private):
        common["list"] = dict(sorted((common["list"] | {j: [x] for j, x in new.items()}).items()))
        private[i]["tags"] |= {j: mint(L, j, i, [x], phase) if how != "fit" else JUNK for j, x in new.items()}
    th = L.ph[phase]["th"]
    L.reply(phase, edit, [i])
    if how == "fit":
        L.call(i, "forward", phase=phase, sender=c, **signed(L, L.p[c].store[C["name"]]["sk"], ("w", c, i, th, [new[c]])))
    if how == "entry":
        L.call(i, "forward", phase=phase, sender=k, entry=was[k], **asked(L, k, i, phase, 2))
    R = L.p[i].runs.get(L.chan[i], dict(ph={}))["ph"].get(phase, {})
    return "w" in R and R["w"] != true


def long(W, f):
    """Each honest party is handed a share that its sender tagged for a cheater, and all open a false vector."""
    C = start(W, f, "sign")
    L, G = Lead(W, C).open().upto("long"), C["good"]
    true, sent, nxt = [C["key"][k] - truth(L, k) for k in range(f + 1)], {j: m["body"] for j, m in L.last[0].items()}, lambda i: G[(G.index(i) + 1) % len(G)]

    def first(common, private):
        for i in G:
            x = through({j: Q(sent[j], 1 if j == nxt(i) else i) for j in G}, C["bad"] + [nxt(i)])
            private[i]["shares"] |= x
            private[i]["tags"] |= {j: mint(L, j, i, y) for j, y in x.items()}

    def second(common, private):
        x = through({j: common["list"][j] for j in G}, C["bad"])
        common["list"] |= x
        [private[i]["tags"].update({j: mint(L, j, i, y) for j, y in x.items()}) for i in G]
    L.reply(edit=first)
    sigs = {i: asked(L, nxt(i), 1, 0, 6) for i in G}
    L.take(0, {i: L.call(i, "forward", phase=0, sender=nxt(i), **sigs[i]) for i in G})
    if not all("tags" in L.last[0].get(i, ()) for i in G):
        return False
    L.reply(edit=second)
    return all(L.p[i].runs[L.chan[i]].get("opened key", true) != true for i in G)


def builds(W, f):
    """One honest party picks another challenge, and responses leave on both."""
    C = start(W, f, "sign")
    L, k = Lead(W, C).open().upto(None), C["good"][-1]
    L.p[k].build = 1
    phase = L.request(0)
    L.upto("pick", phase).reply(phase, lambda common, private: private[k]["tags"].update({c: mint(L, c, k, None, phase) for c in C["bad"]}))
    label = {j: L.p[j].runs[L.chan[j]]["ph"][phase]["label"] for j in C["good"]}
    sigs = {(i, j): asked(L, i, j, phase, 3) for i in C["good"] for j in C["good"] if (i == k) != (j == k)}
    [L.call(j, "forward", phase=phase, sender=i, label=label[i], **g) for (i, j), g in sigs.items()]
    return falls(W, C, "response")


def goes_on(W, f):
    """v takes the same reply again after an opening."""
    C = start(W, f, "keys")
    v = C["good"][0]
    C["p"][1].lie = dict(deal=lambda m: m | dict(hashes=m["hashes"] | {v: JUNK}))
    L = Lead(W, C).open()
    L.hand(v, 0, *L.form())
    L.upto("entry")
    return falls(W, C)


def stale(W, f):
    """v waits, takes true replies all the same, and the cheater's signature for the old wait takes it past the commit point while honest u discloses."""
    C = start(W, f, "sign")
    v, u = C["good"][0], C["good"][-1]
    L = Lead(W, C).open().upto("dealt")
    common, private = L.form()
    garble((1, v))(common, private)
    L.hand(v, 0, common, private)
    L.upto("check").reply(to=C["all"][:-1]).end([u])
    L.call(v, "forward", phase=0, sender=1, **signed(L, C["p"][1].store[C["name"]]["sk"], ("commit", 1, v, L.B["th"], None)))
    return falls(W, C)


def beside(W, f, opts, lie, wins, N=0, low=True, helper=False, two=None, K=2, miss=()):
    """An honest coordinator beside cheaters. v is the least honest party, and h the last party of the set."""
    C = start(W, f, opts, N or 3 * f + 1, low)
    v, h = C["good"][0], 2 * f + 1 + helper
    C["p"][C["bad"][0 if low else -1]].lie = lie(v, h)
    if two:
        C["p"][2].lie = two(v, h)
    L = Lead(W, C, K).open(h, 2 * f + 1).run(min(K, 1 + len(miss)), miss)
    good = set(C["good"])
    return dict(ignored=L.delays == 1 and not L.named and L.silent == {1}, pair=L.pairs == {(1, v)} and not L.named, named=L.named & good, silent=L.silent & good, free=L.failed and not L.named, twice=L.delays > len(L.known()) and not L.named,
                caught=L.named == set(C["bad"][:1 + bool(two)] if low else C["bad"][-1:]) and not L.silent & good, signs=not (L.failed or L.named or L.silent or L.pairs) and len(L.z) == 1 and L.z[0][2] == truth(L, f + 1 + L.z[0][0]) + L.z[0][1] * C["key"][0] and not falls(W, C))[wins]


def pooled(W, f):
    """Cheaters in two committees each name the honest party at one index."""
    memory = {}
    for low in (True, False):
        C = start(W, f, "sign", low=low)
        for c in C["bad"]:
            C["p"][c].lie = dict(complain=dict(dealt=[f + 1]))
        L = Lead(W, C, memory=memory).open().run()
    return f + 1 in L.named


def behind(W, f):
    """The hashes of honest v come late, and a cheater opens the false root that it hashed."""
    C = start(W, f, "keys")
    v = C["good"][0]
    C["p"][1].lie = root(v, 0)
    return v in Lead(W, C).open(late=[v]).run().named


def zeros(W, f):
    """A cheater lists the key of the seed of zeros, and gives v a false tag in two batches."""
    C, memory = start(W, f, "sign", weak=1), {}
    v = C["good"][0]
    C["p"][1].lie = dict(tags=dict(dealt=[v]))
    return any(v in Lead(W, C, memory=memory).open().run().named for _ in range(2))


def late(W, f):
    """A complaint is served while the next message of its sender is on the way."""
    C = start(W, f, "sign")
    L, v = Lead(W, C).open().upto("dealt"), C["good"][0]
    C["p"][1].lie = names("dealt")(v, 0)
    L.reply(hold=[v]).serve(1, L.last[0][1])
    return v in L.named


def early(W, f):
    """A cheater answers with a false signature for its next message, which is on the way. An honest coordinator names it alone once the message has come."""
    C = start(W, f, "sign", 3 * f + 1)
    v, p = C["good"][0], C["p"][1]
    p.lie = dict(tags=dict(dealt=[v], check=[v]), later=JUNK)
    L = Lead(W, C).open().upto("dealt")
    p.runs[L.chan[1]]["partners"].add(v)
    L.reply(hold=[1]).serve(v, L.last[0][v])
    return not L.failed and L.take(0, L.flying).run().named == {1} and not L.silent and L.delays == 1


def absent(W, f):
    """A key of the adversary stands at line T = 2f + 2, which deals nothing. Its party refuses, and the response opens with one approval too few."""
    T = v = 2 * f + 2
    C = W.committee(T, T, range(1, f + 1), ["sign"], false=v)
    L, R = Lead(W, C), C["all"][:-1]
    L.S, L.D, L.W, L.t = C["all"], R, C["all"], L.head | dict(S=C["all"], W=T, K=2, pairs=[(i, v) for i in R])
    got = {j: L.call(j, "task", task=L.t) for j in C["all"]}
    if not all(got[j] for j in R):
        return False
    lst = {j: got[j]["nonce"] for j in R} | {v: JUNK}
    L.B = dict(th=W.rid(L.t, None, lst), rnd=2)
    L.take(0, {j: L.call(j, "reply", phase=0, common=dict(nonces=lst), private={}) for j in R})

    def play(phase, upto):
        while L.due(phase) != upto:
            at, due, was = L.at(phase), L.due(phase), {j: L.last[phase][j]["body"] for j in R[:f + 1]}
            m = dict(body={}, hashes=dict.fromkeys(R, JUNK)) if due == "deal" else dict(body=read(was, v) if due == "entry" else was[1] and [read({j: b[k] for j, b in was.items()}, v) for k in range(len(was[1]))])
            x = [(l, W.tuple(at["label"] if due == "pick" else due, v, l, at["th"], Q(m["body"], l) if due == "long" else m["body"])) for l in tagged(due, v, L.S, R, L.opts)]
            L.take(phase, {v: m | dict(tags={l: JUNK for l, _ in x}, sig=(x, W.sign(W.evil[0], "tuples", x)))}).reply(phase, to=R)
    play(0, None)
    phase = L.request(0, to=R)
    play(phase, "z")
    return not got[v] and value({j: L.last[phase][j]["body"] for j in R}, 0, f) == read({j: L.p[j].runs[L.chan[j]]["out"][f + 1] for j in C["good"][:f + 1]}) + L.ph[phase]["label"][1] * C["key"][0]


def replaced(W, f):
    """The store of honest v holds another seed than the one that gave its listed key."""
    C = start(W, f, "sign")
    v = C["good"][0]
    C["p"][v].store[C["name"]]["sk"], C["p"][1].lie = W.pair("sig")[0], names("dealt")(v, 0)
    return v in Lead(W, C).open().run().named


def clean(N, T, opts, helper):
    def run(W):
        C = W.committee(N, T, range(N - (T - 1) // 2 + 1, N + 1), opts.split())
        L = Lead(W, C).open(T + helper, T).run(2)
        return not (L.named or L.silent or L.pairs or falls(W, C)) and len(L.z) == 2 and all(z == truth(L, L.f + 1 + a) + c * C["key"][0] for a, c, z in L.z)
    return run


hashes = lambda v, h: dict(deal=lambda m: m | dict(hashes=m["hashes"] | {v: JUNK} if v in m["hashes"] else m["hashes"]))
shift = lambda m: m | dict(term=m["term"] + 1)
root, names = lambda v, h: dict(root={v: JUNK}, open=[v]), lambda due: lambda v, h: dict(complain={due: [v]})
opener = lambda v, h: hashes(v, h) | dict(complain=dict(deal=[v]))
RETASK = both(retask, "layer keys tagkeys") + both(retask, "keys")
ROWS = (("no tag keys under the layer", "no tag keys beside the sealed layer: the key, by copies of one party", both(copies, "setting")),
        ("options equal the setting", "the options equal the setting: the same", both(copies, "options")),
        ("own key in the key run", "the own identity key in the key run: a response with one approval too few", both(absent)),
        ("own key in a batch", "the same test in a batch: an honest party whose seed was replaced is named", both(replaced)),
        ("own key in the key run, own key in a batch", "both tests: the key", both(commit, "listed")),
        ("keys from the description", "keys from the description: the key", both(commit, "message")),
        ("no weak key", "no signature under the key of a seed of zeros: the key", both(commit, "weak")),
        ("own nonce", "the own nonce in the list: the key", both(again, "list")), ("one task", "one task for each nonce: the key", both(again, "task")),
        ("task repeats the invitation, share loaded at the invitation", "the task repeats the invitation, and the share is loaded at the invitation: the key, beside a second committee", both(ghosts, "cross")),
        ("task repeats the invitation, options equal the setting", "the options equal the setting, and the task repeats the invitation: the key, by copies of one party", RETASK),
        ("sets in the list", "the set lies in the list, with empty keys where one is missing: the key", both(ghosts, "empty")),
        ("list in rid", "the list in rid: the key, by copies of one party", both(copies, "earlier")),
        ("tags before hashes", "tags before hashes: the same", both(copies, "bare")), ("th in the tag on a run key", "the own th in this tag: the same", both(copies, "task")),
        ("run keys from rid", "run keys from rid: the key, by copies of two parties", both(shared, fs=(2,))), ("no root on End", "no root on End: the same", both(shared, fs=(2,))),
        ("no tag key on End", "no tag key on End: the key", both(commit, "end")), ("tag keys from the pairwise key", "tag keys from the pairwise key, against tag keys from the run key: the key", both(commit, "end")),
        ("h in tag keys", "h in tag keys: the key", both(commit, "earlier")), ("a complaint drops the batch", "a complaint with a tag key drops the batch: the key", both(commit, "stay")),
        ("one direction", "one direction: an honest party takes a false value", both(steered, "direction")),
        ("roots compared", "hashes of roots are compared: an honest party is named", both(beside, "keys", root, "named")),
        ("no pair in the sets", "no pair in the sets: the same", both(beside, "keys", root, "named")),
        ("tag keys compared", "hashes of tag keys are compared: the same", both(beside, "keys tagkeys", lambda v, h: dict(tkey={(v, 1): JUNK}, complain=dict(dealt=[v])), "named")),
        ("root meets its hash", "a root meets its hash: the same", both(beside, "keys", lambda v, h: dict(open=[v], shown=JUNK), "named")),
        ("toward anyone", "an opening toward anyone: the same", both(beside, "keys", hashes, "named", 0, True, False, hashes, fs=(2,))),
        ("tag key meets its hash", "a tag key meets its hash: the same", both(beside, "keys tagkeys", lambda v, h: dict(complain=dict(dealt=[v]), shown=JUNK), "named")),
        ("a tag was handed", "such a tag was handed: the same", [lambda W, f=f: beside(W, f, "keys tagkeys", names("dealt"), "named", 2 * f + 2, False, True) for f in (1, 2)]),
        ("each tag under the tag key", "each tag lies under the tag key: the same", both(beside, "keys tagkeys", names("deal"), "named") + both(beside, "keys tagkeys", names("long"), "named")),
        ("hashes in time", "the hashes of step 2 came in time: the same", both(behind)),
        ("opener with no cause", "an opener with no cause is named: a batch fails and nobody is named", both(beside, "keys", lambda v, h: dict(open=[v]), "free")),
        ("run keys compared", "hashes of run keys are compared: the same", both(beside, "keys", lambda v, h: dict(rk={2: JUNK}), "free", fs=(2,))),
        ("an end must open", "an end must open or complain: the same", both(beside, "keys", lambda v, h: dict(rk={2: JUNK}), "free", fs=(2,))),
        ("waits", "a party that complains waits: the key", both(commit, "none")), ("each failed tag", "it names each sender: the key", both(commit, "two")),
        ("each named sender", "each named sender must pass: the key", both(commit, "two")), ("key of the named sender", "under the key of this sender: the key", both(commit, "signer")),
        ("own th", "the own th: the key", both(commit, "replay")), ("signs its log only", "a party signs its log only: the key", both(commit, "tuple")),
        ("End ends the wait", "End ends the wait: the key", both(commit, "wait")), ("no reply in a wait", "no reply in a wait: the key", both(stale)),
        ("own label", "the own label: the key, beside a build that picks another challenge", both(builds)),
        ("receiver in the tuple, own place in the list", "the receiver in the tuple, and the own place in the list: all honest parties open a false vector", both(long)),
        ("entry of the kept reply", "the entry of the kept reply: an honest party takes a false value", both(steered, "entry")),
        ("tests after the wait", "the tests after the wait: the same", both(steered, "fit")),
        ("later tuples", "later tuples are signed too: an honest party is named", both(beside, "sign", names("dealt"), "named")),
        ("pairs by committee", "pairs by committee: the same", both(pooled)),
        ("message has come whole", "the message has come whole, and has opened: the same", both(late) + both(beside, "layer sign", names("dealt"), "named")),
        ("replay skips complaints", "the replay skips complaints: the same", both(beside, "keys sign", lambda v, h: dict(tags=dict(deal=[v]), dealt=shift), "named")),
        ("no weak key at the coordinator", "the coordinator makes the test on weak keys: the same", both(zeros)),
        ("th in the log", "the log keeps th after the last message, for the stream of an answer: the same", both(beside, "layer sign", lambda v, h: dict(complain=dict(commit=[h])), "named", 0, True, True)),
        ("whole log", "the log holds all tags: an honest party counts as silent", both(beside, "sign", names("dealt"), "silent")),
        ("log outlasts the last message", "the log outlasts the last message, at a helper and after the last attempt, with and without a response: the same",
         both(beside, "sign", lambda v, h: dict(complain=dict(commit=[h])), "silent", 0, True, True) + both(beside, "sign", names("pick"), "silent", 0, True, False, None, 1)
         + both(beside, "sign", names("pick"), "silent", 0, True, False, None, 1, (0,))),
        ("answers in a wait", "a party that waits answers requests: the same", both(beside, "sign", lambda v, h: dict(tags=dict(dealt=[v]), complain=dict(dealt=[v])), "silent")),
        ("a due tag", "a complaint names a tag that was due: the same", [lambda W, f=f: beside(W, f, "sign", names("dealt"), "silent", 2 * f + 2, False, True) for f in (1, 2)]),
        ("round of the complaint", "the round of a complaint is formed: the same, for a helper whose log has ended",
         both(beside, "sign", lambda v, h: dict(complain=dict(start=[h]), stale=dict(start=dict(phase=0, rnd=5))), "silent", 0, True, True)),
        ("signature tested", "a signature is tested before it is handed on: the same", both(beside, "sign", lambda v, h: dict(tags=dict(dealt=[v]), sig=JUNK), "silent")),
        ("silence goes to the sender", "silence goes to the sender: the same", both(beside, "sign", lambda v, h: dict(tags=dict(dealt=[v]), mute=1), "silent")),
        ("no silence after an opening", "a sender that has opened is not silent: the same", both(beside, "keys sign", opener, "silent") + both(beside, "layer keys sign", opener, "silent")),
        ("no phase during a complaint", "no phase before the deadline of a last reply, of the batch and of a phase: the same",
         both(beside, "sign", lambda v, h: dict(tags=dict(entry=[v])), "silent") + both(beside, "sign", lambda v, h: dict(tags=dict(pick=[v])), "silent", 0, True, False, None, 2, (0,))),
        ("no signature handed", "no complaint where a signature was handed: two delays on one pair", both(beside, "sign", lambda v, h: dict(complain=dict(dealt=[v], commit=[v])), "twice")),
        ("round of the complaint", "the round of a complaint is formed: the same", both(beside, "sign", lambda v, h: dict(complain=dict(commit=[v], entry=[v]), stale=dict(entry=dict(rnd=3))), "twice")),
        ("a partner signs", "a partner signs each message: the same", both(beside, "sign", lambda v, h: dict(tags=dict(dealt=[v], commit=[v]), bare=1), "twice")))
IDLE = (("an opening drops the batch", "the drop at an opening", both(goes_on)),
        ("task repeats the invitation", "the test of the task against the invitation alone", both(ghosts, "cross") + RETASK), ("share loaded at the invitation", "the load at the invitation alone", both(ghosts, "cross")),
        ("receiver in the tuple", "the receiver in the tuple alone", both(long)), ("own place in the list", "the own place in the list alone", both(long)),
        ("no phase in a wait", "the refusal of a phase while another waits", both(beside, "sign", lambda v, h: dict(tags=dict(pick=[v])), "named", 0, True, False, None, 2, (0,))))
FORMS = ("", "keys", "sign", "keys sign", "keys tagkeys", "layer", "layer keys", "layer sign", "layer keys sign")
HONEST = [clean(N, T, o, h) for N, T in ((4, 3), (7, 5)) for o in FORMS for h in (0, 1)]
HONEST += [p for o in ("sign", "keys sign", "layer keys sign") for due in ("dealt", "commit", "long", "entry", "w") for p in both(beside, o, lambda v, h, due=due: dict(tags={due: [v]}), "signs")]
HONEST += [p for o in ("keys", "layer keys sign") for p in both(beside, o, root, "signs") + both(beside, o, hashes, "caught") + both(beside, o, lambda v, h: dict(dealt=shift), "caught")]
HONEST += both(beside, "sign", lambda v, h: dict(tags=dict(dealt=[v]), complain=dict(dealt=[v])), "signs") + both(beside, "sign", names("pick"), "signs", 0, True, False, None, 1)
HONEST += both(beside, "sign", lambda v, h: dict(tags=dict(dealt=[v]), complain=dict(long=[v])), "caught")
HONEST += both(beside, "sign", lambda v, h: dict(complain=dict(dealt=[v], entry=[v])), "ignored")
HONEST += both(beside, "sign", lambda v, h: dict(tags=dict(pick=[v])), "signs", 0, True, False, None, 2, (0,)) + both(beside, "layer sign", lambda v, h: dict(complain=dict(commit=[h])), "signs", 0, True, True)
HONEST += both(beside, "keys", lambda v, h: hashes(v, h) | dict(tags=dict(deal=[v]), complain=dict(deal=[v])), "pair")
HONEST += both(beside, "keys tagkeys", lambda v, h: dict(tags=dict(check=[v])), "caught") + both(beside, "keys tagkeys", names("w"), "caught")
HONEST += both(beside, "layer sign", names("dealt"), "signs") + both(beside, "layer sign", lambda v, h: dict(tags=dict(dealt=[v]), complain=dict(dealt=[v + 1])), "signs", fs=(2,)) + both(early)
HONEST += both(beside, "keys sign", opener, "caught") + both(beside, "layer keys sign", opener, "caught") + both(beside, "keys sign", lambda v, h: hashes(v, h) | dict(tags=dict(deal=[v + 1]), mute=1), "caught")

controls(check, ROWS, IDLE, HONEST, World)
for part, text, want in (("all", "a disclosure, all roots of one party, one root on each of two lists or a share that opens fix all values of the key", lambda n, w: len(w) == n),
                         ("root", "one root, from a copy on another task, fixes two sums on the f + 1 values, which leave one key with values in [-4, 4] (at f = 2 the honest dealer that is left has index 5)", lambda n, w: len(w) == 2 and alone(n, w)),
                         ("response", "responses on two challenges fix the one value that a response reads", lambda n, w: w == [[1] + [0] * (n - 1)])):
    got = [want(n, w) for p, n, w in seen if p == part]
    check("%s: %d of %d plays" % (text, sum(got), len(got)), got and all(got))
check("control: the two sums that leave the dealer of index 2 fit several such keys", not alone(3, [[-2, 1, 0], [-4, 0, 1]]) and alone(3, [[-5, 1, 0], [-25, 0, 1]]))
sys.exit(bool(bad))
