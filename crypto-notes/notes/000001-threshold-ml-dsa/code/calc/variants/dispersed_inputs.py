"""A toy of proofs/generic-dispersed.md whose parties take messages and make the tests of its Tables A, B and D, with further plays on variants and on resharing.

Run:  python3 dispersed_inputs.py

Honest runs sign for a stock ML-DSA-65 verifier. Each play is a move of a lying coordinator beside the cheaters. It must fail under all
rules and work with the rule of its row dropped. The encryption is ideal and has dimension four.
"""
import sys
from functools import partial as at_
from itertools import permutations

from _dispersed_plays import *
from _inputs_kit import controls

failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def top(c, points):
    """The divided difference of the points {node: vector}."""
    return [sum(y[t] * pow(prod(a - b for b in points if b != a), -1, c.P) for a, y in points.items()) % c.P for t in range(DIM)]


def pooled(c, who): return top(c, {c.at(i): c.rec(i)["shares"][0] for i in who}) == c.k
def no_approval(c, M=M1, S=None, T=None, **more): return c.ok and c.signs(M, c.out(M, c.good[:low(c.v) + 1], 1, S, **more), c.own(M, S), T)
def rows(c, i, M=M1, **more): return [w[0] + [u] for y in [c.ask(i, M, **more)] if y for w, u in zip(c.vecs(M)[:DIM], c.lift(y, b=more.get("fmt", {}).get("b")).values())]
def bare(c, **more): return c.ok and c.exact(c.good[0], rows(c, c.good[0], **more) or [[0] * 5])      # answers with no noise
def leaks(c, out): return bool(out) and keys(out[:32])[0] == c.pub["pk"]


# ---- Table A ----
def other_list(net):
    """The coordinator names the receivers of the one deal. The two cheaters read all parts on their links and send the hashes back."""
    c, seen = Com(net, deal=False), {}
    for i in c.C:
        c.p[i].take = lambda tag, origin, i=i, **m: seen.update({node(c.want, m["index"]): m["shares"][0]}) or H(c.p[i].link, "stored", m["name"], m)
    pub, c.P = c.dealer.hand(to=tuple(c.p[1 + t % 2].id for t in c.p)), c.want["P"]
    return pub and User(net, c.want).adopt(pub=pub, word=c.dealer.word) and len(seen) > 2 and top(c, dict(list(seen.items())[:3])) == net.true[net.name(pub)]


def asked_again(net, how):
    """The dealer is asked again, after its word or after a deal that only the cheaters got. It works if both deals have a word, or the key with a word stalls."""
    c = Com(net, deal=False)
    for i in c.good if how == "lost" else ():
        c.p[i].take = lambda **m: None
    one = c.dealer.hand()
    [p.__dict__.pop("take", None) for p in c.p.values()], [c.p[i].used.clear() for i in c.C]
    two = c.dealer.hand()
    return one and two or c.up(one or two) and not c.run(M1, c.good[:3], c.good[:3])


def false_deal(net, how):
    """After the dealer's word, a stranger sends party 3 a deal under the name of the key: a whole one with values of its own, or pair keys only."""
    c = Com(net, 5, 2, 3, runs=True, gs=(1, 2))
    head = {x: c.rec(1)[x] for x in ("name", "tr", "digest")} | dict(index=3, pairs={i: b"known" for i in c.p if i != 3}, tag=b"")
    if how == "whole":
        c.p[3].take(**head, K=b"known", shares={0: [1] * DIM}), c.yes(c.p, M1)
        return 3 in seek(c)[1]
    c.p[3].take(**head)
    D = c.desc((3, 4, 5))
    sent = c.p[3].deal(D=D)
    got = {c.at(i): c.read(D, 3, i, 1, sent[i, c.at(i)][1], key=b"known") for i in (1, 2, 4, 5)}
    return None not in got.values() and opened_version(c, D, 3, 1, got)


def crossed(net):
    """One dealer serves party 3 under two numbers. The network brings the deal of the first while party 3 takes the second key, whose values are sound and differ in the prime P only."""
    c = Com(net, 5, 2, 3, deal=False)
    v, take = c.want | dict(P=below(c.want["P"]), origin=c.want["origin"][:2] + (1,)), c.p[3].take
    tests(c.p[3], v)
    c.p[3].others[v["origin"]] = v, c.p[3].link
    c.p[3].take = lambda **m: take(**m | dict(origin=v["origin"]))
    return c.up(c.dealer.hand()) and not c.yes(c.p, M1) and 3 in seek(c)[1]


def two_numbers(net):
    """One dealer serves the list under two numbers. The network brings the first deal again while party 3 takes the second key, which has T = 2."""
    c, seen = Com(net, 7, 2, 5, deal=False), {}
    take = c.p[3].take
    c.p[3].take = lambda **m: seen.update(m) or take(**m)
    c.up(c.dealer.hand())
    v = values(c.v["list"], 1, 2, P=c.P, W={1: 4}, origin=c.v["origin"][:2] + (1,))
    c.p[3].others[v["origin"]], pub, tokens = (v, c.p[3].link), c.pub | dict(values=v), c.own(M1)
    take(**seen | dict(origin=v["origin"])), c.p[3].load(name=net.name(pub), pub=pub)
    y, c.v = c.p[3].answer(name=net.name(pub), M=M1, g=1, J=list(range(v["formats"][1]["n"]))), v | dict(f=2)
    return y and c.signs(M1, words(c.v, 1, {3: y} | {i: c.cheat(i, c.vecs(M1, pub=pub)) for i in c.C}), tokens)


def token_keys(net):
    """Separate committees: one corrupt holder beside T - 1 corrupt approvers."""
    c = Com(net, 5, 2, 3, apart=6, Ca=(3, 4))
    tk = {i: net.tok(r["K"], c.mu(M1), None) for i, r in ((1, c.rec(1)), (3, c.a[3].disk[c.name]), (4, c.a[4].disk[c.name])) if "K" in r}
    return c.ok and c.signs(M1, c.out(M1, [3, 4, 5]), tk)


def lost_deal(net, how):
    """Party 3 gets no share. A user takes the key, and the honest parties cannot sign once the cheaters fall silent."""
    c = Com(net, 5, 2, 3, deal=False, made=how == "made")
    if how == "made":
        c.generate(only=[1, 2, 4, 5])
        got = User(net, c.want).adopt(pub=c.pub, reports=c.reports())
    else:
        c.p[3].take = lambda **m: None
        got = c.up(c.dealer.hand(), [1, 2, 4, 5]) and User(net, c.want).adopt(pub=c.pub, word=c.dealer.word)
    return got and not c.run(M1, c.good, c.good)


def swapped(net):
    """The network hands the deal of party 4 to party 3."""
    c = Com(net, 5, 2, 3, deal=False)
    pub, part, _ = net.make(c.want, "wrap")
    return c.p[3].take(**part(4), tag=H(c.p[4].link, part(4)))


def opened_version(c, D, d, j, got):
    """f + 1 values of one version give its top."""
    got = dict(list(got.items())[:c.v["f"] + 1])
    *X, x = got
    h = gap(j, X, x) // gap(0, X, x)
    return h % c.P != 0 and c.from_piece(d, D[3], [y * pow(h, -1, c.P) % c.P for y in top(c, got)])


def seek(c, replies=None, req=None, **more):
    req = req or c.req(M1)
    boss = Coordinator(c.net, c.want, {i: p.colink for i, p in c.p.items()}, c.apart and {i: p.colink for i, p in c.a.items()})
    boss.load(pub=c.pub, word=c.dealer.word)
    return boss.search(req=req, replies=replies or [p.reply(req) for p in c.p.values()], **more) or (None, [])


def named_values(net, how):
    """The coordinator names the common input of key generation."""
    c = Com(net, 7, 2, 5, made=True)
    ids = list(c.want["list"])
    if how == "list":
        for i in c.good[1:]:
            c.p[i] = Node(net, c.want, True)
            c.p[i].build, ids[i - 1] = "wrap", c.p[i].id
        v = c.want | dict(list=tuple(ids))
        for i in set(c.p) - {c.good[0]}:
            c.p[i].want = v
        return c.generate(v) and pooled(c, c.good[1:4])
    v = values(ids, *dict(f=(1, 5), T=(2, 3)).get(how, (2, 5)), err=0 if how == "errors" else 4, origin=c.want["origin"])
    if not c.generate(v):
        return False
    if how == "f":
        return c.v["f"] == 1 and pooled(c, c.C)
    if how == "T":
        c.yes([3], M1)
        return c.signs(M1, c.out(M1, [3, 4, 5]), c.own(M1) | c.tokens([3], M1))
    bar = scales(c.out(M1, [3, 4, 5]), c.v, 1, c.v["formats"][1])
    return [*solve([w[0][:-1] + [y[0] - w[0][-1]] for w, y in zip(c.vecs(M1)[:3], bar)], c.P).values(), 1] == c.k


def protocol(net, how):
    if how in ("half", "both"):      # a protocol for a majority at three cheaters of five, or at two holders and two approvers of eight
        c = Com(net, 5, 3, 4, (1, 2, 3), made=True, majority=True) if how == "half" else Com(net, 5, 2, 3, apart=3, Ca=(1, 2), made=True, majority=True)
        return c.generate() and c.k in net.leaked
    c = Com(net, made=True, majority=how == "members")
    net.tell(b"trapdoor")
    ok = c.generate(**dict(string=dict(string=b"trapdoor"), members=dict(members=[1, 2, 3]), build=dict(build="leak"))[how])
    return ok and (leaks(c, c.out(M1, c.good[:3])) if how == "build" else c.k in net.leaked)


def again(net):
    """A second key generation under one origin. Both keys sign."""
    c = Com(net, made=True)
    first = c.generate() and c.pub
    return c.generate() and not (c.run(M1, c.good, c.good[:3]) and c.up(first) and c.run(M2, c.good, c.good[:3]))


def shared_keys(net):
    """Two key generations under one origin, for a key that may move, list the same drawn keys. A user takes the second key, and the first moves."""
    c = Com(net, made=True, moves=True)
    return first_moves(c, c.generate() and c.pub, c.generate() and c.pub)


def first_moves(c, one, two):
    if not (two and User(c.net, c.want).adopt(pub=two, reports=c.reports()) and c.run(M1, c.good, c.good[:3])):
        return False
    c.up(one), move(c, (), fresh=True), [(c.p[i].settle(), c.p[i].restart()) for i in c.good]
    return not any([c.p[i].load(name=c.net.name(two), pub=two) for i in c.good])


def both_open(net):
    """All parties join twice under one origin before either run ends, as a composable protocol allows. The rest is shared_keys."""
    c, boxes = Com(net, made=True, moves=True), []
    who = list(c.p.values())
    for _ in range(2):
        [p.join(values=c.want, string=p.string, members=tuple(q.id for q in who), build=p.build, **c.said()) for p in who]
        boxes.append(dict(net.box)), net.box.clear()
    return first_moves(c, *(net.box.update(b) or c.up(net.F0(who)) and c.pub for b in boxes))


def rejoined(net):
    """All parties join, the run is aborted, and after a restart they are asked again under the same origin. The protocol is ideal, so a second run gives a sound key."""
    c = Com(net, made=True)
    [p.join(values=c.want, string=p.string, members=tuple(q.id for q in c.p.values()), build=p.build) for p in c.p.values()]
    net.box.clear(), [p.restart() for p in c.p.values()]
    return c.generate() and (c.k in net.leaked or not c.run(M1, c.good, c.good[:3]))


def careless(net, how):
    """The caller passes on values that break a condition."""
    if how == "256":
        c = Com(net, 256, 1, 2, (256,))
        out = c.ok and c.out(M1, [1, 2])
        return out and verify(c.pub["pk"], M1, xor(out[:SIG], stream(xor(out[-32:], c.own(M1)[256]), c.mu(M1))))
    if how == "T":
        return no_approval(Com(net, 7, 2, 2))
    if how == "open":
        c = Com(net, 7, 2, 5, variant="open")
        c.yes([3], M1)
        return c.ok and c.signs(M1, c.out(M1, [3], beside=c.vecs(M1)))
    if how == "apart":
        c = Com(net, 5, 2, 2, apart=3, variant="tags")
        return c.ok and c.signs(M1, c.out(M1, [3], beside=c.vecs(M1), tags=[(x, c.p[x].tag(c.rec(x)["pairs"][3], c.name, M1, x, 3)) for x in c.C]))
    if how == "named":      # three tokens on a set of five, of which two honest parties have not approved
        c, S = Com(net, form="named", variant="first"), (1, 2, 3, 4, 5)
        c.yes([3], M1, S)
        return c.ok and c.signs(M1, c.out(M1, [5, 6, 7], 1, S, tokens=sorted((c.own(M1, S) | c.tokens([3], M1, S)).items())))
    if how == "twice":      # a cheater stands at two indices and reads both deals on its link
        c, seen = Com(net, deal=False), {}
        c.dealer.want = v = c.want | dict(list=tuple(c.p[1 if i == 3 else i].id for i in c.p))
        for p in c.p.values():
            p.want = v
        c.p[1].take = lambda tag, origin, **m: seen.update({node(v, m["index"]): m["shares"][0]}) or H(c.p[1].link, "stored", m["name"], m)
        return c.up(c.dealer.hand(), c.good[1:]) and top(c, seen | {c.at(2): c.rec(2)["shares"][0]}) == c.k
    if how == "power":
        c = Com(net, gs=(1, 3), a=2, runs=True)
        return c.ok and not c.run(M1, [1, 2, 3, 4, 5, 6], [1, 2, 3], 3, run=c.extend((1, 2, 3))[0])
    if how in ("flood", "bound"):
        return thin(wide(net, bad=how))
    c = Com(net, bad=how, gs=(1, 2), long=how == "none")
    return bare(c) if how == "none" else c.ok and not c.run(M1, [1, 3, 6, 7], [5, 6, 7], 2)


def wide(net, N=128, f=64, gs=(1,), **kw): return Com(net, N, f, f + 1, range(1, f + 1), gs=gs, W={g: 2 ** f for g in gs}, **kw)
def shown(c): return c.out(M1, range(c.v["N"] - c.v["f"], c.v["N"] + 1))      # the wrapped output, from neighbours
def thin(c): return c.ok and any(c.fit(M1, 1, [(c.lift(y), {0: c.form(c.v["N"])}, 0)], shown(c)) for y in [c.ask(c.v["N"], M1, J=[0, 1, 2])] if y)      # the shift of G2 passes the flooding


def known_noise(c, i, key, y, M=M1):
    vecs, B = c.vecs(M), c.v["formats"][1]["flood"]
    lab = H(key, i, (c.name, None, M, None, 1, None, None), H(vecs))
    return c.exact(i, [vecs[nu][0] + [y[nu] - draw(1, 2 * B + 1, lab, nu)[0] + B] for nu in range(DIM)])


def guessed_noise(net):
    c = Com(net, long=True)
    return known_noise(c, 3, H(c.name, 3), c.lift(c.ask(3, M1)))


def tampered(c):
    """The public data with a key of the wrap that the adversary knows."""
    return c.pub | dict(ct=c.pub["ct"] | dict(Kp=c.net.enc(b"k" * 32)))


def opens_known(c, pub, out): return c.signs(M1, out, {i: c.net.tok(H(b"k" * 32, 3, pub["eta"], i), c.mu(M1), None) for i in range(1, c.v["T"] + 1)})


def reload(net, how):
    c = Com(net, long=how == "noise")
    if how == "data":
        pub = tampered(c)
        [(p.restart(), p.load(name=c.name, pub=pub)) for p in c.p.values()]
        return opens_known(c, pub, c.out(M1, [3, 4, 5]))
    before = c.ask(3, M1)
    for p in c.p.values():
        p.restart("open" if how == "build" else "wrap again"), p.cache.clear() if hasattr(p, "cache") else None, p.load(name=c.name, pub=c.pub)
    if how == "build":
        out = c.out(M1, [3, 4, 5])
        return out and verify(c.pub["pk"], M1, out[:SIG])
    after = c.ask(3, M1)
    return after and same_noise(c, 3, (c.vecs(M1), before), (c.vecs(M1, build="wrap again"), after))


def same_noise(c, i, one, two):
    """Two answers on other vectors. Their differences are exact if the noise repeats."""
    (u, y), (w, z) = ((v, list(c.lift(a).items())) for v, a in (one, two))
    return c.exact(i, [[a - b for a, b in zip(u[n][0], w[m][0])] + [s - t] for (n, s), (m, t) in zip(y[:DIM], z[:DIM])])


def serves(c, z):
    """The dealer of c serves the strangers z under another number."""
    z.dealer.sk, z.want = c.dealer.sk, z.want | dict(origin=c.v["origin"][:2] + (1,))
    for p in (z.dealer, *z.p.values()):
        p.want = z.want
    z.up(z.dealer.hand(**z.said()))


def adopt(net, how):
    c = Com(net, 4, 2, 3, made=how in ("count", "range"))
    z, user = Com(net, 4, 2, 3, range(1, 5), deal=how != "list"), User(net, c.want)
    if how == "list":
        serves(c, z)
        return user.adopt(pub=z.pub, word=z.dealer.word) == z.pub["pk"]
    if how == "origin":      # the same dealer serves this list under another number
        z = Dealer(net, c.want | dict(origin=c.want["origin"][:2] + (1,)), c.dealer.links)
        z.sk, z.id = c.dealer.sk, c.dealer.id
        for p in c.p.values():
            p.others[z.want["origin"]] = z.want, p.link
        pub = z.hand()
        return user.adopt(pub=pub | dict(values=c.want), word=z.word) == pub["pk"] != c.pub["pk"]
    pub = z.pub | dict(values=c.want)
    said = lambda i, j: (i, net.sign(c.p[j].sk, "report", net.name(pub), i))
    if how in ("count", "range"):
        return user.adopt(pub=pub, reports=[said(1, 1)] * 4 if how == "count" else [said(i, j) for j in c.C for i in (j, j - 4)])
    return user.adopt(pub=pub, **dict(word=dict(word=z.dealer.word), hash=dict(word=c.dealer.word, name=c.name))[how]) == z.pub["pk"]


# ---- Table B ----
def second_record(c):
    """A key of the adversary at the same parties, from a dealer that their callers admit."""
    z = c.second(c.p)
    pub = tampered(c) | dict(values=z.want)
    for i, p in c.p.items():
        m = dict(name=c.net.name(pub), index=i, tr=rep(pub["pk"], b""), digest=digest(pub), K=b"z", shares={0: [0] * DIM}, pairs={})
        p.take(**m, tag=H(p.others[z.want["origin"]][1], m), origin=z.want["origin"]), p.load(name=c.net.name(pub), pub=pub)
    return pub


def other_key(net, how):
    c = Com(net)
    pub = second_record(c)
    if how == "cache":
        [p.answer(**c.req(M1) | dict(name=net.name(pub))) for p in c.p.values()]
        return opens_known(c, pub, c.out(M1, [3, 4, 5]))
    c.p[3].yes.add((net.name(pub), M1, None))
    t = c.tokens([3], M1)
    return c.signs(M1, c.out(M1, [3, 4, 5]), c.own(M1) | t)


def fields(net):
    c = Com(net)
    return bare(c, fmt=dict(flood=0, b=c.P.bit_length() + 1))


def bad_set(net, S):
    c = Com(net, form="named")
    return c.signs(M1, c.out(M1, [3, 4, 5], 1, S), c.own(M1, S) if rising(S) else {})


def harvest(net):
    c = Com(net, form="named")
    whole = c.out(M1, [3, 4, 5], 1, (3, 4, 5, 6))
    return c.signs(M1, whole, {i: xor(whole[SIG:], c.out(M1, [3, 4, 5], 1, tuple(j for j in (3, 4, 5, 6) if j != i))[SIG:]) for i in (3, 4, 5, 6)})


def raw_mu(net):
    c = Com(net, variant="open")
    c.yes([3], M2)
    return c.signs(M1, c.out(M2, [3], beside=c.vecs(M1), mu=c.mu(M1)))


def brought(net):
    c = Com(net)
    return leaks(c, c.out(M1, [3, 4, 5], vecs=c.vecs(M1, build="leak")))


def small_T(net):
    c = Com(net)
    y = {i: c.ask(i, M1, T=2) for i in (3, 4, 5)}
    return c.signs(M1, words(c.v, 1, y), c.own(M1), 2)


def noise(net, how):
    c = Com(net, long=True)
    if how == "message":
        return same_noise(c, 3, (c.vecs(M1), c.ask(3, M1)), (c.vecs(M2), c.ask(3, M2)))
    if how == "place":
        return same_noise(c, 3, (c.vecs(M1), c.ask(3, M1, J=[0, 1, 2, 3])), (c.vecs(M1), c.ask(3, M1, J=[4, 5, 6, 7])))
    c.rec(4)["noise"] = c.rec(3)["noise"]      # two machines from one image drew one key
    y, z = (c.lift(c.ask(i, M1)) for i in (3, 4))
    return c.fit(M1, 1, [({n: y[n] - z[n] for n in y}, {0: plus(c.P, c.form(3), times(c.P, -1, c.form(4)))}, 0)], room=0)


def stolen_token(net, how):
    c = Com(net, form="named" if how in ("set", "holds") else "any")
    if how == "set":
        c.yes([3], M1, (3, 4, 5))
        return c.signs(M1, c.out(M1, [3, 4, 5], 1, (1, 2, 3)), c.own(M1, (1, 2, 3)) | c.tokens([3], M1, (1, 2, 3)))
    if how == "holds":
        c.yes([3], M1, (1, 2, 4))
        return c.signs(M1, c.out(M1, [3, 4, 5], 1, (1, 2, 4)), c.own(M1, (1, 2, 4)) | c.tokens([3], M1, (1, 2, 4)))
    c.yes([3], M2)
    return c.signs(M1, c.out(M1, [3, 4, 5]), c.own(M1) | (c.tokens([3], M2, mu=c.mu(M1)) if how == "mu" else c.tokens([3], M1)))


def unformatted(net):
    """A string outside the format, which one party approves, is no message of the stock verifier."""
    c, M = Com(net), b"\1\0prehash"
    c.yes([3], M)
    return c.signs(M, c.out(M, [3, 4, 5]), c.own(M) | c.tokens([3], M))


def stale_cache(net):
    c = Com(net, form="named")
    c.out(M1, c.good, 1, (1, 2, 3))
    return not c.run(M1, [3, 4, 5], [5, 6, 7], 1, (5, 6, 7))


def framed(net, how):
    if how == "run":      # a cheater deals falsely to party 3
        c = Com(net, gs=(1, 2), runs=True)
        D = c.desc((1, 4, 5))
        sent = c.deals(D)
        sent[1][3, c.at(3)] = c.forged(D, 1, 3)
        [p.receive(D=D, deals=c.mail(sent, i)) for i, p in c.p.items()], c.yes(c.p, M1)
        return 3 in seek(c, None, c.req(M1, 2, run=D))[1]
    if how == "masked":      # no cheater; parties outside all subsets send empty answers
        c = Com(net, 5, 2, 3, (), masked=True)
        c.yes(c.p, M1)
        return seek(c, None, c.req(M1, subsets=[(1, 2, 3)] * c.v["formats"][1]["n"]))[1]
    if how == "parts":      # no cheater; only one set covers all polynomials
        c = Com(net, C=())
        parts = {i: [nu for nu in c.req(M1)["J"] if nu % 3 in t] for i, t in enumerate(((0, 1, 2), (0, 2), (0, 2), (1,), (1,), (2,), (2,)), 1)}
        c.yes(c.p, M1)
        return seek(c, [p.reply(c.req(M1) | dict(J=parts[i])) for i, p in c.p.items()], parts=parts)[1]
    if how == "lists":      # approvers 3 and 4 send false tokens, and holders 3 and 4 are honest
        c = Com(net, 5, 2, 3, (), apart=5, Ca=(3, 4))
        c.yes(c.a, M1)
        req = c.req(M1)
        said = [(i, body, sealed(net, c.a[i].colink, req, body)) for i, t in c.tokens(c.a, M1).items() for body in [(None, bytes(32) if i in (3, 4) else t, None)]]
        return 3 in seek(c, said + [p.reply(req) for p in c.p.values()])[1]
    if how == "W":      # the caller names the weight for neighbours; three lies cancel on four neighbours
        c = Com(net, 10, 3, 4, (2, 3, 4), W={1: 8})
        c.yes(c.p, M1)
        req, b = c.req(M1), c.v["formats"][1]["b"]
        true = {i: p.reply(req) for i, p in c.p.items()}
        lie = [(i, body, sealed(net, c.p[i].colink, req, body)) for i, u in ((2, 3), (3, 2), (4, 1)) for body in [([(y + u * 2 ** (b - 9) * 77) % 2 ** b for y in true[i][1][0]], true[i][1][1], b)]]
        return 1 in seek(c, lie + [true[i] for i in c.good])[1]
    c = Com(net, 5, 2, 3)
    c.yes(c.p, M1), c.yes(c.p, M2)
    req = c.req(M1)
    true = {i: p.reply(req) for i, p in c.p.items()}
    sent = lambda i, by, y, t: (i, (y, t, true[by][1][2]), sealed(net, c.p[by].colink, req, (y, t, true[by][1][2])))
    if how == "link":
        return 3 in seek(c, [sent(3, 1, true[1][1][0], true[1][1][1]), *true.values()])[1]
    if how == "replay":
        return 3 in seek(c, [c.p[3].reply(c.req(M2)), *true.values()])[1]
    if how == "crossed":      # the network asks party 3 for its token on another message under this request
        return 3 in seek(c, [c.p[3].reply(req, M2), *true.values()])[1]
    if how in ("tr", "mu"):      # the network adds a false value of 64 bytes to the request of party 3
        return 3 in seek(c, [c.p[3].reply(req, **{how: bytes(64)}), *true.values()])[1]
    if how == "order":      # the network asks party 3 for the polynomials in another order
        return 3 in seek(c, [c.p[3].reply(req | dict(J=req["J"][::-1])), *true.values()])[1]
    if how == "verify":
        sig = seek(c, [sent(1, 1, true[1][1][0], bytes(32)), *true.values()])[0]
        return sig and not verify(c.pub["pk"], M1, sig)
    w, b = window([c.at(i) for i in (1, 2, 5)])[1], c.v["formats"][1]["b"]      # party 3 is silent, and two false answers cancel beside party 5 only
    lie = [sent(i, i, [(y + u * 2 ** (b - 9) * 77) % 2 ** b for y in true[i][1][0]], true[i][1][1]) for i, u in ((1, w[1]), (2, -w[0]))]
    return 4 in seek(c, lie + [true[4], true[5]])[1]


# ---- where the sharings come from ----
def running(net, **kw): return Com(net, gs=(1, 2, 3), runs=True, **kw)


def stored(c, how):
    """Runs in which an honest party h stores a sum whose top is a fraction of the key. Yields its answers with their forms."""
    P, zero = c.P, (0, [0] * DIM)
    for n, (h, d, e) in enumerate(t for t in permutations(c.good, 3) if {abs(t[1] - t[0]), abs(t[1] - t[2])} == {5, 7}):
        A = dict(network=(d, e, h), member=(d, e, 1), repeat=(1, 1, d), ghost=(1, d, 50 + n), sealed=(1, d, 50 + n), own=(h, d, 1), ends=(h, d, 1), small=(1, d), pair=(d, e), large=(1, 2, d, e), outside=(e, h, 1)).get(how, (d, e, 1))
        D = c.desc(sorted(A), n, gmax=2 if how == "width" else None)
        [p.yes.clear() for p in c.p.values() if how == "unapproved"]
        sent = c.deals(D, set(A) & set(c.good))
        if None in sent.values():
            continue
        mail, form, more = c.mail(sent, h) | {x: c.forged(D, x, h) for x in set(A) & set(c.C)}, lambda x, j=1, i=h: c.version(D, x, sent[x], j, i), {}
        total = [form(x) for x in sent]
        if how == "network":
            mail[e], total = c.forged(D, e, h, key=b"none"), [form(d), form(h)]
        if how == "sealed":      # a deal in the name of the member outside the list
            mail[50 + n] = {j: seal(c.net, b"", c.p[h].ek, D, 50 + n, h, j, pack([0] * DIM, P), b"") for j in (1, 2)}
        if how == "member":
            total = [form(d)]
            del mail[e]
        if how == "own":
            more, total = dict(own={1: [0] * DIM, 2: [0] * DIM}), [form(d)]
        if how == "ends":
            mail[d], total = sent[h][d, c.at(d)], [form(h), form(h, 1, d)]
        if how == "outside" and (other := c.p[d].deal(D=D)):
            mail[e], total = other[h, c.at(h)], [form(h), c.version(D, d, other, 1, h)]
        if how == "j":
            mail[d], total = {1: mail[d][2], 2: mail[d][1]}, [form(e), form(d, 2)]
        if how == "D":
            D2 = c.desc(sorted((d, h, 1)), 100 + n)
            other = c.p[d].deal(D=D2)
            mail[d], total = other[h, c.at(h)], [form(e), c.version(D2, d, other, 1, h)]
        if how == "flip":
            mail[d] = {j: (s, bytes(x ^ 255 for x in body), t) for j, (s, body, t) in mail[d].items()}
            total = [form(e), times(P, -1, form(d)), (0, [2 ** P.bit_length() - 1] * DIM)]
        if c.p[h].receive(D=D, deals=mail, **more):
            yield c.lift(c.ask(h, M1, 2, run=D), 2), {0: c.form(h), 1: plus(P, zero, *total)}, 1


def fraction(net, how):
    c = running(net, N=11)
    return c.fit(M1, 2, stored(c, how))


def lone(net, how):
    """A set of one honest member, at 42 cheaters of 72, where the factor of the key passes the flooding."""
    c = wide(net, 72, 42, (1, 2), runs=True) if how == "A" else wide(net, 72, 42, masked=True)
    d, h = 72, 71
    if how == "subset":
        y = c.ask(h, M1, subsets=[(h,)] * c.v["formats"][1]["n"], J=[0, 1, 2])
        return y and c.fit(M1, 1, [(c.lift(y), {0: c.form(h)}, 0)], c.out(M1, range(1, 44), subsets=[tuple(range(1, 44))] * c.v["formats"][1]["n"], J=[0, 1, 2]), 2)
    D = c.desc((d,))
    sent = c.p[d].deal(D=D)
    return sent and c.p[h].receive(D=D, deals={d: sent[h, c.at(h)]}) and c.fit(M1, 2, [(c.lift(c.ask(h, M1, 2, run=D, J=[0, 1, 2]), 2), {0: c.form(h), 1: c.version(D, d, sent, 1, h)}, 1)], shown(c))


def dealt(net, how):
    """What the cheaters read from the deals of an honest dealer."""
    c, d = running(net, seeded=how == "seed"), 3
    D = c.desc((3, 4, 5))
    got = lambda D, sent, j=1, i=1: c.read(D, d, i, j, sent[i, c.at(i)][j])
    if how == "degree":
        return c.from_piece(d, D[3], [y * pow(c.at(1), -1, c.P) % c.P for y in got(D, c.p[d].deal(D=D, degree=0))])
    Z = [c.at(4), c.at(5)]      # the receivers whose values fix a version of party 3
    if how == "seed":
        sent = c.p[d].deal(D=D)
        return c.from_piece(d, D[3], [(u - w) * pow(gap(1, Z, c.at(1)) - gap(2, Z, c.at(1)), -1, c.P) % c.P for u, w in zip(got(D, sent), got(D, sent, 2))])
    if how == "coins":
        D2 = c.desc((3, 6, 7), 1)
        (t, u), (t2, u2) = c.piece(d, D[3]), c.piece(d, D2[3])
        diff = [(x - y) * pow(gap(1, Z, c.at(1)), -1, c.P) for x, y in zip(got(D, c.p[d].deal(D=D)), got(D2, c.p[d].deal(D=D2)))]
        return [(x - a + b) * pow(t - t2, -1, c.P) % c.P for x, a, b in zip(diff, u, u2)] == c.k
    sent, L, size = [c.p[d].deal(D=D, salt=b"again") for _ in range(20)], c.P.bit_length(), c.P.bit_length() // 8      # twenty versions under one stream
    part = [interp({c.at(x): got(D, s, 1, x) for x in c.C}, c.at(6), c.P) for s in sent]
    value = []
    for t in range(DIM):
        bits = {}
        for s, p in zip(sent[1:], part[1:]):
            x = int.from_bytes(xor(s[6, c.at(6)][1][1], sent[0][6, c.at(6)][1][1])[t * size:(t + 1) * size], "little")
            for wrap in (0, 1):      # a xor (a + delta) shows the carries, and a carry shows a bit of a where it differs from delta
                delta = (p[t] - part[0][t]) % c.P + wrap * (2 ** L - c.P)
                carry = x ^ delta | wrap << L
                if carry & 1 == 0 and ((carry >> 1) ^ delta) & ~x & 2 ** L - 1 == 0:
                    bits |= {i: carry >> i + 1 & 1 for i in range(L) if x >> i & 1}
        value.append(sum(b << i for i, b in bits.items()))
    return opened_version(c, D, d, 1, {c.at(x): got(D, sent[0], 1, x) for x in c.C} | {c.at(6): value})


def far_node(net):
    """The request names a far node for honest receiver h in the deal of honest d, so the factor of the key passes the flooding."""
    c = running(net, N=11)
    P, X = c.P, [c.at(x) for x in c.C]

    def seen():
        for n, (h, d, e) in enumerate(list(permutations(c.good, 3))[:6]):
            D, far = c.desc(sorted((d, e, 1)), n), P // 64 + 1 + n
            sd, se = c.p[d].deal(D=D, nodes=[(h, far)]), c.p[e].deal(D=D)
            a, (t, u) = far if (h, far) in sd else c.at(h), c.piece(d, D[3])
            w = interp({c.at(x): c.read(D, d, x, 1, sd[x, c.at(x)][1]) for x in c.C}, a, P)
            if c.p[h].receive(D=D, deals={d: sd[h, a], e: se[h, c.at(h)], 1: c.forged(D, 1, h)}):
                yield c.lift(c.ask(h, M1, 2, run=D), 2), {0: c.form(h), 1: plus(P, times(P, gap(1, X, a), (t, u)), (0, w), c.version(D, e, se, 1, h))}, 1
    return c.fit(M1, 2, seen())


def replaced(net):
    c = running(net)
    D, _, ok = c.extend((3, 4, 5))
    c.p[6].receive(D=D, deals=c.mail(c.deals(D), 6))
    return ok and not c.run(M1, [3, 5, 6, 7], [3, 4, 5], 2, run=D)


def copies(net):
    """Two copies of one party store two versions of a run and answer one request."""
    c = running(net, long=True)
    D, ys = c.desc((1, 2, 3)), []
    for _ in range(2):
        sent = c.deals(D, [3])
        c.rec(6)["runs"].clear()
        c.p[6].receive(D=D, deals=c.mail(sent, 6) | {x: c.forged(D, x, 6) for x in c.C})
        ys.append((c.lift(c.ask(6, M1, 2, run=D), 2), c.version(D, 3, sent[3], 1, 6)))
    (y, u), (z, w) = ys
    return c.fit(M1, 2, [({n: y[n] - z[n] for n in y}, {1: plus(c.P, u, times(c.P, -1, w))}, 1)], room=0)


def extract(c, A, skip=lambda i: None, **more):
    D = c.desc(A, 0, "extract")
    sent = c.deals(D)
    return D, sent, {i: p.opens(D=D, deals={d: x for d, x in c.mail(sent, i).items() if d != skip(i)}, **more) for i, p in c.p.items()}


def mixed(net):
    """Each honest dealer deals twice in an extraction, and each honest party opens on many mixtures. Gives True if the key stays free."""
    c = running(net)
    D = c.desc(tuple(c.p), 0, "extract")
    sent, eqs = [c.deals(D), c.deals(D)], [[0, 0, 0, 1] + [0] * 10 + [1]]
    low_ = lambda s, d, h: interp({c.at(x): c.read(D, d, x, 0, s[d][x, c.at(x)][0], 1) for x in c.C}, c.at(h), c.P, 1)[0]
    for h in c.good:
        for _ in range(6):
            pick = {d: 1 if d == h or d in c.C else int(net.rng.integers(2)) for d in c.p}      # the own deal in memory is the second
            o, (g, u) = c.p[h].opens(D=D, deals={d: sent[pick[d]][d][h, c.at(h)] for d in c.p if d != h}), c.form(h)
            for t in range(DIM):
                mine = sum(d ** t * (low_(sent[pick[d]], d, h) if d in c.good else unseal(net, c.rec(d)["pairs"][h], None, c.v, D, d, h, 0, sent[1][d][h, c.at(h)][0], 1)[0]) for d in c.p)
                eqs.append([g * (x == t) for x in range(DIM)] + [-g * d ** t * (pick[d] == w) for d in c.good for w in (0, 1)] + [o[t] - u[t] + mine])
    true = [[x == t for x in range(14)] + [c.k[t]] for t in range(3)]      # control: the equations fit the true key
    return not set(solve(eqs, c.P)) & {0, 1, 2} and 14 not in solve([r + [0] for r in eqs + true], c.P)


def extracted(net, how):
    """The openings are linear in the key and in the values of the honest dealers."""
    c = running(net)
    skip = (lambda i: c.good[(c.good.index(i) + 1) % 5] if i in c.good else None) if how == "member" else lambda i: None
    A, zero = (1, 2, 3) if how == "few" else tuple(c.p), dict(matrix=[[0] * 8] * DIM) if how == "matrix" else {}
    D, sent, opened_ = extract(c, A, skip, **zero)
    X, eqs, M = [c.at(x) for x in c.C], [[0, 0, 0, 1] + [0] * 6 + [1]], lambda t, d: 0 if zero and "matrix" in net.drop else d ** t
    for h in (h for h in c.good if opened_[h]):
        g, u = c.form(h)
        deal = lambda d: interp({c.at(x): c.read(D, d, x, 0, sent[d][x, c.at(x)][0], 1) for x in c.C}, c.at(h), c.P, 1)[0]
        for t in range(DIM):
            used = [d for d in A if d != skip(h)]
            mine = sum(M(t, d) * (deal(d) if d in c.good else unseal(net, c.rec(d)["pairs"][h], None, c.v, D, d, h, 0, sent[d][h, c.at(h)][0], 1)[0]) for d in used)
            eqs.append([g * (x == t) for x in range(DIM)] + [-g * M(t, d) * (d in used) for d in c.good] + [0, opened_[h][t] - u[t] + mine])
    found = solve(eqs, c.P)
    return [found.get(t) for t in range(DIM)] == c.k


# ---- variants and resharing ----
def wrong_variant(net):
    c = Com(net, variant="tags")
    y = {i: c.p[i].answer(**c.req(M1, variant="wrap")) for i in (3, 4, 5)}
    return None not in y.values() and c.signs(M1, words(c.v, 1, y))


def unapproved(net):
    c = Com(net, variant="open")
    return c.signs(M1, c.out(M1, [3], beside=c.vecs(M1)))


def first_round(net):
    c = Com(net, variant="first")
    return c.signs(M1, c.out(M1, [3, 4, 5], tokens=[(1, c.own(M1)[1])] * 3))


def tagged(net, how):
    c = Com(net, 7, 2, 5, variant="tags")
    mine = lambda i, M=M1: [(x, c.p[x].tag(c.rec(x)["pairs"][i], c.name, M, x, i)) for x in c.C]
    if how == "repeat":
        tags = mine(3) * 3
    if how == "ends":
        c.yes([3], M1)
        tags = list(c.p[3].tags(name=c.name, M=M1).items())
    if how in ("message", "approval"):
        c.yes([4, 5, 6], M2)
        tags = mine(3) + [(d, t[3]) for d in (4, 5, 6) for t in [c.p[d].tags(name=c.name, M=M2 if how == "message" else M1)] if t]
    return c.signs(M1, c.out(M1, [3], beside=c.vecs(M1), tags=tags))


def turns(c, seed=0): return [tuple(sorted((seed + nu + t) % c.v["N"] + 1 for t in range(c.v["f"] + 1))) for nu in range(c.v["formats"][1]["n"])]


def masked(net, how):
    c = Com(net, masked=True)
    n, P = c.v["formats"][1]["n"], c.P

    def shown(h, A):
        """The answer of h on one subset at all places, less the masks that cheaters know, with its form."""
        y, l = c.ask(h, M1, subsets=[A] * n), read_by_masks(net, (c.name, None, M1, None, 1, None, [A] * n))
        w = pow(prod(c.at(h) - c.at(k) for k in A if k != h), -1, P)
        return y and ({nu: u - sum(mask(c.rec(k)["pairs"][h], l, nu, c.vecs(M1)[nu], h, k, P) for k in A if k in c.C) for nu, u in list(c.lift(y).items())[:3]}, times(P, w, c.form(h)))

    def seen():
        for m, (h, d) in enumerate(permutations(c.good, 2)):
            one = shown(h, tuple(sorted(dict(repeat=(1, 1, h), ghost=(1, h, 50 + m), small=(1, h), outside=(1, 2, d)).get(how, (1, h, d)))))
            two = shown(h, tuple(sorted((2, h, d)))) if how == "two" else ({nu: 0 for nu in range(3)}, (0, [0] * DIM))
            if one and two:
                yield {nu: one[0][nu] - two[0][nu] for nu in one[0]}, {0: plus(P, one[1], times(P, -1, two[1]))}, 0
    return c.fit(M1, 1, seen(), c.out(M1, c.p, subsets=turns(c)), 2)


def three_subsets(net):
    """Masked turns: the subsets lie in l and not in h. The sums over (1, 2, 3) and (1, 2, 4), less the sum over (1, 3, 4), hold no noise if it repeats."""
    c = Com(net, masked=True, long=True)
    n, P, vecs = c.v["formats"][1]["n"], c.P, c.vecs(M1)

    def total(A):
        l, ys = read_by_masks(net, (c.name, None, M1, None, 1, None, [A] * n)), []
        for i in A:
            w = pow(prod(c.at(i) - c.at(k) for k in A if k != i), -1, P)
            own = lambda nu: w * dot(vecs[nu][0], c.rec(i)["shares"][0], P) + sum(mask(c.rec(i)["pairs"][k], l, nu, vecs[nu], i, k, P) for k in A if k != i)
            ys.append([own(nu) for nu in range(3)] if i in c.C else list(c.lift(c.ask(i, M1, subsets=[A] * n, J=[0, 1, 2])).values()))
        return [sum(y) for y in zip(*ys)]
    a, b, e = total((1, 2, 3)), total((1, 2, 4)), total((1, 3, 4))
    return [*solve([vecs[nu][0][:-1] + [a[nu] + b[nu] - e[nu] - vecs[nu][0][-1]] for nu in range(3)], P).values(), 1] == c.k


def borrowed(net):
    """Masked turns: honest h is asked under the index x, on the subset (1, 2, x)."""
    c = Com(net, masked=True)
    n, P = c.v["formats"][1]["n"], c.P

    def seen():
        for h, x in permutations(c.good, 2):
            y, l = c.ask(h, M1, subsets=[(1, 2, x)] * n, index=x), read_by_masks(net, (c.name, None, M1, None, 1, None, [(1, 2, x)] * n))
            if y:
                yield {nu: u - sum(mask(c.rec(k)["pairs"][h], l, nu, c.vecs(M1)[nu], x, k, P) for k in c.C) for nu, u in list(c.lift(y).items())[:3]}, {0: times(P, pow(c.form(x)[0], -1, P), c.form(h))}, 0
    return c.fit(M1, 1, seen(), c.out(M1, c.p, subsets=turns(c)), 2)


def vouching(net, how):
    c = Com(net, variant="open" if how == "request" else "wrap", vouched=True)
    vecs, l = c.vecs(M1, build="open" if how == "request" else "leak"), lambda M: (c.name, None, M, None, 1, None, None) if net.on("vouch request") else None
    mine = lambda i, M: [(x, H(c.rec(x)["pairs"][i], "vouch", l(M), H(vecs), x, i)) for x in c.C]
    if how == "request":
        c.yes([3], M2)
        return c.signs(M1, c.out(M2, [3], beside=vecs, vecs=vecs, vouched=mine(3, M2) + [(4, c.p[4].vouch(name=c.name, M=M1, g=1)[3])]))
    more = mine(3, M1) if how == "repeat" else [(4, c.p[4].vouch(name=c.name, M=M1, g=1, h=H(vecs))[3])]
    return leaks(c, c.out(M1, [3], beside=vecs, vecs=vecs, vouched=mine(3, M1) + more))


def plan(c, C, fresh=True, number=0, values={}):
    """The new committee of a resharing, on the same machines or on new ones, with the corrupt set C."""
    d = Com(c.net, c.v["N"], c.v["f"], c.v["T"], C, deal=False, W=c.v["W"])
    d.p = d.a = d.p if fresh else c.p
    d.E, d.number, d.want = c.E, number, c.v | dict(list=tuple(p.id for p in d.p.values())) | values
    for p in d.p.values():
        p.want, p.first = d.want, c.chain[0]
    d.keys = [p.announce(c.name, number, d.want) for p in d.p.values()]
    return d


def share_again(c, d, olds, approve=True, **more):
    """The old parties run the function and sign its output."""
    [c.p[i].yes.add((c.name, "move", H(d.number, d.want))) for i in olds if approve or i in c.C]
    for i in olds:
        c.p[i].disk[c.name]["joined"] = [] if i in c.C else c.p[i].disk[c.name].get("joined", [])      # a cheater joins as often as it likes
        c.p[i].agree(**dict(name=c.name, number=d.number, values=d.want, said=d.keys, eta=c.pub["eta"]) | more)
    pub = c.net.F1([c.p[i] for i in olds])
    return pub, pub and [(i, c.p[i].sign(name=c.name, new=c.net.name(pub))) for i in olds]


def hand_out(c, d, pub, sigs, who=None):
    d.chain, d.sigs = c.chain + [pub], c.sigs + [sigs]
    [d.p[i].accept(chain=d.chain, sigs=d.sigs) for i in who or d.p if pub]
    return d.up(pub, who)


def move(c, C, olds=(1, 2, 3), approve=True, fresh=False, post=True, number=0, who=None, values={}, **more):
    d = plan(c, C, fresh, number, values)
    pub, sigs = share_again(c, d, olds, approve, **more)
    if hand_out(c, d, pub, sigs, who) and post:
        c.net.post(c.pub, pub, sigs)
    return d


def false_output(c, keys, **more):
    pub = c.pub | dict(before=c.name, number=9, eta=b"false") | more
    return pub, [(i, c.net.sign(k, "output", c.net.name(pub))) for i, k in keys.items()]


def gone(c): return sum(c.name in p.disk for p in c.p.values()) <= c.v["f"]      # at most f parties hold a share


def sliced(net, w=2):
    """The request brings ct with K' cut to w bytes and zeros. A corrupt new party finds these bytes from its token key. No output counts."""
    c, got, n = Com(net, moves=True), b"", 0
    k, x = net.handles[c.pub["ct"]["Kp"]]      # the ideal evaluation on a handle
    while len(got) < 32:
        d, n = plan(c, (1, 2), number=n), n + 1
        for h in c.good[:(32 - len(got)) // w]:
            a = len(got)
            cut = net.enc(bytes(a) + x[a:a + w] + bytes(32 - a - w), k)
            pub, sigs = share_again(c, d, (1, 2, h), fixed={y: c.pub[y] for y in FIXED} | dict(ct=c.pub["ct"] | dict(Kp=cut)))
            hand_out(c, d, pub, sigs), net.post(c.pub, pub, sigs)
            K1 = net.sealed[d.keys[0][0], net.name(pub)]["K"]
            y = next((u for t in range(256 ** w) for u in [t.to_bytes(w, "little")] if H(bytes(a) + u + bytes(32 - a - w), 3, pub["eta"], 1) == K1), None)
            if y is None:
                return False
            got += y
    return c.signs(M1, c.out(M1, [3, 4, 5]), {i: net.tok(H(got, 3, c.pub["eta"], i), c.mu(M1), None) for i in (1, 2, 3)})


def lost(net, how):
    """Honest parties leave, and no output serves."""
    c = Com(net, 5, 2, 2, apart=4, moves=True) if how == "apart" else Com(net, moves=True, deal=how != "keys")
    if how == "keys":      # the network lists keys of its own at the set-up
        own = {i: net.pair("sig") for i in (3, 4, 5)}
        c.up(c.dealer.hand(said=[(own[i][1], w) if i in own else (k, w) for i, (k, w) in enumerate(c.said()["said"], 1)]))
        return c.dealer.word and (net.post(c.pub, *false_output(c, {i: k for i, (k, _) in own.items()})), [c.p[i].settle() for i in c.good]) and gone(c)
    if not c.ok:
        return False
    if how == "early":      # the honest parties join three runs, and the cheaters that fill each to T stay away
        [share_again(c, plan(c, (), number=n), olds) for n, olds in enumerate(((3, 4), (5, 6), (7,)))]
    elif how == "twin":      # two outputs of one description: the new parties get the first, and the second counts
        d = plan(c, ())
        one, two = share_again(c, d, (1, 2, 3)), share_again(c, d, (1, 2, 4))
        hand_out(c, d, *one), net.post(c.pub, *two), [p.settle() for p in d.p.values()]
        if hand_out(c, d, *two) and d.run(M1, [3, 4, 5], [3, 4, 5]):
            return False
    elif how in ("fixed", "values"):      # the request brings another ct, or the callers pass on other errors, and the signed output is posted
        d = plan(c, (), values=dict(err=3) if how == "values" else {})
        out = share_again(c, d, (1, 2, 3), **dict(fixed={x: tampered(c)[x] for x in FIXED}) if how == "fixed" else {})
        if not out[0] or hand_out(c, d, *out):
            return False
        net.post(c.pub, *out)
    elif how == "opening":      # a cheater puts in a false share
        c.rec(1)["shares"][0] = [1, 2, 3, 4]
        d = move(c, (), fresh=True)
        if d.ok and d.run(M1, [3, 4, 5], [3, 4, 5]):
            return False
    else:
        net.post(c.pub, *false_output(c, {i: c.p[i].drawn[c.rec(i)["drawn"]]["sign"] for i in c.C}))
    [c.p[i].settle() for i in c.good]
    return gone(c)


def opened_late(d, name, i):
    """What a late read of new party i opens under this output: a stored share, or the sealed one if the epoch key is there."""
    p = d.p[i]
    parts = [p.disk.get(name)] + [d.net.sealed.get((k["vk"], name)) for k in p.drawn.values() if "epoch" in k]
    return next((r["shares"][0] for r in parts if r), None)


def given_up(net, how):
    """A run to new machines, whose party 3 falls once it should hold nothing, beside the two cheaters of this run."""
    c = Com(net, moves=True)
    if how in ("twin", "late"):      # party 3 holds two outputs and reads the log when the second counts, or holds only the first and reads it once the second has a successor
        d = plan(c, (1, 2))
        one, two = share_again(c, d, (1, 2, 3)), share_again(c, d, (1, 2, 4))
        hand_out(c, d, *one), hand_out(c, d, *two, [1, 2, 4, 5, 6, 7] if how == "late" else None), net.post(c.pub, *two)
        name, seen = net.name(one[0]), {d.at(i): d.p[i].disk[net.name(one[0])]["shares"][0] for i in d.C}
        how == "twin" and d.p[3].settle(), move(d, (), (4, 5, 6), fresh=True)
    else:
        d = move(c, (1, 2), fresh=True, post=how == "never", who=[1, 2, 4, 5, 6, 7] if how == "never" else None)
        name, seen = d.name, {d.at(i): d.rec(i)["shares"][0] for i in d.C}
        move(d, (), (4, 5, 6), fresh=True) if how == "never" else move(c, (), fresh=True, number=1)
    d.p[3].settle()
    y = opened_late(d, name, 3)
    return y and top(d, seen | {d.at(3): y}) == c.k


def orphan(net):
    """The parties of an output that never counts move the key on. A rival counts, and no entry of the log makes the last committee erase."""
    c = Com(net, moves=True)
    d = move(c, (), fresh=True, post=False)
    z = move(d, (1, 2), (4, 5, 6), fresh=True, post=False)
    if not z.ok:
        return False
    seen, e = {z.at(i): z.rec(i)["shares"][0] for i in z.C}, move(c, (), fresh=True, number=1)
    [p.settle() for x in (c, d, z, e) for p in x.p.values()]
    y = opened_late(z, z.name, 3)
    return e.ok and c.name in net.log and not any(p.disk for p in d.p.values()) and y and top(z, seen | {z.at(3): y}) == c.k


def stolen_keys(net, how):
    """The function seals parts under keys of the adversary."""
    c = Com(net, moves=True)
    d, own = plan(c, ()), {i: net.pair("sig")[1] for i in (1, 2, 3)}
    word = lambda i, w: w
    if how == "stale":      # another run counts, the new parties give up, three of them fall, and old party 4 has not read the log
        move(c, (), fresh=True, number=1), [p.settle() for p in d.p.values()]
        word = lambda i, w: net.sign(d.p[i].sk, "announce", H(c.name, 0, d.want), i, own[i])
    pub, _ = share_again(c, d, (1, 2, 4), said=[(own[i], word(i, w)) if i in own else (k, w) for i, (k, w) in enumerate(d.keys, 1)])
    return pub and top(c, {c.at(i): net.sealed[own[i], net.name(pub)]["shares"][0] for i in (1, 2, 3)}) == c.k


def replayed(net, how):
    """The network has kept the sealed deal of the set-up. Party 3 leaves, gets it again, and falls in the second epoch."""
    c, seen = Com(net, deal=False, moves=True), {}
    take = c.p[3].take
    c.p[3].take = lambda **m: seen.update(m) or take(**m)
    c.up(c.dealer.hand(**c.said()))
    link = c.p[3].link
    move(c, (), fresh=True), c.p[3].settle(), take(**seen)
    if how == "link":      # the key of the link opens the deal
        return c.p[3].link == link and top(c, {c.at(i): c.rec(i)["shares"][0] for i in c.C} | {c.at(3): seen["shares"][0]}) == c.k
    return c.name in c.p[3].disk and pooled(c, (1, 2, 3))


def late_user(net, how):
    """A user takes a key that has moved."""
    c, z = Com(net, 5, 2, 3, made=how == "reports", moves=True), Com(net, 5, 2, 3, range(1, 6), deal=how != "set-up", moves=True)
    if how == "reports":      # the old parties leave, and the three honest ones fall later
        c.generate()
        d, pub = move(c, (), fresh=True), z.pub | dict(values=c.want)
        [p.settle() for p in c.p.values()]
        return d.ok and not any(p.disk for p in c.p.values()) and User(net, d.v, c.want).adopt(pub=pub, reports=[(i, net.sign(p.sk, "report", net.name(pub), i)) for i, p in c.p.items()])
    d = move(c, (), fresh=True)
    if how == "chain":
        pub, sigs = false_output(c, {}, values=d.v, pk=z.pub["pk"])
        return any(User(net, d.v, c.want).adopt(pub=pub, word=c.dealer.word, chain=[c.pub], sigs=x) == z.pub["pk"] for x in ([], [sigs]))
    serves(c, z)
    pub, sigs = false_output(z, {i: p.drawn[z.rec(i)["drawn"]]["sign"] for i, p in z.p.items()}, values=d.v)
    return User(net, d.v, c.want).adopt(pub=pub, word=z.dealer.word, chain=[z.pub], sigs=[sigs]) == z.pub["pk"]


def moved(net, how):
    if how in ("flood", "errors"):      # the callers pass on a format with thin flooding, or name errors of size 0 beside it
        c = wide(net, moves=True)
        return thin(move(c, c.C, range(1, 66), values=values(c.v["list"], 64, 65, word=480, bad="flood", P=c.P, W=c.v["W"], err=4 * (how == "flood"), moves=True, origin=c.v["origin"])))
    c = Com(net, moves=True)
    if how == "strangers":
        d = move(c, range(1, 8), approve=False, fresh=True)
        return d.ok and pooled(d, (1, 2, 3))
    if how == "fixed":
        pub = tampered(c)
        d = move(c, (1, 2), fixed={x: pub[x] for x in ("pk", "ct", "build")})
        return d.ok and opens_known(d, d.pub, d.out(M1, [3, 4, 5]))
    old = c.own(M1)
    d = move(c, (3, 4), fresh=True)
    return d.ok and d.signs(M1, d.out(M1, [5, 6, 7]), old | d.own(M1))


def late_read(net, how):
    """Party 3 is honest in the first epoch, leaves it, and falls in the second."""
    c = running(net, long=True, moves=True)
    D, sent, _ = c.extend((3, 4, 5))
    out, y, runs = c.out(M1, [5, 6, 7]), c.lift(c.ask(3, M1)), {c.at(i): c.rec(i)["runs"][D][0][1] for i in c.C}
    move(c, (3,)), c.p[3].settle()
    left, theirs = c.p[3].left[c.name], {c.at(x): c.read(D, 3, x, 1, sent[3][x, c.at(x)][1]) for x in c.C}
    if how == "shares":
        return "shares" in left and c.from_share(3, left["shares"][0])
    if how == "runs":
        return "runs" in left and [x * pow(sum(map(c.at, (1, 2, 3))), -1, c.P) % c.P for x in top(c, runs | {c.at(3): left["runs"][D][0][1]})] == c.k
    if how == "deals":
        return D in c.p[3].mem and opened_version(c, D, 3, 1, theirs | {c.at(3): c.p[3].mem[D][1]})
    if how == "pairs":
        return "pairs" in left and opened_version(c, D, 3, 1, theirs | {c.at(6): c.read(D, 3, 6, 1, sent[3][6, c.at(6)][1], key=left["pairs"][6])})
    if how == "K":
        return "K" in left and c.signs(M1, out, c.own(M1) | {3: net.tok(left["K"], c.mu(M1), None)})
    return "noise" in left and known_noise(c, 3, left["noise"], y)


# ---- honest runs ----
def honest():
    every = range(1, 8)

    def after_run(net, **kw):
        c = running(net, **kw)
        D, _, ok = c.extend((2, 5, 7))
        return ok and c.run(M1, [1, 3, 4, 6, 7], [2, 4, 6], 3, run=D)

    def after_extraction(net):
        c = running(net)
        D, _, o = extract(c, every)
        delta = top(c, {c.at(i): o[i] for i in (1, 4, 6)})
        return all([p.ends(D=D, delta=delta) for p in c.p.values()]) and c.run(M2, [1, 3, 4, 6, 7], [2, 4, 6], 3, run=D)

    def in_turns(net):
        c = Com(net)
        n = c.v["formats"][1]["n"]
        y = {i: c.ask(i, M1, J=[nu for nu in range(n) if (nu - i) % 7 < 3]) for i in every}
        c.yes([5, 6, 7], M1)
        return c.signs(M1, words(c.v, 1, y), c.tokens([5, 6, 7], M1))

    def two_rounds(net, variant):
        c = Com(net, 7, 2, 5, gs=(1, 3), variant=variant)
        c.yes([1, 3, 4, 6, 7], M1)
        if variant == "first":
            return c.signs(M1, c.out(M1, [1, 2, 4, 5, 6], 3, tokens=sorted(c.tokens([1, 3, 4, 6, 7], M1).items())))
        t = {d: c.p[d].tags(name=c.name, M=M1) for d in (1, 3, 4, 6, 7)}
        return c.signs(M1, words(c.v, 3, {i: c.ask(i, M1, 3, tags=[(d, t[d][i]) for d in t if d != i]) for i in (1, 2, 4, 5, 6)}))

    def with_vouchers(net):
        c = Com(net, vouched=True)
        t = {d: c.p[d].vouch(name=c.name, M=M1, g=1) for d in (1, 2, 3)}
        c.yes([4, 5, 6], M1)
        return c.signs(M1, words(c.v, 1, {i: c.ask(i, M1, vecs=c.vecs(M1), vouched=[(d, t[d][i]) for d in t]) for i in (4, 5, 6)}), c.tokens([4, 5, 6], M1))

    def restarted(net):
        c = Com(net, gs=(1, 2), made=True, majority=True)
        ok = c.generate() and User(net, c.want).adopt(pub=c.pub, reports=c.reports()) == c.pub["pk"]
        before = c.ask(4, M1, 2)
        [(p.restart(), p.load(name=c.name, pub=c.pub)) for p in c.p.values()]
        return ok and before == c.ask(4, M1, 2) and c.run(M1, [2, 4, 5, 7], [1, 6, 7], 2)

    def reshared(net):
        c = running(net, moves=True)
        d = move(c, (), olds=(2, 4, 6), fresh=True, values=dict(T=4, formats=values(c.v["list"], 2, 4, (1, 2, 3), P=c.P)["formats"]))
        [p.settle() for p in (*c.p.values(), *d.p.values())]
        D, _, ok = d.extend((1, 2, 3))
        ok = ok and User(net, d.v, c.v).adopt(pub=d.pub, word=c.dealer.word, chain=c.chain, sigs=d.sigs) == c.pub["pk"]
        return ok and c.ask(1, M1) is None and d.run(M1, [1, 2, 5, 6], [2, 3, 4, 7], 2, run=D)

    def beside_liars(net, **kw):
        c = Com(net, 7, 2, 3, gs=(1, 2), **kw)
        c.yes(every, M1)
        req = c.req(M1, 2)
        r = [p.reply(req) for p in c.p.values()]
        b = c.v["formats"][2]["b"]
        for n, body in ((0, ([y ^ 2 ** (b - 1) * (nu == 3) ^ 2 ** 250 for nu, y in enumerate(r[0][1][0])], r[0][1][1], b)), (1, (r[1][1][0], bytes(32), b))):
            r[n] = (n + 1, body, sealed(net, c.p[n + 1].colink, req, body))
        sig, named = seek(c, r, req)
        return verify(c.pub["pk"], M1, sig) and named == ([1] if kw else [1, 2])

    def apart(net, made):
        c = Com(net, 5, 2, 6, apart=9, gs=(2,), made=made)
        said = dict(reports=c.generate() and c.reports()) if made else dict(word=c.dealer.word)
        return User(net, c.want).adopt(pub=c.pub, **said) == c.pub["pk"] and c.run(M1, [1, 2, 4, 5], [1, 2, 4, 6, 8, 9], 2)

    def vouched_run(net):
        c = running(net, vouched=True, form="named")
        (D, _, ok), S = c.extend((1, 2, 3)), (2, 4, 6)
        t = {d: c.p[d].vouch(name=c.name, M=M1, g=2, S=S, run=D) for d in (1, 2, 3)}
        c.yes(S, M1, S)
        return ok and c.signs(M1, words(c.v, 2, {i: c.ask(i, M1, 2, S, run=D, vecs=c.vecs(M1, 2, S), vouched=[(d, t[d][i]) for d in t]) for i in (4, 5, 6, 7)}), c.tokens(S, M1, S))

    def in_subsets(net):
        c = Com(net, masked=True)
        return c.run(M1, every, [2, 5, 6], subsets=turns(c, 3))

    return (lambda net: Com(net, 25, 8, 17, range(1, 9), gs=(9,), W={9: 10874292}).run(M1, range(5, 22), range(2, 19), 9),
            lambda net: Com(net, gs=(1, 5)).run(M2, every, [1, 5, 7], 5), lambda net: Com(net, 7, 2, 5, gs=(3,), form="named").run(M1, [1, 2, 3, 6, 7], [1, 3, 4, 5, 7], 3, (1, 3, 4, 5, 7)),
            lambda net: Com(net, gs=(1, 3), a=2).run(M1, [1, 2, 3, 5, 6, 7], [3, 4, 5], 3), at_(apart, made=False), at_(apart, made=True), vouched_run,
            lambda net: Com(net, variant="open").run(M1, [2, 4, 7], [2, 4, 7]), after_run, at_(after_run, seeded=True), after_extraction, in_turns, in_subsets,
            at_(two_rounds, variant="first"), at_(two_rounds, variant="tags"), with_vouchers, restarted, reshared, beside_liars, at_(beside_liars, variant="checked"))


def free_fields(net):
    """False deals move an honest answer by a known amount, up to flooding and the shift of G2."""
    c = running(net, long=True)
    D, junk = c.desc((1, 4, 6)), draw(DIM, c.P, "junk")
    sent = c.deals(D, [4, 6])
    c.p[3].receive(D=D, deals=c.mail(sent, 3) | {1: c.forged(D, 1, 3, junk)})
    x, vecs, y = c.v["formats"][2], c.vecs(M1, 2), c.lift(c.ask(3, M1, 2, run=D), 2)
    bar, forms = scales(c.out(M1, [3, 4, 5]), c.v, 2, x), {0: c.form(3), 1: plus(c.P, c.version(D, 4, sent[4], 1, 3), c.version(D, 6, sent[6], 1, 3), (0, junk))}
    miss = [(y[nu] - sum(t * bar[nu][j] + dot(vecs[nu][j], u, c.P) for j, (t, u) in forms.items())) % c.P for nu in y]
    return forms[1][0] == gap(1, [c.at(1), c.at(2)], c.at(3)) % c.P and all(min(m, c.P - m) <= x["flood"] + gamma(c.v, 2) * c.v["err"] for m in miss)

A = (("along the lists", "a dealer deals on the links of its caller, along its list: the key", [other_list]),
     ("one deal", "one whole deal, on the link of the dealer: an honest party is named; the key", [at_(false_deal, how="whole"), at_(false_deal, how="pairs")]),
     ("own name", "the party forms the name: an honest party is named", [crossed]),
     ("name equal", "the dealer's copy of the name is equal: a forgery", [two_numbers]),
     ("origin", "the name covers the origin: a user takes a key of another origin", [at_(adopt, how="origin")]),
     ("no token key", "holders of separate committees get no token key: a forgery", [token_keys]),
     ("all stored", "the dealer's word waits for all parties: a user takes a key that stalls", [at_(lost_deal, how="dealt")]),
     ("user all", "a user waits for reports of all parties: the same", [at_(lost_deal, how="made")]),
     ("origin unused, join once, origin at the store", "an unused origin at the join, one join for it, or an unused origin at the store: a key that a user took loads no more", [shared_keys]),
     ("join once, origin at the store", "one join for an origin, or an unused origin at the store, at two runs that overlap: the same", [both_open]),
     ("majority fits", "a protocol for a majority fits the bound: the key, on one list and on two", [at_(protocol, how="half"), at_(protocol, how="both")]),
     ("caller", "f, T, the list and the errors come from the caller: the key, a forgery, the key, the key", [at_(named_values, how=h) for h in ("f", "T", "list", "errors")]),
     ("string", "the reference string comes from the caller: the key", [at_(protocol, how="string")]), ("all run", "all parties of the list run: the key", [at_(protocol, how="members")]),
     ("build", "the own build, in key generation and after a restart: the key; a forgery", [at_(protocol, how="build"), at_(reload, how="build")]),
     ("listed once", "the list names distinct parties: the key", [at_(careless, how="twice")]),
     ("at most 255", "N is at most 255: a forgery", [at_(careless, how="256")]), ("f under T", "f lies under T: a forgery", [at_(careless, how="T")]),
     ("open at the edge", "no wrap at f = T - 1 only: one approval signs", [at_(careless, how="open")]), ("named on the wrap", "the named form on the wrap only: a forgery", [at_(careless, how="named")]),
     ("apart on tokens", "separate committees on the wrap only: a forgery", [at_(careless, how="apart")]), ("one power", "runs at a = 1 only: honest runs fail", [at_(careless, how="power")]),
     ("flood", "the bound on flooding: the key, at 64 of 128", [at_(careless, how="flood")]), ("flood, third bound", "both bounds on flooding: the key", [at_(careless, how="none")]),
     ("bound", "the party forms B': the key, at 64 of 128", [at_(careless, how="bound")]), ("b fits", "the length of a value: honest runs fail", [at_(careless, how="b")]),
     ("p0 prime", "p0 is prime: the same", [at_(careless, how="p0")]), ("n covers", "the polynomials cover the output: the same", [at_(careless, how="n")]),
     ("noise key", "a fresh key for noise: the key", [guessed_noise]), ("hash at load", "public data hash to the stored name: a forgery", [at_(reload, how="data")]),
     ("user values", "a user compares the values: it takes a false key", [at_(adopt, how="list")]), ("user word", "it tests the dealer's word: the same", [at_(adopt, how="word")]),
     ("user count", "it counts distinct parties: the same", [at_(adopt, how="count")]), ("user range", "their indices lie in the lists: the same", [at_(adopt, how="range")]),
     ("user hash", "it forms the name: the same", [at_(adopt, how="hash")]))
B = (("own index", "the own index from the record: the key, in masked turns", [borrowed]), ("format fields", "the fields of a format from the record: the key", [fields]),
     ("S rises", "S rises: a forgery", [at_(bad_set, S=(1, 1, 2, 2))]), ("S size", "S has T members: a forgery", [at_(bad_set, S=(1, 2))]), ("S in token", "tokens read S: a forgery", [harvest]),
     ("holder mu", "a holder forms mu: a forgery with no wrap", [raw_mu]), ("own evaluation", "a holder evaluates: the key", [brought]),
     ("circuit T", "the circuit reads T from the record: a forgery", [small_T]), ("l in label, h in label", "noise reads l or h: the key", [at_(noise, how="message")]),
     ("l in label", "noise reads l, in masked turns: the key", [three_subsets]),
     ("h in label, build", "noise reads h, or the build is tested: the key", [at_(reload, how="noise")]), ("noise by place", "noise goes by the polynomial: the key", [at_(noise, how="place")]),
     ("index in label", "noise reads the index: the key, from two clones", [at_(noise, how="clone")]),
     ("cache name", "kept ciphertexts go by the name: a forgery", [at_(other_key, how="cache")]), ("cache S", "they go by S: honest runs fail", [stale_cache]),
     ("approval", "a token needs an approval: a forgery", [at_(stolen_token, how="none")]), ("approval name", "it names the key: a forgery", [at_(other_key, how="approval")]),
     ("approval set", "it names S: a forgery", [at_(stolen_token, how="set")]), ("approver mu", "an approver forms mu: a forgery", [at_(stolen_token, how="mu")]),
     ("sender link", "replies come on the link of the index: an honest party is named", [at_(framed, how="link")]), ("reply names request", "the link names the request: the same", [at_(framed, how="replay")]),
     ("reply names J, J rises", "the link names J, or J rises: the same", [at_(framed, how="order")]), ("search one list", "no search on two lists: the same", [at_(framed, how="lists")]),
     ("token from l", "the token under the tag is on the request: the same", [at_(framed, how="crossed")]),
     ("approver tr", "an approver holds the hash of the key: the same", [at_(framed, how="tr")]), ("holder mu", "a holder forms mu, under the wrap: the same", [at_(framed, how="mu")]),
     ("all replied", "names only if all have replied: the same", [at_(framed, how="silent")]), ("dealt shares", "names on dealt shares only: the same", [at_(framed, how="run")]),
     ("search unmasked", "no search on masked turns: the same", [at_(framed, how="masked")]), ("whole J", "it asks for all polynomials: the same", [at_(framed, how="parts")]),
     ("W formed", "names only if W is formed: the same", [at_(framed, how="W")]),
     ("verify", "Algorithm 8: a false output", [at_(framed, how="verify")]))
idle = [("once", "one deal for an origin, at the dealer", [at_(asked_again, how="done"), at_(asked_again, how="lost")]),
        ("own place", "the place in the list", [swapped]), ("origin unused", "an unused origin at the join, beside one join", [again, shared_keys]),
        ("join once", "one join for an origin, beside the tests on an unused origin", [rejoined, both_open]), ("origin at the store", "an unused origin at the store, beside one join", [both_open]),
        ("origin unused, join once", "an unused origin at the join and one join, beside the test at the store", [shared_keys]),
        ("third bound", "the third bound of Lemma 2, beside the bound on flooding", [at_(careless, how="none")]), ("S range", "the range of S", [at_(bad_set, S=(1, 2, 300))]), ("h in label", "h in the label, beside l", [at_(noise, how="message"), at_(reload, how="noise")]),
        ("J rises", "the order of J, beside the tag", [at_(framed, how="order")]), ("reply names J", "J in the tag, beside its order", [at_(framed, how="order")]),
        ("holder format, approver format", "the format of M'", [unformatted]), ("token set", "the tests on S at an approver", [at_(stolen_token, how="holds")])]

C = (("pair key", "deals under the key of the pair: the key", [at_(fraction, how="network")]), ("seal tag", "the tag of the seal: the key", [at_(fraction, how="flip")]),
     ("key reads D", "the key of a deal reads the description: the key", [at_(fraction, how="D")]), ("key reads ends", "it reads sender and receiver: the key", [at_(fraction, how="ends")]),
     ("key reads j", "it reads j: the key", [at_(fraction, how="j")]), ("fresh bytes", "the dealer draws the 32 bytes: the key", [at_(dealt, how="bytes")]),
     ("A rises", "A rises: the key", [at_(fraction, how="repeat")]), ("A size", "A has f + 1 members: the key, at 42 of 72", [at_(lone, how="A")]),
     ("each member", "a deal from each member: the key, in a run and in an extraction", [at_(fraction, how="member"), at_(extracted, how="member")]),
     ("own deal", "the own deal from memory: the key", [at_(fraction, how="own")]), ("deal degree", "the degree from the record: the key", [at_(dealt, how="degree")]),
     ("receiver node", "nodes from the record: the key", [far_node]), ("fresh coins", "fresh coins: the key", [at_(dealt, how="coins")]),
     ("seed reads j", "a seed reads j: the key", [at_(dealt, how="seed")]), ("never replaced", "a stored run stays: honest runs fail", [replaced]),
     ("all deal", "all N deal in an extraction: the key", [at_(extracted, how="few")]), ("matrix", "the matrix is formed: the key", [at_(extracted, how="matrix")]))
D = (("variant", "the variant from the record: a forgery", [wrong_variant]), ("holder approval", "with no wrap a holder needs an approval: a forgery", [unapproved]),
     ("tokens rise", "tokens of distinct parties: a forgery", [first_round]), ("tags distinct", "tags of distinct parties: a forgery", [at_(tagged, how="repeat")]),
     ("tag ends", "a tag reads sender and receiver: a forgery", [at_(tagged, how="ends")]), ("tag message", "it reads the message: a forgery", [at_(tagged, how="message")]),
     ("tag approval", "it needs an approval: a forgery", [at_(tagged, how="approval")]),
     ("subset rises", "a subset rises: the key", [at_(masked, how="repeat")]),
     ("subset size", "it has f + 1 members: the key, at 42 of 72", [at_(lone, how="subset")]),
     ("masks read subsets", "masks read the subsets: the key", [at_(masked, how="two")]),
     ("vouchers distinct", "distinct vouchers: the key", [at_(vouching, how="repeat")]), ("vouch request", "they name the request: a forgery with no wrap", [at_(vouching, how="request")]),
     ("voucher evaluates", "a voucher evaluates: the key", [at_(vouching, how="hash")]),
     ("old approve", "old parties approve the new values: the key", [at_(moved, how="strangers")]), ("old fixed", "fixed data from the record, over 16 runs that never count: a forgery", [sliced]),
     ("old fixed, new fixed, log fixed", "in one run, fixed data from the record, or tested at a new party or in the log: a forgery", [at_(moved, how="fixed")]),
     ("flood", "the bound on flooding in a resharing: the key, at 64 of 128", [at_(moved, how="flood")]), ("old stay, new stay, log stay", "the other values stay, at old parties, at new parties or in the log: the same", [at_(moved, how="errors")]),
     ("old fixed, log fixed", "fixed data from the record, or tested in the log: the key is lost", [at_(lost, how="fixed")]),
     ("old stay, log stay", "the other values stay, at old parties or in the log: the same", [at_(lost, how="values")]),
     ("apart stays", "separate committees do not move: the key is lost", [at_(lost, how="apart")]), ("T sign", "an output counts on T signers: the same", [at_(lost, how="log")]),
     ("leave late", "a party leaves once an output counts: the same", [at_(lost, how="early")]),
     ("same description", "an output of the own description is awaited: the same", [at_(lost, how="twin")]), ("old commitments", "shares open the commitments of the old epoch: the same", [at_(lost, how="opening")]),
     ("announced", "announcements are tested: a key that stalls, at the set-up; the key, in a move", [at_(lost, how="keys"), at_(stolen_keys, how="swap")]),
     ("fresh log", "an old party joins on a fresh view of the log: the key", [at_(stolen_keys, how="stale")]),
     ("user moved", "a user knows that the key has moved: it takes a false key", [at_(late_user, how="reports")]), ("user first, user stay", "it compares the values of the set-up, or those that stay: the same", [at_(late_user, how="set-up")]),
     ("user chain", "it tests the chain: the same", [at_(late_user, how="chain")]),
     ("give up late", "a party gives up once a successor counts: the key", [at_(given_up, how="never"), at_(given_up, how="late")]),
     ("give up", "a party gives up an output that cannot count: the key", [at_(given_up, how="keeps")]), ("erase link", "it erases the key of the dealer's link: the key", [at_(replayed, how="link")]),
     ("output counts", "a new party joins a move only once its output counts: the key", [orphan]),
     ("new label", "a new label: a forgery", [at_(moved, how="label")]),
     *(("erase " + x, "erasure of %s: %s" % (t, "a forgery" if x == "K" else "the key"), [at_(late_read, how=x)])
       for x, t in dict(shares="dealt shares", runs="shares of runs", deals="own deals", pairs="pair keys", K="the token key", noise="keys for noise").items()))
idle += [("keep origins", "the used origins after a move, beside the erased link", [at_(replayed, how="take")]), ("own keys", "the own keys at a load", [at_(lost, how="keys")]), ("in A", "the dealer in A", [at_(fraction, how="outside")]), ("run approved", "the approval of a run", [at_(fraction, how="unapproved")]),
         ("run width", "the listed width", [at_(fraction, how="width")]), ("new noise key", "a new key for noise", [copies]),
         ("subset holds it", "answers for own subsets only", [at_(masked, how="outside")]),
         ("A range", "the range of A", [at_(fraction, how="ghost"), at_(fraction, how="sealed")]), ("subset range", "the range of a subset", [at_(masked, how="ghost")]),
         ("new fixed", "the test of fixed data at a new party, beside the old record", [at_(moved, how="fixed")]), ("new stay", "the values that stay at a new party, beside old parties", [at_(moved, how="errors")]),
         ("old stay", "the values that stay at old parties, beside the log", [at_(lost, how="values")]),
         ("old stay, new stay", "the values that stay at old and at new parties, beside the log", [at_(moved, how="errors")]),
         ("log fixed", "the test of fixed data in the log, beside the old record", [at_(lost, how="fixed"), at_(moved, how="fixed")]), ("log stay", "the values that stay in the log, beside old parties", [at_(lost, how="values")]),
         ("user first", "the values of the set-up at a user, beside those that stay", [at_(late_user, how="set-up")]), ("user stay", "the values that stay at a user, beside those of the set-up", [at_(late_user, how="set-up")]),
         ("erase twins", "the erasure of a second output, beside giving up on a successor", [at_(given_up, how="twin")])]

controls(check, A + B + C + D, idle, honest(), World)
check("free fields: false deals move an honest answer by a known amount, within the bound", all(free_fields(World(s)) for s in range(3)))
check("free fields: mixed versions in an extraction leave the key free", all(mixed(World(s)) for s in range(3)))
print("rows %d, plays %d, idle rows %d" % (len(A + B + C + D), sum(len(r[2]) for r in A + B + C + D), len(idle)))
print(f"{len(failed)} checks failed")
sys.exit(1 if failed else 0)
