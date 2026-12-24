"""The coordinator of generic_inputs_toy.py, and what counts as a win."""
from _generic_moves import *

M1, M2 = b"\0\0one", b"\0\0two"


class Key:
    """An epoch as the coordinator holds it."""

    def __init__(K, net, p, d, links): K.net, K.p, K.d, K.links, K.data, K.first = net, p, d, links, links[-1]["data"], links[0]["data"]
    words, dealer = (), None
    back = property(lambda K: [x["data"] for x in K.links])
    name = property(lambda K: H(K.data))
    good = property(lambda K: [i for i, h in K.p.items() if not h.corrupt])
    bad = property(lambda K: [i for i, h in K.p.items() if h.corrupt])
    def l(K, M, S=None): return dict(name=K.name, M=M) | ({} if S is None else dict(S=tuple(S)))

    def ask(K, who, M, S=None, approve=True, **more):
        for i in who:
            if approve:
                K.p[i].approve(K.name, M, None if S is None else tuple(S))
        return [a for i in who if (a := K.p[i].partial(l=K.l(M, S), **more))]

    def signs(K, who, M, S=None, J=None, **more):
        sig = (J or watcher(K)).combine(l=K.l(M, S), answers=K.ask(who, M, S, **more), links=K.links, **more)
        return sig is not None and K.net.verify(K.first["fixed"]["pk"], M, sig)


def hosts(net, at, C):
    net.who = getattr(net, "who", {})
    p = {i: Outsider(net, "party", i in C) for i in at}
    net.who.update({h.id: h for h in p.values()})
    return p


def describe(net, p, T, form="plain", fmt="long", dealer=None, **more):
    d = dict(kind="setup", num=1, dealer=dealer and dealer.open(), crs=None if dealer else net.string(net.rng.bytes(32)), N=6, T=T, form=form, fmt=fmt, err=8, build="std", servers=(), list=tuple((i, h.id) for i, h in p.items())) | more
    return dict(flood=sizes(net, d)[2]) | d


def born(net, T, at, C, form="plain", fmt="long", how="dealt", p=None, dealer=None, to=None, guarded=True, change=None, d=None, end=True, **more):
    """A set-up. to: the parties that the result reaches. change: what the network does to public data. end: words are given and confirmed. Gives None if an honest party refuses."""
    p = p or hosts(net, at, C)
    dealer = dealer or (Dealer(net, "dealer", not guarded) if how == "dealt" else None)
    d = d or describe(net, p, T, form, fmt, dealer, **more)
    anns = net.show([h.draw(word=d) for h in p.values()])
    if None in anns:
        return None
    if dealer:
        out = dealer.deal(word=d, anns=anns)
        if not out:
            return None
        data = out[min(out)]["data"]
        got = {i: p[i].take(**(out[i] | (dict(data=change(data)) if change and not p[i].corrupt else {}))) for i in to or p}
    else:
        out = function(net, [x for h in p.values() if (x := h.generate(run=H(d), anns=anns))] or [None], guarded)
        if not out:
            return None
        data, got = out[0], {i: p[i].generated(run=H(d), box=out[1][i]) for i in to or p}
    K = Key(net, p, d, [dict(data=data)])
    K.dealer, K.got, K.out = dealer, got, out
    if end:
        finish(K)
    return K if None not in got.values() else None


def finish(K, who=None):
    K.words = [K.dealer.publish(run=H(K.d), hashes=K.got)] if K.dealer else [h.report(name=K.name) for h in K.p.values()]
    return [K.p[i].confirm(name=K.name, words=K.words) for i in who or K.p]


def reboot(K, h, data=None, view=None):
    h.restart()
    return h.load(name=K.name, data=data or K.data, first=K.first, log=K.net.log[:view])


def free(h, g=None):
    """A machine that the cheaters held is set free. Gives the honest party that it is now. g: the party under the next identity.
    If it keeps its identity, the plays use only words that the cheaters signed before."""
    net, keeps = h.net, Party(h.net, "host").keeps
    g = g or hosts(net, (0,), ())[0]
    if not keeps("an empty store"):
        g.store = h.store
    if not keeps("a new identity"):
        g.idsk, g.id = h.idsk, h.id
        net.who[g.id] = g
    return g


def lose(h):
    """The store of an honest party is lost, or set back to a time before its first draw. Gives the party that the machine is now."""
    g = hosts(h.net, (0,), ())[0]
    if not Party(h.net, "host").keeps("a new identity after a lost store"):
        g.idsk, g.id = h.idsk, h.id
        h.net.who[g.id] = g
    return g


def listed(p): return tuple((i, h.id) for i, h in p.items())


def watcher(K, build="std"):
    J = Outsider(K.net, "judge", build=build)
    J.store["anchor"][H(K.first["fixed"]["origin"])] = H(K.first)
    return J


def learns(K, U, who=None, name=None, back=None, word=None, **more):
    """An outsider takes a name from the parties of K."""
    o, nonce = H(K.first["fixed"]["origin"]), U.ask()
    words = [(K.p[i].id, K.p[i].net.sign(K.p[i].idsk, "tell", o, name or K.name, nonce) if K.p[i].corrupt else K.p[i].tell(origin=o, nonce=nonce), nonce) for i in who or K.p]
    word = dict(origin=o, T=K.data["T"], list=tuple((i, h.id) for i, h in K.p.items())) | (word or {})
    return U.learn(word=word, name=name or K.name, words=words + more.pop("words", []), back=back or K.back, first=more.pop("first", K.words), **more)


def plan(K, p, T, num=1, learn=True):
    d = dict(kind="move", old=K.name, num=num, T=T, list=tuple((i, h.id) for i, h in p.items()))
    for h in p.values():
        if learn and H(K.first["fixed"]["origin"]) not in h.store["anchor"]:
            learns(K, h)
    return d, K.net.show([h.draw(word=d, old=K.back) for h in p.values()])


def joins(K, i, word, anns, seats, log=None, first=None, marked=False, **more):
    """log: an old view. first: other data of a set-up. marked: the nonce is in the log already."""
    if not marked:
        K.net.log.append(K.p[i].mark(anns=anns))
    return K.p[i].join(word=word, anns=anns, seats=tuple(seats), log=K.net.log if log is None else log, first=first or K.first, **more)


def run(K, p, d, anns, seats, words=None, sign=True, swap=None, **more):
    """A run of the function. words: other descriptions that callers approved. Gives the output as an epoch, with the signatures that came."""
    net, more = K.net, more | (dict(d=swap) if swap else {})
    if None in anns:
        return None
    ins = [joins(K, i, (words or {}).get(i, d), anns, seats, **more) for i in sorted(seats, key=lambda i: not K.p[i].corrupt)]
    out = None not in ins and function(net, ins)
    if not out:
        return None
    B = Key(net, p, d, K.links + [dict(data=out[0], sigs=[])])
    B.boxes = out[1]
    if sign:
        B.links[-1]["sigs"] = [x for i in sorted(set(seats)) if (x := K.p[i].sign_output(run=(d["old"], d["num"]), box=out[1][i]))]
    return B


def post(B, **more): B.net.log.append(dict(kind="output", old=B.data["prev"], num=B.data["num"], name=B.name, data=B.data, sigs=B.links[-1]["sigs"]) | more)
def shut(K, num, who, as_num=None): K.net.log.append(dict(kind="close", old=K.name, num=as_num or num, sigs=[K.p[i].sign_close(word=(K.name, num)) for i in who]))
def see(K, *groups): [h.see(first=K.first, log=K.net.log) for p in groups for h in p.values()]
def accept(B, who=None): return [B.p[i].accept(run=H(B.d), links=B.links) for i in who or B.p]


def move(K, p, T, num=1, seats=None):
    """An honest resharing to its end."""
    d, anns = plan(K, p, T, num)
    B = run(K, p, d, anns, seats or sorted(K.p)[:K.data["T"]])
    if B:
        post(B), accept(B), see(K, p, K.p)
    return B


def over(K, q, sks, k):
    """Cheaters who hold T signing keys of a set-up that no honest party confirmed sign a move to the list q, on shares of k."""
    net, T = K.net, K.data["T"]
    e, anns = plan(K, q, T, learn=False)
    data = share_out(net, K.first["fixed"], k, T, tuple((i, h, a["vk"], a["ek"]) for (i, h), a in zip(e["list"], anns)), ZERO, K.name, 1)[0]
    Y = Key(net, q, e, K.links + [dict(data=data, sigs=[(i, net.sign(s, ctx(net, "outputs"), "output", H(data), i)) for i, s in sks.items()])])
    accept(Y), post(Y), see(Y, q)
    return Y


def fake(K, p, T, d=None, prev=None, same=True):
    """Public data that cheaters make under the origin of K, with a key of their own. With same they show the public key of K."""
    net, coins = K.net, K.net.rng.bytes(32)
    net.tell(coins)
    lines = tuple((i, h.id, x["ann"]["vk"], x["ann"]["ek"]) for i, h in p.items() for x in [h.drawn(H(d or K.d))])
    data, dealt = make_key(net, K.first["fixed"]["origin"], lines, coins, False)
    if prev:
        fixed = K.first["fixed"] if same else data["fixed"]
        data, dealt = share_out(net, fixed, net.cts[data["fixed"]["ct"]]["k"], T, lines, coins, prev, d["num"])
        net.guarded -= set(data["sealed"].values())
    return data, dealt


# ---- wins. The numbers must come out right. The wider test also counts one exact sum on the key, or any reading of a barred output. ----
def counted(net, M):
    for name, data in net.epochs.items():
        at, form, T = {net.who[y[1]]: y[0] for y in data["list"]}, data["fixed"]["origin"]["form"], data["T"]
        good, said = {i for h, i in at.items() if not h.corrupt}, {}
        for h, n, m, S in net.approved:
            if (n, m) == (name, M) and at.get(h) in good and (form != "pair" or S and rising(S) and len(S) >= T and set(S) <= set(at.values()) and at[h] in S):
                said.setdefault(S if form in NAMED else None, set()).add(at[h])
        if any(True if form == "plain" else A == good & set(S) if form == "pair" else len(A) >= T - (len(at) - len(good)) for S, A in said.items()):
            return True
    return False


def falls(net, wide=None):
    """The view gives the decryption key, or the output of one of these evaluations: 16 bits of the signing key, a signature under a known nonce, or one on a message that does not count as signed."""
    wide = net.wide if wide is None else wide
    if net.sums() >= (1 if wide else DIM - 1):
        return True
    for build, ct, mu in list(net.evals):
        c, M = net.cts[ct], net.mus[mu]
        if min(c["k"][0].c) in net.keyvars and (build == "bits" or not c["nonce"] or formatted(M) and not counted(net, M)):
            got, want = net.reads(build, ct, mu), c["seed"][:2] if build == "bits" else flow(2, "sig", c["seed"], mu)
            if got and (wide or want in got):
                return True
    return False


def lost(K, *epochs):
    """No epoch has T honest parties that store true shares, after all have read the log and tried each output that it holds."""
    net, k = K.net, [K.net.num(x) for x in K.net.cts[K.first["fixed"]["ct"]]["k"]]
    [learns(Y, h) for B in epochs for h in B.p.values() for Y in (K, *epochs) if H(K.d) not in h.store["anchor"]]
    if K.dealer:      # the word of a dealer serves at any time
        [h.learn_dealt(word=H(K.d), name=K.name, sig=K.dealer.store["words"].get(H(K.d)), data=K.data) for B in epochs for h in B.p.values() if H(K.d) not in h.store["anchor"]]
    for B in epochs:
        if any(x.get("data") == B.data for x in net.log if x["kind"] == "output" and x["name"] == B.name):
            [accept(B, [i]) for i in B.good if B.name not in B.p[i].store["rec"]]
    see(K, K.p, *(B.p for B in epochs))
    for B in (K, *epochs):
        at = {i: B.p[i].store["rec"][B.name]["dealt"]["keys"]["k"] for i in B.good if B.name in B.p[i].store["rec"]}
        if len(at) >= B.data["T"] and [net.num(x) for x in sum(v * lagrange(i, at) for i, v in at.items())] == k:
            return False
    return True


def named(K, verdict, who=None):
    """A verdict on an honest party, as its reader takes it for the origin of K."""
    here = Party(K.net, "reader").keeps("a verdict is read for its origin")
    return isinstance(verdict, tuple) and verdict[1] in (who or [K.p[i].id for i in K.good]) and (verdict[0] == H(K.first["fixed"]["origin"]) or not here)
