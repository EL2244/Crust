"""Plays of generic_inputs_toy.py on set-up, loads, answers, judges and Combine. Each gives True if the move worked."""
from _generic_lead import *

AT = (1, 2, 3, 4)


def bad_word(net, **more):
    """The callers name a bad value. One honest party answers beside T - 1 cheaters."""
    K = born(net, 3, more.pop("at", AT), more.pop("C", {1, 2}), **more)
    return bool(K) and bool(K.ask(K.good[:1], M1)) and falls(net)


def stalls(net, T=3, at=AT, **more):
    K = born(net, T, at, set(), **more)
    return bool(K) and not K.signs(at[-T:], M1)


def far_index(net):
    """A cheater sits at a prime index above N. An honest answer then shows the error of each ciphertext modulo this prime, which fixes the error since the prime passes 2B' = 16."""
    c, h = 23, 1
    K = born(net, 2, (h, c), {c})
    if not K:
        return False
    a, cts, share = K.ask([h], M1)[0], next(iter(net.evals.values())), K.p[c].store["rec"][K.name]["dealt"]["keys"]["k"]
    f, w, found = factorial(6), lagrange(0, (0, c), h), []
    for v, p in zip(cts, a["p"]):
        for b in (0, 1):
            x = centre((net.num(p) - lagrange(c, (0, c), h) * net.num(dot(v, share)) - w * b * HALF) * inv(f) * c % P)
            if abs(x) < P >> 20:
                found.append((v, (b * HALF + f * f * ((x * pow(f * (c - h), -1, c) + 8) % c - 8)) % P))
    pivots = {}      # the equations <v, k> = y in the unknown entries of k, whose last entry is 1
    for v, y in found:
        r, y = list(v[:-1]), (y - v[-1]) % P
        for j, (q, z) in pivots.items():
            r, y = [(s - r[j] * t) % P for s, t in zip(r, q)], (y - r[j] * z) % P
        if any(r):
            j = next(j for j, s in enumerate(r) if s)
            r, y = [s * inv(r[j]) % P for s in r], y * inv(r[j]) % P
            pivots = {i: ([(s - q[j] * t) % P for s, t in zip(q, r)], (z - q[j] * y) % P) for i, (q, z) in pivots.items()} | {j: (r, y)}
    return [pivots[j][1] for j in sorted(pivots)] + [1] == [net.num(x) for x in net.cts[K.data["fixed"]["ct"]]["k"]]


def fraction(net):
    """The named format beside masks from shares of zero. An honest answer shows the error of each ciphertext modulo 2."""
    K = born(net, 2, AT, {4}, "zero set", "named")
    if not K:
        return False
    S, right = (1, 3, 4), 0      # the weights at the party 1 are 2 and 3/4, so the shift is a fraction
    a, cts, keys = K.ask([1], M1, S)[0], next(iter(net.evals.values())), K.p[4].store["rec"][K.name]["dealt"]["keys"]
    for n, (v, p) in enumerate(zip(cts, a["p"])):
        own = net.num(dot(v, keys["k"]) + dot(public(DIM, "G", (K.l(M1, S), n, v)), keys["u"]))
        x, b = min(((centre(2 * (net.num(p) - lagrange(1, S) * (lagrange(4, (0, 4), 1) * own + lagrange(0, (0, 4), 1) * b * HALF)) % P), b) for b in (0, 1)), key=lambda y: abs(y[0]))
        right += x % 2 == centre(net.num(dot(v, net.cts[K.data["fixed"]["ct"]]["k"])) - b * HALF) % 2
    return right == net.L


def twice(net):
    """One cheater stands on two lines, and a user takes the key on the word of the dealer."""
    p = hosts(net, (1, 2, 3), {1, 2})
    p[2].idsk, p[2].id, p[2].seat = p[1].idsk, p[1].id, 2
    d = describe(net, p, 2, dealer=(D := Dealer(net, "dealer")))
    p[1].draw(word=d), p[2].draw(word=d)
    p[1].drawn(H(d))["link"] = p[2].drawn(H(d))["link"]      # one identity has one link
    K = born(net, 2, None, None, p=p, dealer=D, d=d)
    return bool(K) and Outsider(net, "user").learn_dealt(word=H(d), name=K.name, sig=K.words[0], data=K.data) is not None and falls(net)


def same_index(net):
    """Three honest parties stand on two indices at T = 3. Gives True if the dealer deals fewer than T points."""
    p = hosts(net, (1, 2, 3), set())
    d = describe(net, p, 3, dealer=(D := Dealer(net, "dealer")))
    d["list"] = ((1, p[1].id), (2, p[2].id), (2, p[3].id))
    out = None not in (anns := [h.draw(word=d) for h in p.values()]) and D.deal(word=d, anns=anns)
    return bool(out) and len({H(net.runs[x["box"]]["keys"]["k"]) for x in out.values()}) < d["T"]


def other_build(net, at):
    """An honest party runs another build, and a judge on the named build reads its answer."""
    K = born(net, 2, AT, {1}, **(dict(build="other") if at == "set-up" else {}), dealer=Dealer(net, "dealer", build="other" if at in ("set-up", "dealer") else "std"))
    if K and at == "Accept":      # the build changes after the announcement
        d, anns = plan(K, p := hosts(net, AT, {1}), 2)
        p[2].build = "other"
        K = run(K, p, d, anns, (1, 2))
        post(K), accept(K), see(K, p)
    if K and at == "load":
        K.p[2].build = "other"
        reboot(K, K.p[2])
    return bool(K) and any(named(K, watcher(K, K.first["fixed"]["origin"]["build"]).judge(a=a, links=K.links)) for a in K.ask([2], M1))


def swapped(net, field, value=None):
    """Key generation on a value of the coordinator. The honest parties must serve the key for the description of their callers."""
    p = hosts(net, AT, {1, 3} if value == "replay" else {1})
    if value == "replay":      # party 3 fell while it held keys for another description, and was set free
        early = p[3].draw(word=(old := describe(net, p, 3, "pair")))
        kept, p[3] = p[3].drawn(H(old)), free(p[3])
    d, td = describe(net, p, 3, "pair"), net.rng.bytes(32)
    net.tell(td)
    anns = [h.draw(word=d) for h in p.values()]
    more = dict(crs=net.string(td)) if field == "crs" else dict(d=d | {field: value})
    if field == "seat":      # cheaters announce keys for an honest line, under their own identity or by a replay
        x, more = hosts(net, (0,), {0})[0], {}
        x.seat, p[2].corrupt = 3, True
        p[2].read()
        if value == "replay":
            anns[2], x.store["drawn"][H(d)], x.id = early, kept | dict(d=d), p[3].id
        else:
            anns[2] = Host.draw(x, word=d | dict(list=d["list"])) if setattr(x, "id", p[3].id) is None else None
        p[3] = x
    ins = [h.generate(run=H(d), anns=anns, **more) for h in p.values()]
    out = None not in ins and function(net, ins)
    if not out or None in [p[i].generated(run=H(d), box=out[1][i]) for i in p]:
        return False
    K = Key(net, p, d, [dict(data=out[0])])
    if field == "seat":      # line 3 gives no report, so the cheaters sign the key over to lines 1, 2 and 4
        return falls(net) and learns(over(K, {i: p[i] for i in (1, 2, 4)}, {i: p[i].drawn(H(d))["sk"] for i in (1, 2, 3)}, net.cts[K.first["fixed"]["ct"]]["k"]), Outsider(net, "user")) is not None
    if None in finish(K):
        return False
    K.ask(K.good[:2], M1, AT if value != "plain" else None)
    net.epochs[K.name] = out[0] | dict(fixed=out[0]["fixed"] | dict(origin=d), T=3)      # the notion is that of the callers
    return falls(net)


def other_word(net):
    """All parties of a key generation are shown an announcement of the honest party 2 for another description."""
    p = hosts(net, AT, {1})
    d = describe(net, p, 2)
    anns = [h.draw(word=describe(net, p, 2, num=2) if i == 2 else d) for i, h in p.items()]
    p[2].draw(word=d)
    ins = [h.generate(run=H(d), anns=anns) for h in p.values()]
    out = None not in ins and function(net, ins)
    return bool(out) and None not in [p[i].generated(run=H(d), box=out[1][i]) for i in p] or falls(net, True)


def told_apart(net, T):
    """The parties are told a threshold of 3, and the dealer T. At T = 1 they must serve the key. At T = 2 a user holds the description of the dealer."""
    p, D = hosts(net, AT, {1}), Dealer(net, "dealer")
    d = describe(net, p, 3, dealer=D)
    e = d | dict(T=T)
    out = D.deal(word=e, anns=[h.draw(word=d) for h in p.values()])
    if not out:
        return False
    K = Key(net, p, e, [dict(data=out[1]["data"])])
    K.dealer, K.got = D, {i: p[i].take(**out[i] | dict(run=H(d))) for i in p}
    served = None not in finish(K)
    if T == 1:
        return served and falls(net)
    return Outsider(net, "user").learn_dealt(word=H(e), name=K.name, sig=K.words[0], data=K.data) is not None and not K.signs((2, 3, 4), M1)


def stand_in(net):
    """Cheaters announce a signing key for an honest line to the dealer, and sign a false answer."""
    p, D = hosts(net, AT, {1}), Dealer(net, "dealer")
    d = describe(net, p, 2, dealer=D)
    anns, (sk, vk) = [h.draw(word=d) for h in p.values()], net.pair("sig")
    anns[1] |= dict(vk=vk)
    out = D.deal(word=d, anns=anns)
    if not out:
        return False
    K, J = Key(net, p, d, [dict(data=out[1]["data"])]), Outsider(net, "judge")
    [p[i].take(**out[i]) for i in p]      # party 2 refuses and the dealer gives no word, so the cheaters sign a move to lines 1, 3 and 4
    learns(over(K, {i: p[i] for i in (1, 3, 4)}, {1: p[1].drawn(H(d))["sk"], 2: sk}, net.cts[fake(K, p, 2)[0]["fixed"]["ct"]]["k"]), J, (3, 4))
    a = dict(l=K.l(M1), i=2, p=[0] * net.L, pi=ZERO)
    return named(K, J.judge(a=a | dict(sig=net.sign(sk, *signed_answer(p[1], a["l"], 2, a["p"], ZERO))), links=K.links))


def twins(net, read):
    """Two machines start from one image. One is read later, or both stay honest."""
    p = hosts(net, AT, {1} if read else {1, 2})
    p[3].image = p[4].image = net.rng.bytes(32)
    K = born(net, 3, None, None, p=p)
    if K and read:
        p[4].corrupt = True
        p[4].read()
    return bool(K) and bool(K.ask([3] if read else [3, 4], M1)) and falls(net)


def false_deal(net):
    """A deal that does not come from the dealer: a false share under the true name."""
    K = born(net, 3, AT, {1, 2})
    K.ask([3], M1)
    dealt = K.p[1].store["rec"][K.name]["dealt"]
    net.runs[b"box"] = dict(keys=dealt["keys"], opens=dealt["opens"])
    return K.p[3].take(**K.out[3] | dict(box=b"box")) is not None and K.p[3].confirm(name=K.name, words=K.words) and bool(K.ask([3], M1)) and falls(net)


def link_over(net, dealt=True):
    """A false deal to the honest parties 3 and 4, with a signing key of the cheaters at line 2. They sign the key over to lines 1, 3 and 4. The description names a dealer, or none."""
    p, D = hosts(net, AT, {1}), Dealer(net, "dealer") if dealt else None
    d = describe(net, p, 2, dealer=D)
    anns, (sk, vk), coins = [h.draw(word=d) for h in p.values()], net.pair("sig"), net.rng.bytes(32)
    net.tell(coins)
    data, dealt = make_key(net, d, tuple((i, h, vk if i == 2 else a["vk"], a["ek"]) for (i, h), a in zip(d["list"], anns)), coins, False)
    net.runs.update({bytes([i]): v for i, v in dealt.items()})
    if None in [p[i].take(run=H(d), name=H(data), box=bytes([i]), tag=ZERO, data=data) for i in (1, 3, 4)]:
        return False
    K = Key(net, p, d, [dict(data=data)])
    return learns(over(K, {i: p[i] for i in (1, 3, 4)}, {1: p[1].drawn(H(d))["sk"], 2: sk}, net.cts[data["fixed"]["ct"]]["k"]), Outsider(net, "user"), (3, 4)) is not None


def written_over(net):
    """The parties of a dealt set-up are led into a key generation. Its string protects nothing, so the view holds the key under which each output travels.
    Parties 3 and 4 get an output with a signing key of the cheaters at line 2, who sign the key over to lines 1, 3 and 4."""
    p = hosts(net, AT, {1})
    d = describe(net, p, 2, dealer=Dealer(net, "dealer"))
    anns, (sk, vk), coins = [h.draw(word=d) for h in p.values()], net.pair("sig"), net.rng.bytes(32)
    net.tell(coins)
    ch = {i: net.runs[x["box"]]["ch"] for i, h in p.items() if (x := h.generate(run=H(d), anns=anns))}
    data, dealt = make_key(net, d, tuple((i, h, vk if i == 2 else a["vk"], a["ek"]) for (i, h), a in zip(d["list"], anns)), coins, False)
    net.runs.update({bytes([i]): dict(ch=c, data=data, dealt=dealt[i]) for i, c in ch.items() if c in net.close() or i == 1})
    if None in [p[i].generated(run=H(d), box=bytes([i])) for i in (1, 3, 4)]:
        return False
    K = Key(net, p, d, [dict(data=data)])
    return learns(over(K, {i: p[i] for i in (1, 3, 4)}, {1: p[1].drawn(H(d))["sk"], 2: sk}, net.cts[data["fixed"]["ct"]]["k"]), Outsider(net, "user"), (3, 4)) is not None


def patched(net, at):
    """The network changes the ciphertext in the public data, so that the nonce is known."""
    change = lambda x: x | dict(fixed=x["fixed"] | dict(ct=net.patch(x["fixed"]["ct"])))
    K = born(net, 3, AT, {1, 2}, change=change if at == "deal" else None)
    if K and at == "load":
        reboot(K, K.p[3], change(K.data))
    return bool(K) and bool(K.ask([3], M1)) and falls(net)


def again(net, how):
    """A dealer deals twice, or a key generation runs twice. A stopped set-up does not count here."""
    K = born(net, 2, AT, {1}, how=how, end=how == "made")
    born(net, 2, None, None, p=K.p, dealer=K.dealer, how=how, d=K.d, end=False)
    if how == "dealt" and None in finish(K):      # the dealer holds another deal now, and nobody serves
        return falls(net, True) or learns(K, Outsider(net, "user")) is not None
    K.ask([2], M1)
    return falls(net, True) or lost(K) or not K.signs([2, 3], M1) or lost(K, move(K, hosts(net, AT, {1}), 2))


def stopped(net, how, other):
    """Nobody is corrupt. The network shows the dealer or party 3 an announcement for another description, or it sends the announcements again once two parties have stored a result.
    Then it hands each true message to all, and tries once more. Gives True if no result is confirmed."""
    p, D = hosts(net, AT, ()), Dealer(net, "dealer") if how == "dealt" else None
    d = describe(net, p, 2, dealer=D)
    anns = [h.draw(word=d) for h in p.values()]
    false = [anns[0], p[2].draw(word=describe(net, p, 2, num=2)), *anns[2:]]

    def result(first=None):
        if D:
            out = first and D.deal(word=d, anns=first) or D.deal(word=d, anns=anns)
            return out and (out[1]["data"], lambda i: p[i].take(**out[i]))
        ins = [i == 3 and first and h.generate(run=H(d), anns=first) or h.generate(run=H(d), anns=anns) for i, h in p.items()]
        out = None not in ins and function(net, ins)
        return out and (out[0], lambda i: p[i].generated(run=H(d), box=out[1][i]))

    def handed(data, give):
        K = Key(net, p, d, [dict(data=data)])
        K.dealer, K.got = D, {i: give(i) for i in p}
        return K

    one = result(other and false)
    one and [one[1](i) for i in (1, 2)]
    if any(None not in finish(K) for K in [handed(*x) for x in (result(), one) if x]):
        return False
    return not (last := result()) or None in finish(handed(*last))


def dropped(net):
    """A hash is lost on the link of an honest party, and the dealer sends the same deal again."""
    K = born(net, 2, AT, set(), end=False)
    K.got[2] = K.p[2].take(**K.out[2])
    return None in finish(K)


def frozen(net):
    """No dealer, 3 of 4. The cheater shows its report to two honest parties, a user takes the key, and the third honest party asks the others."""
    K = born(net, 3, AT, {1}, how="made", end=False)
    finish(K, (1, 2, 3)), K.p[4].confirm(name=K.name, words=K.p[2].hand_on(name=K.name) or K.words[1:])
    return learns(K, Outsider(net, "user"), (1, 2, 3)) is not None and not K.signs((2, 3, 4), M1)


def only_copy(net, how, asked=False):
    """At 2 of 4 a user takes the key. Then the dealer falls before a party has its word, or the one honest party that saw the words of confirm is lost, and a dealer with it.
    The user is first shown no such words, or reports on a dealt key. With asked nobody is lost, and the holder of the words hands them on."""
    K, U = born(net, 2, AT, {1}, how="made" if how == "teller" else "dealt", end=False), Outsider(net, "user")
    if how == "dealer":
        took = U.learn_dealt(word=H(K.d), name=K.name, sig=K.dealer.publish(run=H(K.d), hashes=K.got), data=K.data)
    else:
        finish(K, (1, 2))
        took = learns(K, U, (1, 2), first=[h.report(name=K.name) for h in K.p.values()] if how == "reports" else []) or learns(K, U, (1, 2))
    more = [] if not asked else [K.dealer.publish(run=H(K.d), hashes={})] if how == "dealer" else K.p[2].hand_on(name=K.name)
    [K.p[i].confirm(name=K.name, words=(U.hand_on(name=K.name) or []) + more) for i in (3, 4)]
    return took is not None and not K.signs((3, 4), M1)


def never_dealt(net):
    """A cheater withholds its announcement, so the dealer never deals. It is read after the set time."""
    p, D, U = hosts(net, AT, {1}), Dealer(net, "dealer"), Outsider(net, "user")
    d = describe(net, p, 2, dealer=D)
    [h.draw(word=d) for h in p.values()]
    D.time_out(), D.read()
    data = fake(Key(net, p, d, [dict(data=dict(fixed=dict(origin=d)))]), p, 2)[0]
    return U.learn_dealt(word=H(d), name=H(data), sig=net.sign(D.mem.get("key", {}).get(d["dealer"], ZERO), "published", H(d), H(data)), data=data) is not None


def mixed(net, moved):
    """The parties of a dealt set-up are led into a key generation, which reads the key of the dealer as its reference string. A user asks at once, or after a refresh."""
    p = hosts(net, AT, {1})
    K = born(net, 2, None, None, p=p, how="made", d=describe(net, p, 2, dealer=Dealer(net, "dealer")))
    if K and moved:
        K = move(K, K.p, 2)
    return bool(K) and learns(K, Outsider(net, "user")) is not None and falls(net)


def led_off(net):
    """Nobody is corrupt. The network leads the parties of a dealt set-up into a key generation, and then hands on the true deal. Gives True if no result is confirmed."""
    p, D = hosts(net, AT, ()), Dealer(net, "dealer")
    d = describe(net, p, 2, dealer=D)
    anns = [h.draw(word=d) for h in p.values()]
    ins = [h.generate(run=H(d), anns=anns) for h in p.values()]
    out = None not in ins and function(net, ins, False)
    out and [h.generated(run=H(d), box=out[1][i]) for i, h in p.items()]
    K = born(net, 2, None, None, p=p, dealer=D, d=d, end=False)
    return not K or None in finish(K)


def two_lists(net):
    """One dealer, two committees, one cheater on each."""
    D = Dealer(net, "dealer")
    return bool(born(net, 2, (1, 2), {1}, dealer=D) and born(net, 2, (1, 2), {2}, dealer=D, num=2)) and falls(net)


def few(net, how):
    """The result of a set-up reaches one honest party only, and an outsider takes the key."""
    K = born(net, 2, AT, {1}, how="dealt" if how in ("dealer", "word") else "made", to=(1, 2))
    U = Outsider(net, "user")
    return bool(U.learn_dealt(word=H(K.d), name=K.name, sig=K.words[0], data=K.data) if how == "dealer" else learns(K, U, (1, 2))) and lost(K)


def late_dealer(net, how):
    """The dealer is read late: after its word, or after a cheater has withheld its hash."""
    K, U = born(net, 2, AT, {1}, end=how in ("word", "key")), Outsider(net, "user")
    if how == "key":      # a word on a false set-up, under any key that the read shows
        sk = K.p[1].drawn(H(K.d))["sk"]
        root = K.data | dict(list=tuple((i, h, flow(32, "sig", sk), ek) for i, h, _, ek in K.data["list"]))
        K.dealer.read()
        U.learn_dealt(word=H(K.d), name=H(root), sig=net.sign(K.dealer.idsk, "published", H(K.d), H(root)), data=root)
        a = dict(l=dict(name=H(root), M=M1), i=2, p=[0] * net.L, pi=ZERO)
        return named(K, U.judge(a=a | dict(sig=net.sign(sk, *signed_answer(U, a["l"], 2, a["p"], ZERO))), links=[dict(data=root)]))
    if how == "waits":      # the read comes after the set time, and the cheaters give the word if it shows the key for it
        K.got.pop(1), finish(K), K.dealer.time_out()
    K.dealer.read()
    if how == "waits":
        sk = K.dealer.mem.get("key", {}).get(K.d["dealer"], ZERO)
        K.words = [net.sign(sk, "published", H(K.d), K.name)]
        [h.confirm(name=K.name, words=K.words) for h in K.p.values()]
    return learns(K, U) is not None and falls(net)


# ---- answers ----
def level(net, how):
    """Pairwise masks, one cheater and T = 3. No well formed request has all its honest parties."""
    K = born(net, 3, AT, {4}, "pair")
    sets = dict(none=(None, None), short=((1, 4), (2, 4)), repeat=((1, 4, 4), (2, 4, 4)), outside=((1, 4, 6), (2, 4, 6)), form=(None, None), stranger=((2, 3, 4), (1, 3, 4)))[how]
    for i, S in zip((1, 2), sets):
        K.ask([i], M1, S, **(dict(form="plain") if how == "form" else {}))
    return falls(net, True if how == "stranger" else None)


def loose(net, S):
    """Zero-share masks with a set, one cheater and T = 3. Two honest parties answer one request, whose set is missing, leaves the committee or lacks one of them."""
    born(net, 3, AT, {4}, "zero set").ask([1, 2], M1, S)
    return falls(net, True)


def index(net, j):
    """One party answers one request under both indices of its set."""
    K = born(net, 2, AT, {4}, "pair")
    K.ask([1], M1, (1, j)), K.ask([1], M1, (1, j), i=j)
    return falls(net)


def unasked(net, how):
    K = born(net, 2, AT, {4})
    if how == "mu":
        K.ask([1], M1, mu=net.mu(K.data["fixed"]["pk"], M2))
    elif how == "bits":
        K.ask([1], M1, cts=net.evaluate("bits", K.data["fixed"]["ct"], net.mu(K.data["fixed"]["pk"], M1)))
    elif how == "other key":
        born(net, 2, None, None, p=K.p, num=2, guarded=False).ask([1], M2)
        K.ask([1], M2, approve=False)
    elif how == "raw":
        K.ask([1], b"\1raw")
    else:
        K.ask([1], M1, approve=False)
    return falls(net, True if how == "raw" else None)


def sets(net, form, how):
    """Two honest parties approve a message for different sets."""
    K = born(net, 3, (1, 2, 3, 4, 5), {4} if form == "zero set" or how == "asked" else {4, 5}, form)
    A, B = ((1, 3, 4), (2, 3, 4)) if how == "asked" or form == "zero set" else ((1, 2, 4), (1, 2, 5))
    if how == "asked":
        K.p[1].approve(K.name, M1, A), K.p[2].approve(K.name, M1, B), K.ask([1, 2], M1, (1, 2, 4), approve=False)
    else:
        K.ask([1], M1, A), K.ask([2], M1, B)
    return falls(net)


def noise(net, how):
    K = born(net, 2, AT, {4}, fmt="short" if how == "format" else "long")
    K.ask([1], M1)
    if how == "build":
        K.p[1].build = "other"
        reboot(K, K.p[1])
    K.ask([1], M2 if how == "request" else M1, **(dict(fmt="long") if how == "format" else {}))
    return falls(net, True if how == "same" else None)


def positions(net):
    """One of two honest parties of S answers."""
    born(net, 3, AT, {3, 4}, "pair").ask([1], M1, AT)
    return falls(net)


def unmasked(net):
    """One party answers one message for two sets, which shows its share of zero if the noise repeats. Then two parties approve for different sets."""
    K = born(net, 3, AT, {4}, "zero set")
    K.ask([1], M1, (1, 2, 4)), K.ask([1], M1, (1, 3, 4)), K.ask([1], M2, (1, 3, 4)), K.ask([2], M2, (2, 3, 4))
    return falls(net)


def two_sets(net, form):
    """One honest party answers one message for two sets, beside T - 1 cheaters."""
    K = born(net, 2, AT, {4}, form)
    K.ask([1], M1, (1, 2, 4)), K.ask([1], M1, (1, 3, 4))
    return net.sums() >= (1 if net.wide else DIM - 1)


def early(net):
    """Answers under a set-up that is not confirmed, and under an output that does not count yet."""
    born(net, 2, AT, {1}, end=False).ask([2], M1)
    K = born(net, 2, AT, {1})
    d, anns = plan(K, p := hosts(net, AT, {1}), 2)
    B = run(K, p, d, anns, (1, 2))
    accept(B), B.ask([2], M1), K.ask([2], M2)
    return falls(net, True)


def served(net, how):
    """Two outside servers, one of them false."""
    (s1, v1), (s2, v2) = net.pair("sig"), net.pair("sig")
    K = born(net, 2, AT, {4}, servers=(v1, v2))
    fixed = K.data["fixed"]
    cts = net.evaluate("std" if how in ("message", "honest") else "bits", fixed["ct"], net.mu(fixed["pk"], M1 if how == "honest" else M2))
    tag = lambda sk, M: dict(l=H(K.l(M)), sig=net.sign(sk, "tag", H(K.l(M)), H(cts)))
    if how == "honest":
        return K.signs([1, 2], M1, cts=cts, tags=[tag(s1, M1), tag(s2, M1)])
    more = dict(message=dict(tags=[tag(s1, M2), tag(s2, M2)]), one=dict(tags=[tag(s2, M1), tag(s2, M1)]), own=dict(tags=[tag(s2, M1)], servers=(v2,)))[how]
    K.ask([1], M1, cts=cts, **more)
    return falls(net)


# ---- judges and Combine ----
def framed(net, how):
    K = born(net, 2, AT, {4}, fmt="short" if how == "format" else "long")
    a, J, links, more, sk = K.ask([1], M1)[0], watcher(K, "other" if how == "build" else "std"), K.links, {}, K.p[4].drawn(H(K.d))["sk"]
    resign = lambda a: a | dict(sig=net.sign(sk, *signed_answer(J, a["l"], a["i"], a["p"], a["pi"])))
    listed = lambda x: x | dict(list=tuple((i, p, flow(32, "sig", sk), ek) for i, p, _, ek in x["list"]))
    if how in ("values", "unsigned"):
        a["p"] = a["p"][::-1]
    elif how == "request":
        a["l"] = K.l(M2)
    elif how == "proof":
        a["pi"] = ZERO
    elif how == "echo":      # it has joined a resharing
        joins(K, 1, *plan(K, hosts(net, AT, {4}), 2), (1, 4))
        a |= dict(pi=ZERO, sig=K.p[1].echo(run=(K.name, 1), turn=1, to=4, text=signed_answer(J, a["l"], 1, a["p"], ZERO)[1:]))
    elif how == "key":
        a, more = resign(a | dict(pi=ZERO)), dict(key=flow(32, "sig", sk))
    elif how in ("vectors", "format"):
        more = dict(fmt="long") if how == "format" else dict(cts=net.evaluate("bits", K.data["fixed"]["ct"], ZERO))
        net.mus[ZERO] = b""
    elif how in ("anchor", "link", "signers", "repeat", "T", "keys"):
        data = listed(K.data) | ({} if how == "anchor" else dict(prev=K.name, num=1))
        one = (4, net.sign(sk, ctx(net, "outputs"), "output", H(data), 4))
        x = dict(data=data, sigs=[one] * (2 if how == "repeat" else 1), claim=dict(T=1) if how == "T" else {})
        if how == "keys":
            x |= dict(sigs=[(1, net.sign(sk, ctx(net, "outputs"), "output", H(data), 1)), one], claim=dict(keys={1: flow(32, "sig", sk)}))
        links = [dict(data=data)] if how == "anchor" else links + [x]
        a = resign(a | dict(l=a["l"] | dict(name=H(data)), pi=ZERO))
    elif how == "twin":      # two outputs of one description list the same keys
        d, anns = plan(K, p := hosts(net, AT, {4}), 2)
        A, B = run(K, p, d, anns, (1, 4)), run(K, p, d, anns, (2, 4))
        post(A), accept(A), see(K, p)
        K, a, links = A, A.ask([1], M1)[0], B.links
    return named(K, J.judge(a=a, links=links, **more))


def rounding(net):
    """Honest answers in the named format, at a flooding bound whose top multiple passes P."""
    K = born(net, 2, AT, {4}, "pair", "named", flood=P // 50 + 1)
    return any(named(K, watcher(K).judge(a=a, links=K.links)) for t in range(20) for a in K.ask([1], M1 + bytes([t]), (1, 4)))


def wide(net):
    """A cheater proves a number out of range that stands for the right residue."""
    K = born(net, 2, AT, {4}, fmt="short")
    a, r, fixed = K.ask([4], M1)[0], Net.stream(net, b"wide", 1)[0], K.data["fixed"]
    net.val[min(r.c)], net.sent[a["p"][0] + r] = 0, net.number(a["p"][0]) + P
    a["p"][0] += r
    a["pi"] = net.prove(fixed["crs"], statement(K.data, a["l"], 4, net.evaluate("std", fixed["ct"], net.mu(fixed["pk"], M1)), a["p"], "plain", "short"), True, None, ZERO)
    a["sig"] = net.sign(K.p[4].drawn(H(K.d))["sk"], *signed_answer(K.p[4], a["l"], 4, a["p"], a["pi"]))
    sig = watcher(K).combine(l=K.l(M1), answers=[a] + K.ask([1, 2], M1), links=K.links)
    return sig is None or not net.verify(fixed["pk"], M1, sig)


def ill(net, how):
    """A judge meets a request that no honest party answers."""
    K = born(net, 2, AT, {4}, "pair")
    a = K.ask([1], M1, (1, 4))[0]
    l = a["l"] | dict(M=dict(M=b"\1"), none=dict(S=None), S=dict(S=(4, 1)), out=dict(S=(1, 6)), size=dict(S=(1,)), i=dict(S=(2, 4)))[how]
    return named(K, watcher(K).judge(a=a | dict(l=l), links=K.links))


def spoiled(net, how):
    """An honest coordinator holds enough honest answers, and a cheater's answer comes first. Gives True if no valid signature comes out, or a false one."""
    K = born(net, 2, AT, {4}, "pair" if how == "part" else "plain")
    S = (1, 2, 3) if how == "part" else None
    good, x = K.ask([1, 2, 3], M1, S), K.ask([4], M2 if how == "request" else M1, S and (1, 2, 4))[0]
    if how in ("false", "out"):      # the first bit turns
        x["p"][0] += HALF * inv(lagrange(4, (1, 4)))
        x["sig"] = net.sign(K.p[4].drawn(H(K.d))["sk"], *signed_answer(K.p[4], x["l"], 4, x["p"], x["pi"]))
    sig = watcher(K).combine(l=K.l(M1, S), answers=[x] * (2 if how == "twice" else how != "part") + good, links=K.links)
    ok = sig is not None and net.verify(K.data["fixed"]["pk"], M1, sig)
    return sig is not None and not ok if how == "out" else not ok


def flagged(net):
    """The circuit sets its failure flag."""
    K = born(net, 2, AT, set())
    fixed = K.data["fixed"]
    mu, k = net.mu(fixed["pk"], M1), net.cts[fixed["ct"]]["k"]
    net.evals["std", fixed["ct"], mu] = tuple((1, n, 2, (HALF * (n == net.L - 1) - net.num(dot((1, n, 2), k))) % P) for n in range(net.L))
    return watcher(K).combine(l=K.l(M1), answers=K.ask([1, 2], M1), links=K.links) == bytes(2)
