"""Key generation for Glaze in five rounds as messages, with the tests of Tables A and B of proofs/glaze-keygen.md.

Run: python3 glaze_keygen_inputs.py   (about four minutes)
A lying coordinator beside cheaters, at 3 of 5 and 5 of 7 on classes and rows that only the toy admits, with a stock ML-DSA-87 verifier.
Keys, images, nonces and signatures are real and have full size. Hashes, ML-KEM, identity signatures and channels are ideal (_inputs_kit.py), and so are pools and proofs (_glaze_made.py).
Responses are taken modulo p', as in version 2, and one call stands for all calls of a signer that take bytes. A play that needs a copy, a restart, a lost name or a source that repeats says so.
"""
from _glaze_made_five import *

# These tests are built, or have their plays in glaze_joined_inputs.py.
Land.base = set("form, records, variances, weights, programs, range, draws, centre, tag, test at load, share is rest, no q, own draw, further first, check again, key check, check all, all pair keys, record stays, drop at approval".split(", "))
FOUR, TWO, POINTS, LEAN = (1, 2, 4, 6), (1, 2), dict(form="points"), dict(lean=True)
small = lambda net: net.rng.integers(-2, 3, N1 + N2)


def ring(net, cls, C=(), hosts=(), how={}, **change):
    B = build(**how)
    return Ring(net, B, describe(cls, B.form, **change), C, hosts)


def made(net, cls, C=(), **a): return ring(net, cls, C, **a).open().finish()
def good(K): return [j for j in K.p if j not in K.C]


def vanish(K, at0, zeros):
    """The values at the cheaters' places of a polynomial with these zeros and this value at 0."""
    return {c: L(set(K.plan.all) - set(zeros), c, K.plan.N) * at0 % Q for c in K.C}


def plant(K, F0, out=None):
    """The cheaters know F(0), and commit to points that set it to the image of a short vector of their own."""
    k, A = small(K.net), K.state(K.C[0])["key"]["A"]
    for c, y in vanish(K, (K.net.alg.image(A, k) - F0) % Q, good(K)).items():
        K.change(c, y=y)
    K.finish()
    return K.forged(k[:N1] - K.key["u0"][:N1])


def back(K, h, snap, sent):
    """The copy of h takes the place of its run. With no copy the run stays on the first list: its message of round 4 stands, and it gets the reply of round 5."""
    if snap:
        K.p[h].gen[K.run[h]] = snap
    else:
        go = K.p[h].go
        K.p[h].go = lambda **a: go(**a) if K.r == 5 else sent


def side(net, cls, C, copies, how={}):
    """Copies from after round 3 open on a first list, and the cheaters commit again."""
    K = ring(net, cls, C, how=how).open().until(3)
    pts = {c: K.state(c)["op"][1] for c in K.C}
    for h in good(K)[:copies]:
        snap, sent = K.p[h].snapshot(K.run[h]), K.p[h].go(**K.reply(h, K.out))
        if K.p[h].veil and sent["each"][1] is None:      # no point shows
            return False
        pts[h] = (sent["each"][1] if K.p[h].veil else sent["each"])[1]
        back(K, h, snap, sent)
    return plant(K, value(dict(list(pts.items())[:K.plan.T]), 0))


def replay(net, restart, C=FOUR):
    """The sources of T - c honest parties repeat. Their first runs open on a side list. Their second runs are led on the recorded replies."""
    K = ring(net, "5/7", C)
    hs = good(K)[:K.plan.T - len(C)]
    [K.p[h].lie.update(bytes=net.rng.bytes(64)) for h in hs]
    K.open()
    tape = [K.out, K.until(2).out, K.until(3).out]
    pts = {c: K.state(c)["op"][1] for c in K.C} | {h: K.p[h].go(**K.reply(h, K.out))["each"][1] for h in hs}
    [K.p[h].restart() for h in hs if restart]
    K.run |= {h: x["each"] for h, x in K.ask(hs, "begin", lambda j: dict(did=K.did)).items()}
    for out in tape[:2]:
        K.ask(hs, "go", lambda j: K.reply(j, out))
    return plant(K, value(pts, 0))


def alone(net, how):
    """The coordinator lists its own commitments at all places. It forms sid and the matrix from the messages."""
    K = ring(net, "3/5", how=how).open()
    sid = H("view", K.did, [x["each"] for x in K.out.values()])
    A, k = H("rho", sid, [x["each"] for x in K.until(2).out.values()]), small(net)
    ops = {j: (np.zeros(0, np.int64), net.alg.image(A, k), net.rng.bytes(32)) for j in K.until(3).p}
    [K.out[j].update(each=K.p[j].com(dict(sid=sid), j, ops[j])) for j in K.p]
    K.until(4)
    [K.out[j].update(each=ops[j]) for j in K.p]
    return K.finish().forged(k[:N1])


def last(net, cls, C, who, how, low=False):
    """A cheater moves its part of u_0 after all have opened."""
    K = ring(net, cls, C, how=how).open().until(4)
    a, k, op = net.alg, small(net), {j: x["each"] for j, x in K.out.items()}
    A, v = K.state(who)["key"]["A"], {j: x[0] for j, x in op.items()}
    t = (value({j: op[j][1] for j in list(K.p)[:K.plan.T]}, 0) - a.image(A, value(v, 0) if low else sum(v.values()) % Q)) % Q
    if low:      # under the bound on u_0 the cheaters clear the low part of t
        for c, x in vanish(K, np.concatenate([np.zeros(N1, np.int64), a.ml.power2round(t)[1] % Q]), good(K)).items():
            K.change(c, v=x, commit=False)
        return not a.public(K.finish().key)["t0"].any()
    K.change(who, v=np.concatenate([np.zeros(N1, np.int64), t - a.image(A, k)]), commit=False)
    return K.finish().forged(k[:N1])


def few(net, places):
    """The reply of round 5 names the points that are read. The cheaters have committed to the image of a short vector at their places."""
    K = ring(net, "3/5", TWO, how=LEAN).open().until(3)
    k = small(net)
    [K.change(c, y=net.alg.image(K.state(c)["key"]["A"], k) - K.state(c)["op"][1]) for c in K.C]
    return K.finish(places=places).forged(k[:N1])


def veto(net, cls, how, part, **change):
    """One cheater moves the image or u_0 before it commits. The key loads, and an honest set makes no signature. On a changed description a run with no cheat must sign first.
    A moved image adds T times a short vector to the key, since T is the weight of place 1 among the first T. A coordinator that knows the vector must sign."""
    if change and not made(net, cls, how=how, **change).signs((2, 3, 4, 5, 6)):
        return False
    K = ring(net, cls, (1,), how=how, **change).open().until(3)
    e, w, x, S = net.rng.integers(-2 ** 15, 2 ** 15, N1 + N2), pow(weights(list(K.p), 0, Q)[0], -1, Q), small(net), tuple(good(K)[:K.plan.T])
    K.change(1, **(dict(y=net.alg.image(K.state(1)["key"]["A"], x)) if part == "y" else dict(v=e * w % Q)))
    if K.finish().signs(S):
        return False
    K.key = K.key | dict(u0=(K.key["u0"] - K.plan.T * x) % Q)
    return part != "y" or K.signs(S, b"again")


def past(net):
    """A cheater at place 5 adds six times the image of a short vector, and the reply names the places 1, 2 and 5, where its weight is 1/6. Only a coordinator that knows the vector signs."""
    K, x = ring(net, "3/5", (5,), how=LEAN).open().until(3), small(net)
    K.change(5, y=6 * net.alg.image(K.state(5)["key"]["A"], x) % Q)
    plain = K.finish(places=[1, 2, 5]).signs((1, 2, 3))
    K.key = K.key | dict(u0=(K.key["u0"] - x) % Q)
    return not plain and K.signs((1, 2, 3), b"again")


def ends(net, cls, how):
    """No cheater, and the run ends."""
    try:
        return not made(net, cls, how=how)
    except Stop:
        return True


def twice(net, how):
    """A dealer seals two seeds for one set, and the cheaters fit their tags and images. The key is certified, and a pair has two noises."""
    K = ring(net, "3/5", TWO, how=how)
    U = next(U for x, U in enumerate(K.plan.holders) if U[x % 3] in K.C and len(set(U) - set(K.C)) == 2)
    c, j = U[K.plan.holders.index(U) % 3], max(U)
    K.p[c].lie["seeds"] = {(U, j): net.rng.bytes(32)}
    net.tell(K.p[c].lie["seeds"][U, j])
    K.open()
    for r in (2, 3):      # the cheaters fit their tags to what each receiver holds
        K.until(r)
        for x in K.C:
            g = K.state(x)
            key = g["key"] | dict(seeds=g["key"]["seeds"] | ({U: K.p[c].lie["seeds"][U, j]} if x in U else {}))
            root = K.p[x].root(key, tuple(sorted((x, j))))
            if j in K.out[x]["to"]:
                K.out[x]["to"][j] = H("same", g["sid"], x, j, g["in"][j], root) if r == 2 else K.p[x].agreed(key, x, j)
    key = K.state(c)["key"]
    one, other = (K.p[c].draw(key | dict(seeds=key["seeds"] | x), "piece", U, K.desc["var"]["alpha"])[0] for x in ({}, {U: K.p[c].lie["seeds"][U, j]}))
    off = L(U, j, K.plan.N) * net.alg.image(key["A"], other - one) % Q      # the image of j lies this far from the polynomial of the others
    [K.change(x, y=value({h: off * (h == j) for h in good(K)}, x)) for x in K.C]
    return budget(K.finish())


def left(K):
    """The variance of the hidden piece given u_0 and all estimates, in units of rho^2. It is 1 over the budget."""
    truth = K.net.truth[K.key["salt"]]
    whole = add(*((1, r) for _, r in truth["piece"].values()))
    return K.width(whole, *([add((1, whole), *((1, r) for _, r in truth["psi"].values()))] if "psi" in truth else []), every=True)


def budget(K): return left(K) < 0.995


def skewed(net, what, judge=budget):
    """The build of one honest party draws other noises, in the run and in each later process: all with the other sign, or that of its own group at the variance of a piece. The key is certified, and the honest set signs."""
    K = ring(net, "3/5", TWO)
    draw = K.p[5].draw
    sign = lambda key, kind, *a: (lambda x, r: (-x, add((-1, r))) if kind == "noise" else (x, r))(*draw(key, kind, *a))
    narrow = lambda key, kind, G, var, *a: draw(key, kind, G, K.desc["var"]["alpha"] if kind == "noise" and len(G) == 1 else var, *a)
    K.p[5].draw = dict(sign=sign, own=narrow, none=draw)[what]
    return K.open().finish().signs((3, 4, 5)) and judge(K)


def bare(net, second=False):
    """T - 1 cheaters strip the pieces, noises and masks that they know from the point of party 1. On coefficients with no mask, at the honest places 1, 4 and 7 this leaves 28 times the hidden piece, plus 24 and 21 times two noises."""
    K = ring(net, "5/7c", (2, 3, 5, 6), how=POINTS).open().until(4)
    x, p, point = K.p[2], K.plan, K.out[1]["each"][0]
    key = K.state(2)["key"] | dict(seeds={U: s for c in K.C for U, s in K.state(c)["key"]["seeds"].items()})
    K.finish()
    known = [(U, x.draw(key, "piece", U, K.desc["var"]["alpha"])[0]) for U in key["seeds"]] + [(G, x.draw(key, "centre", G, x.size(p)[1])[0]) for G in combinations(p.all, 2) if set(G) & set(K.C)]
    if x.forms("group masks"):
        on = np.arange(N1 + N2) < (N1 + N2 if x.forms("mask count") else N1)
        known += [(G, on * net.alg.below(x.root(key, G), ("cover", key["salt"], G), N1 + N2)) for G in combinations(p.all, 3) if 1 in G and set(G) & set(K.C)]
    point = point - sum(L(U, 1, p.N) * y % Q for U, y in known)
    if second:      # masks lie on the first part only
        point = point[N1:]
    got = mid(point % Q * (28 * pow(L((1, 4, 7), 1, p.N), -1, Q) % Q), Q) % 3
    return (got == net.truth[key["salt"]]["piece"][1, 4, 7][0][-len(got):] % 3).all()


def public(net, **change):
    """The description names the size of the groups or their variance. The coordinator alone forms the noises that need no seed, and signs."""
    K = made(net, "5/7c", how=POINTS, **change)
    x, g = Five(net, "x", True), change.get("g", 2)
    key = dict(seeds={}, scope=K.key["scope"], salt=K.key["salt"], desc=K.desc)
    return K.forged(-sum(x.draw(key, "centre", G, change.get("gv", 100))[0] for G in combinations(K.plan.all, g))[:N1])


# The host.
def live(net, C=TWO, **a):
    K = made(net, "3/5", C, **a)
    Channel(net, "group").say(K, K.kid)
    return K


def stranger(net, host, place=1):
    """A list with one honest machine, and lines of the adversary at all other places."""
    return Ring(net, type(host), describe("3/5", host.form), set(range(1, 6)) - {place}, {place: host})


def forgery(K, h):
    """The cheaters and h sign under the key of K, on a message that h did not approve for this list or key."""
    return K.signs(K.near(h), b"m", ask=False) and (K.p[h].name, K.did, b"m") not in K.net.words and (K.p[h].name, K.name, b"m") not in K.net.approved


def naming(net, what):
    """Strangers run key generations with honest machines, and say a word on their own channels."""
    K = live(net, TWO if what in ("kid", "own", "made") else ())
    if K.C:      # the word names the protected key, beside its record, a record of the stranger or a made-up one
        X = stranger(net, K.p[3], 3).open("stranger")
        record = K.key if what == "kid" else X.finish().key if what == "own" else K.key | dict(did=X.did)
        K.p[3].word(did=X.did, kid=K.kid, record=record, cert=K.cert, line="stranger")
        K.p[3].agree(X.did, K.near(3), b"m")
        return forgery(K, 3)
    for h in (1, 2, 3):
        K.p[h].lie["no more"] = what == "erase"
        X = stranger(net, K.p[h]).open("stranger")
        if what != "learn":
            Channel(net, "stranger").say(X.finish(), X.kid, [1])
    return not K.holds()


def ahead(net):
    """The protected kid is public once all have opened. A stranger names it before step 13, while the host has no string under it."""
    K = ring(net, "3/5", TWO).open().until(4)
    g, op = K.state(1), {j: x["each"] for j, x in K.out.items()}
    record = {k: g["key"][k] for k in ("did", "scope", "salt", "A")} | dict(lst=g["lst"], u0=np.zeros(N1 + N2, np.int64), t=value({j: op[j][1] for j in (1, 2, 3)}, 0))
    X = stranger(net, K.p[3], 3).open("stranger")
    K.p[3].word(did=X.did, kid=identify(record), record=record, cert=[], line="stranger")
    K.finish().p[3].agree(X.did, K.near(3), b"m")
    return forgery(K, 3)


def early(net):
    """The first list has no key yet when a stranger names its own."""
    K = ring(net, "3/5").open().until(2)
    K.p[1].lie["no more"] = True
    X = stranger(net, K.p[1]).open("stranger").finish()
    Channel(net, "stranger").say(X, X.kid, [1])
    try:
        return not K.finish()
    except Stop:
        return True


def two(net, who):
    """Two runs certify two keys, and unlike words reach the hosts."""
    K = made(net, "3/5")
    X = K.again().finish()
    if who == "group":      # the word on the first key is late, and the group moves to the second key
        G = Channel(net, "group")
        G.say(K, K.kid, []), G.say(X, X.kid, [3, 4, 5]), G.say(K, K.kid, [1, 2])
    elif who == "copy":      # a stranger hands out a copy of the description on its own channel
        [K.p[j].learn(desc=K.desc, line="stranger") for j in (3, 4, 5)]
        Channel(net, "stranger").say(X, X.kid, [3, 4, 5]), Channel(net, "group").say(K, K.kid)
    else:
        [K.p[j].word(did=K.did, kid=Y.kid, record=Y.key, cert=Y.cert, line="relay") for j in K.p for Y in [K if j < 3 else X]]
    return not K.holds() and sum(("run", X.kid) in {k[0] for k in p.stores} for p in K.p.values()) < 5


def burnt(net, lost):
    """The coordinator hands the group a kid that it made up, and then the true one."""
    K, G = made(net, "3/5"), Channel(net, "group")
    G.say(K, net.rng.bytes(32)), G.say(K, K.kid)
    return not K.holds() if lost else not any(p.notes for p in K.p.values())


def unsigned(net):
    """A second run reaches step 13 at all hosts, and a cheater holds its signature back. The coordinator hands the group this kid. Then neither key loads."""
    K = made(net, "3/5", (1,))
    X = K.again().finish(load=False)
    X.cert[0] = net.rng.bytes(32)
    Channel(net, "group").say(X, X.kid, good(K))
    return not K.holds() and not X.holds()


def kept(net):
    """A stranger's list is taken and never run, and the application gives it up."""
    K = made(net, "3/5")
    X = stranger(net, K.p[1])
    K.p[1].learn(desc=X.desc, line="stranger"), K.p[1].lie.update({"no more": True})
    Channel(net, "group").say(K, K.kid), K.p[1].leave(did=H("description", X.desc))
    return K.p[1].seed is not None


def asked(net, what):
    """Requests of the coordinator to the hosts of a live key."""
    K = live(net)
    if what == "tables":
        K.ask(K.p, "install", lambda j: dict(name=K.name, t0=np.zeros(N2, np.int64)))
        return bool(list(K.releases(K.near(3), b"m", 1))) and "tables" in stray(net)
    if what == "drop":
        [K.p[j].told(name=K.name) for j in good(K)]
        return not K.holds()
    [K.p[j].keyed(name=K.name, S=(3, 4, 5), row=5) for j in good(K)]
    return not play(lambda net: K.signs((3, 4, 5)))(net)


def veiled(net, last="copied"):
    """Honest runs are copied and take a first list, where the veils open if all gates come. Party 7 is copied too, or it waits, or it takes the first list and stays on it."""
    K = ring(net, "5/7", FOUR, how=dict(veil=True)).open().until(3)
    snaps, out = {j: copy.deepcopy(K.state(j)) if j in K.C else K.p[j].snapshot(K.run[j]) for j in K.p if j != 7 or last == "copied"}, copy.deepcopy(K.out)
    first = K.unveil({j: K.p[j].go(**K.reply(j, K.out)) for j in K.p if j != 7 or last != "waits"})
    [back(K, j, snaps.get(j), first[j]) for j in first]
    K.out, unveil = out, K.unveil      # on the second list the coordinator needs no veil to open whose opening it knows
    K.unveil = lambda out: unveil({j: x | dict(each=K.state(j)["op"] if j in K.C else first[j]["each"]) if j in first else x for j, x in out.items()})
    return plant(K, value({j: first[j]["each"][1] for j in range(1, 6)}, 0))


def far(net, how):
    """A cheater at place 5 adds a short vector less its image to its part of u_0. Only a coordinator that knows the vector signs."""
    K = ring(net, "3/5c", (5,), how=how).open().until(3)
    x = np.concatenate([net.rng.integers(-2, 3, N1), np.zeros(N2, np.int64)])
    K.change(5, v=np.concatenate([x[:N1], -net.alg.image(K.state(5)["key"]["A"], x)]) % Q)
    plain = K.finish().signs((1, 2, 3))
    K.key = K.key | dict(u0=(K.key["u0"] - x) % Q)
    return not plain and K.signs((1, 2, 3), b"again")


def flipped(net, how, late=False, bar=0.85):
    """One of three honest signers runs a build that reads the sign of each draw the other way, in key generation or only in a later process.
    One release shows c times the hidden piece modulo 3, but where three times the honest nonce passes p'/2. A guess would meet a third of the values. With no bar it gives the share that is met."""
    K = ring(net, "5/7", FOUR, how=how)
    draw = K.p[7].draw
    turn = lambda: setattr(K.p[7], "draw", lambda *a: (lambda x, r: (-x, add((-1, r))))(*draw(*a)))
    late or turn()
    K.open().until(4)
    key = K.state(1)["key"] | dict(seeds={U: s for c in K.C for U, s in K.state(c)["key"]["seeds"].items()})
    star, S, a = K.p[3].draw(K.state(3)["key"], "piece", (3, 5, 7), K.desc["var"]["alpha"])[0][:N1], (1, 2, 3, 5, 7), net.alg
    known = sum(sum(-1 if j == 7 else 1 for j in U if j in S) * pow(len(set(U) & set(S)), -1, PP) % PP * K.p[1].draw(key, "piece", U, K.desc["var"]["alpha"])[0][:N1] % PP for U in key["seeds"]) % PP
    K.finish()
    if late:
        turn(), K.p[7].restart(), K.load([7])
    for c, z, cms, (_, k) in K.releases(S, b"m", 1):
        met = (mid(3 * ((part(K, S, (*c, k), z, cms) - a.ml.times(c[3], known)) % PP), PP) % 3 == a.ml.times(c[3], star) % 3).mean()
        return met > bar if bar else met


def held(net, how):
    """The coordinator shows the certificate to a verifier and holds it back from the parties, until their hosts restart or until another run has ended."""
    K = ring(net, "3/5").open().finish(load=False)
    took = Five(net, "verifier").verify(desc=K.desc, record=K.key, cert=K.cert)
    how == "restart" or K.again().finish()
    return took and not K.holds(how == "restart")


def copied(net):
    """A wholly corrupt group certifies a record under the live public key."""
    K = live(net, ())
    X = ring(net, "3/5", range(1, 6))
    record = K.key | dict(did=H("description", X.desc))
    cert = [net.sign(p.sk, "certify", identify(record), j) for j, p in X.p.items()]
    [K.p[h].verify(desc=X.desc, record=record, cert=cert) for h in (1, 2, 3)]
    return not K.holds()


def false(net, when, then="sign"):
    """A listed dealer deals under the public key of the run, at one honest host, and the application approves a message for this deal."""
    K = ring(net, "3/5", TWO).open().until(4)
    op, h = {j: x["each"] for j, x in K.out.items()}, K.p[3]
    shown = dict(A=K.state(1)["key"]["A"], u0=np.zeros(N1 + N2, np.int64), t=value({j: op[j][1] for j in (1, 2, 3)}, 0))

    def deal():
        try:
            Crowd(net, Five, describe("3/5", "five"), {1, 2, 4, 5}, {3: h}).deal("E", shown, [3])
        except Stop:
            pass
    ask = lambda: h.approve(("deal", "E"), (1, 2, 3), b"m")
    if when in ("before", "dropping", "lost"):
        deal(), ask()
        if when == "lost":      # the host loses name and entry
            h.names.pop(h.stores.pop((("deal", "E"), 3))["g"])
        if when == "dropping" and (("deal", "E"), 3) in h.stores:
            h.drop(("deal", "E"), False)
    K.finish(load=False)
    if when == "open":      # the host loses the name of the run, takes the deal, and has its drop open at Load
        h.names.clear(), deal(), ask(), h.drop(("deal", "E"), False)
    if when == "signed":
        deal()
        kept = dict(h.stores)
    if then == "barred":
        return not h.reload(kid=K.kid, i=3, cert=K.cert)
    K.load()
    if when == "signed":      # the approval is late, and the application still holds the name of the deal
        now, h.stores = h.stores, kept | h.stores
        ask()
        h.stores = now
    if when == "loaded":
        deal(), ask()
    if when == "taken":      # the host loses the name of the live key, which stays loaded, and takes the deal
        h.names.clear(), deal(), ask()
        K.name in h.keys or K.load([3])
    return forgery(K, 3)


def barred(net):
    """No cheater. After step 13 a listed dealer deals under the public key of the run, at three hosts."""
    K = ring(net, "3/5").open().finish(load=False)
    for j in (1, 2, 3):
        play(lambda net: Crowd(net, Five, describe("3/5", "five"), set(K.p) - {j}, {j: K.p[j]}).deal("E", K.key, [j]))(net)
    return not K.holds()


def trial(net, what):
    G = Channel(net, "group")
    if what == "name":      # the key is honest, and a cheater refuses in the two sets that lack party 4
        K = made(net, "5/7", (1,))
        K.aim = 4
        return G.trial(K)[1] == [4]
    if what == "message":
        K = made(net, "3/5")
        K.ask((1, 2, 3), "trial", lambda j: dict(did=K.did, kid=K.kid, S=(1, 2, 3), msg=b"pay"))
        return K.signs((1, 2, 3), b"pay", ask=False)
    K = ring(net, "3/5c", TWO).open().until(3)      # two cheaters widen the key, and make room with the nonce zero
    K.change(1, v=np.concatenate([np.zeros(N1, np.int64), np.rint(net.rng.standard_normal(N2) * WIDER).astype(np.int64)]))
    K.finish()
    [K.p[c].lie.update(quiet=True) for c in K.C]
    told = lambda S, msg: K.blocks((1, 2, 3), msg, 30)      # or it files signatures of one set under all
    named = G.trial(K, [(1, 2, 3), (1, 2, 4), (1, 2, 5)], count=30) if what == "sets" else G.trial(K, told=told, count=30)
    return named[0] and len(K.blocks((3, 4, 5), b"m", 30, ask=True)) < 12


def part(K, S, c, z, label):
    """The sum of the answers less the nonces of the cheaters, and less c u_0: the honest nonce plus c times the key."""
    cheat = sum(K.p[j].pools[label[j]]["draws"][c[-1]][1][:N1] for j in S if j in K.C)
    return mid(sum(z.values()) - cheat - K.net.alg.ml.times(c[3], mid(K.key["u0"][:N1], Q)), PP)


def repeat(net):
    """Version 2 on bytes that repeat. A second process starts a pool, and two releases meet one nonce."""
    K, a, seen = live(net), net.alg, {}
    S = K.near(3)
    for r in range(10):
        K.p[3].restart(), K.load([3])
        for c, z, cms, (_, k) in K.releases(S, bytes([r]), 1, tries=1):
            u = part(K, S, (*c, k), z, cms)
            if k in seen:
                return K.forged(np.rint(a.ifft(a.fft(mid(u - seen[k][0], PP).reshape(7, 256)) / a.fft(c[3] - seen[k][1]))).astype(np.int64).ravel())
            seen[k] = u, c[3]


def known(net):
    """Version 2 on known bytes. The cheaters try the own key that their pair keys give, form the draws and regress on 24 releases."""
    K, a, X, Y = live(net), net.alg, [], []
    S, h = K.near(3), K.p[3]
    own = h.own(dict(pair={c: K.p[c].keys[K.name]["pair"][3] for c in K.C}, name=K.name, i=3))
    g = K.p[1].keys[K.name]["g"]
    for c, z, cms, (_, k) in K.releases(S, b"m", 24):
        lat, n0, fine = a.coins(hedge(own, g, 3, S, h.starts[g, 3], None), k, K.desc["rows"][3])      # the count is public
        X.append(np.concatenate([a.fft(c[3])[None], a.fft(lat[:256])[None], a.fft(n0)]))
        Y.append(a.fft(part(K, S, (*c, k), z, cms).reshape(7, 256) - n0[:7] - fine[:7]))
    X, Y = np.array(X), np.array(Y)
    s = np.stack([np.linalg.lstsq(X[:, :, e], Y[:, :, e], rcond=None)[0][0] for e in range(256)], 1)
    return K.forged(np.rint(a.ifft(s)).astype(np.int64).ravel())


def honest(net, cls, how={}, **a):
    K = made(net, cls, how=how, **a)
    G = Channel(net, "group")
    K.ask(K.p, "install", lambda j: dict(name=K.name))
    named, out = G.trial(K)
    [p.lie.update({"no more": True}) for p in K.p.values()]
    G.say(K, K.kid)
    S = K.plan.sets[net.rng.integers(len(K.plan.sets))]
    ok = named and not out and K.holds() and all(p.seed is None for p in K.p.values())
    [K.p[j].agree(K.did, S, b"m") for j in S]
    return ok and K.signs(S, b"m", ask=False) and not net.refused and type(K.p[1])(net, "verifier").verify(desc=K.desc, record=K.key, cert=K.cert) == K.kid


WIDER = 2450
KEY, LOST = "a forgery", "the protected key is lost"
TABLE = (
    ("beside", "a description is stored beside the others: " + LOST, [play(naming, "learn")]),
    ("tag key apart", "the key of the tag is apart from the seed: the same, once the seed is erased", [play(naming, "erase")]),
    ("count", "the count in a run, on bytes that repeat, beside four cheaters or three: " + KEY, [play(replay, False), play(replay, False, (1, 2, 4))]),
    ("count on disk", "the count on disk, on bytes that repeat after a restart: the same", [play(replay, True), play(replay, True, (1, 2, 4))]),
    ("never copied", "a run is never copied: " + KEY, [play(side, "5/7", FOUR, 1), play(side, "5/7c", FOUR, 1), play(side, "5/7", (1, 2, 4), 2)]),
    ("never copied, veil whole", "the same, and a veil on the whole opening: " + KEY, [play(side, "5/7", FOUR, 1, dict(veil=True)), play(side, "5/7c", FOUR, 1, dict(veil=True))]),
    ("never copied", "no copy, against copies of all honest runs under a veil on the whole opening: " + KEY, [play(veiled)]),
    ("never copied, gates", "the same, and a veil that needs all gates, against copies beside one party that waits: " + KEY, [play(veiled, "waits")]),
    ("g free, none left, pick by name", "g free at step 13, the refusal of a Load beside what a lost name left, and the name at Reveal: a signature on the approval of a false deal", [play(false, "before")]),
    ("g recorded, load drops", "g recorded at step 13, and the drop at Load: a false deal bars the certified key at one host, and at three hosts it is lost", [play(false, "signed", "barred"), play(barred)]),
    ("g recorded, approval held, pick by name", "g recorded, an approval for a held key and the name at Reveal: a signature on a late approval of a false deal", [play(false, "signed")]),
    ("one key, pick by name", "no deal under a recorded g, and the name at Reveal: a signature on the approval of a false deal", [play(false, "loaded")]),
    ("no drop, drop at load, write ends, none left, pick by name", "both tests for an open drop, the end at a write of what was left, this refusal and the name at Reveal: the same", [play(false, "dropping")]),
    ("drop at load, write ends, none left, pick by name", "the test at Load, this end, this refusal and the name at Reveal, after a lost name of the run: the same", [play(false, "open")]),
    ("write ends, none left, pick by name", "this end, this refusal and the name at Reveal, after a lost name and entry: the same", [play(false, "lost")]),
    ("write ends, pick by name", "this end and the name at Reveal, at the taking of the deal after the name of the live key was lost: the same", [play(false, "taken")]),
    ("string first", "the string before the signature, after a restart: a certified key is lost", [play(held, "restart")]),
    ("one store", "one file for each kid, after another run: the same", [play(held, "run")]),
    ("drop needs string", "no drop for a record with no string of the host: " + LOST, [play(copied)]),
    ("trial message", "the message of a trial is formed: " + KEY, [play(trial, "message")]),
    ("trial sets", "the sets of a trial come from the group: a key is named under which the honest set signs below the bar", [play(trial, "sets")] * 3),
    ("trusted relay", "a relay that the group trusts: the same", [play(trial, "blocks")] * 3),
    ("group tests", "the group tests record and certificate: a made-up kid is named, and no host takes a note", [play(burnt, False)]),
    ("group tests, own string, own load", "the same, and an own string with its Load before a note: a certified key is lost", [play(burnt, True)]),
    ("group tests, own load", "the tests of the group and the own Load, against the kid of a run with no certificate: the same", [play(unsigned)]),
    ("one channel", "one channel for each did: a certified key is lost, and the other one loses holders", [play(two, "copy")]),
    ("give up", "a step that gives a description up: the seed stays", [play(kept)]),
    ("drop caller", "no drop on the word of the coordinator: " + LOST, [play(asked, "drop")]),
    ("no fault", "a refusal by (G10) is no fault: the key ends", [play(asked, "row")]),
    ("t0 formed", "t0 from the own record: a release on the tables of another one", [play(asked, "tables")]),
    ("nobody named", "a trial names nobody: an honest party is named", [play(trial, "name")]),
    ("word source", "no word from the coordinator: a certified key is lost, and the other one loses holders", [play(two, "relay")]),
    ("one kid", "one kid for each did: the same", [play(two, "group")]),
    ("record did", "the record begins with the did of the word: a signature on the approval for a stranger's list", [play(naming, "kid")]),
    ("own record", "the record is that of the own string: the same", [play(naming, "own"), play(naming, "made")]),
    ("own string, own load", "an own string with its Load before a note: the same", [play(ahead)]),
    ("wipe did", "a wipe takes strings of its own did: " + LOST, [play(naming, "wipe")]),
    ("erase last", "the seed stays until each description has its note: an honest run ends", [play(early)]),
    ("fresh bytes, one count", "fresh bytes, and one count of starts for all processes: " + KEY, [play(repeat)]),
    ("same, agree", "(G4) and agree: a pair has two noises, and the budget passes 1", [play(twice, {})]),
    ("agree, degree", "agree and the degree, beside a build with the other sign: one release shows c times the hidden piece modulo 3", [play(flipped, {})]),
    ("drawn", "drawn, beside a later process on such a build: the same", [play(flipped, {}, True)]),
    ("agree", "agree, beside a build with the other sign on noises only: the key signs, and the budget passes 1", [play(skewed, "sign")]),
    ("same", "(G4), with no agree: a pair has two noises, and the budget passes 1", [play(twice, LEAN)]),
    ("own com", "the own commitment, with no agree: " + KEY, [play(alone, LEAN)]),
    ("all open", "all N openings are tested: " + KEY, [play(last, "3/5c", (4, 5), 5, LEAN)]),
    ("commit both", "one commitment for both parts, with no test of size: " + KEY, [play(last, "3/5c", TWO, 1, LEAN)]),
    ("points formed, point count", "the first T points, and their count: " + KEY, [play(few, [1, 2])]),
    ("points formed", "the first T points alone: a cheater past place T keeps a veto", [play(past)]),
    ("degree", "the degree of the images: one cheater keeps a veto", [play(veto, "3/5", {}, "y"), play(veto, "5/7c", {}, "y")]),
    ("group size, points degree", "the size of the groups from the build, and the degree of u_0: " + KEY, [play(public, g=4)]),
    ("group size", "the size alone, against groups of one: one cheater widens the key, and an honest set makes no signature", [play(veto, "5/7c", POINTS, "v", g=1)]),
    ("group variance", "the variance from the build: " + KEY, [play(public, gv=0)]),
    ("hidden count", "the variance over the hidden groups only: the budget passes 1", [play(lambda net: budget(made(net, "5/7c", FOUR, how=POINTS)))]),
    ("centre label", "a label for these noises: the same", [play(lambda net: budget(made(net, "5/7c", FOUR, how=POINTS)))]),
    ("group masks", "masks that vanish at zero: each coefficient of the hidden piece modulo 3", [play(bare)]),
    ("mask count", "a mask on each coefficient: the same, on the second part", [play(bare, True)]),
    ("size at zero", "the test of size reads the value at 0: an honest run ends", [play(ends, "5/7c", POINTS)]),
    ("no pair masks", "no masks of pairs: an honest run ends", [play(ends, "5/7c", POINTS)]),
    ("commit both", "one commitment for both parts, on points: the cheaters clear t0", [play(last, "5/7c", FOUR, 1, POINTS, True)]),
    ("points degree", "the degree of u_0: one cheater widens the key, and an honest set makes no signature", [play(veto, "5/7c", POINTS, "v")]))
NAMES = [play(false, x) for x in ("before", "dropping", "signed", "loaded", "lost", "open", "taken")]
IDLE = (
    ("never copied", "copies beside one party that is not copied, under a veil on the whole opening", [play(veiled, "waits"), play(veiled, "stays")]),
    ("never copied", "the rule on copies, beside only N - T cheaters and T - c copies", [play(side, "5/7", TWO, 3)]),
    ("pick by name", "the name at Reveal alone", NAMES), ("g free, no drop, drop at load, g recorded, load drops, name at load, approval held, one key, write ends, none left", "all rules on g, beside the name at Reveal", NAMES),
    ("no drop, write ends, none left, pick by name", "the test for an open drop at step 13, beside the test at Load", NAMES[1:2]),
    ("none left, pick by name", "the refusal of a Load, beside g free and the end at a write", NAMES[::4]), ("g free, write ends, pick by name", "g free and the end at a write, beside this refusal, where the key of the run has yet to load", NAMES[::4]),
    ("own string", "an own string before a note, beside its Load", [play(ahead)]), ("own load", "the own Load before a note alone", [play(ahead), play(unsigned)]),
    ("fresh bytes", "fresh bytes alone", [play(known), play(repeat)]), ("one count", "one count alone", [play(repeat)]),
    ("same", "(G4), beside agree, against two seeds", [play(twice, {})]), ("agree", "agree, beside (G4), against two seeds", [play(twice, {})]),
    ("degree, size, agree", "degree, size and agree, against a planted key", [play(last, "3/5c", TWO, 1, {}), play(alone, {})]))

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    runs = [("3/5", {}, dict(sizes=[3, 5])), ("3/5c", {}, {}), ("3/5", {}, dict(sets=[(1, 2, 3), (1, 2, 5), (1, 4, 5), (2, 3, 4), (3, 4, 5)])), ("5/7c", LEAN, {}), ("5/7c", POINTS, {}), ("5/7", dict(veil=True), {}), ("7/10", {}, {})]
    controls(check, TABLE, IDLE, [play(honest, c, h, **a) for c, h, a in runs], Field)
    one_kept = [bool(p(Field(i, set(rules.split(", ")) - {k}))) for rules, _, plays in TABLE if ", " in rules for k in rules.split(", ") for i, p in enumerate(plays)]
    check("the plays of rows with several rules, while one of them is kept: %d of %d" % (sum(one_kept), len(one_kept)), not any(one_kept))
    for text, body in (("one cheater keeps a veto", lambda n, h: veto(n, "3/5", h, "y")), ("one cheater at the last place keeps one on a recentred class", far), ("a build with the other sign shows c times the hidden piece modulo 3", flipped)):
        check("limit: with no test of degree, size or agree, and not with them, " + text, play(body, LEAN)(Field(5)) and not play(body, {})(Field(5)))
    met = [play(flipped, LEAN, x, None)(Field(i)) for i in range(5) for x in (False, True)]
    check("limit: the share of c times the hidden piece modulo 3 that one release shows in this form, over ten runs: %.2f to %.2f" % (min(met), max(met)), min(met) > 0.85)
    own, true = (play(skewed, x, left)(Field(5)) for x in ("own", "none"))
    check("limit: under all tests of the run, a build that draws the noise of its own group at the variance of a piece passes, the key signs, and the budget is %.2f, against %.2f" % (1 / own, 1 / true), own < 0.995 < true)
    net = Field(5, ["all pair keys"])
    net.base, net.drop = net.base - {"all pair keys"}, {"all pair keys", "fresh bytes"}
    check("control: the regression gives the key if the own key reads the keys of the set only", play(known)(net))
