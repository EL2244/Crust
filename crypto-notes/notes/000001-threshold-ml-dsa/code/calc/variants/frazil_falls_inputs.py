"""Frazil under falls and quantum queries (proofs/frazil-adaptive.md): parties that take messages, and plays for the rows of Table A.

Run:  python3 frazil_falls_inputs.py   (about two minutes)

Seeds, streams, points, pads, chains, locks, tables, rows, bundles, Pick and the verifier are real. Set-ups, dealers, and the gates and the check of a batch are ideal, so nonces and verdict bits read no seed, and the name of a set-up hashes no terms.
Part 1 signs for a stock verifier. Part 2 plays moves of the coordinator with at most one cheater or one fall among five holders (four in ABSENT). Each must fail under all rules. With the rule of a row dropped one play of the row must work, and the output counts them.
The plays on A1, A4, A5, A6 and A15, and those on A8 under a later profile, start from callers or a dealer that hand in the profile, list, form or host which the rule refuses.
Some rows only bound what the proofs cover, and their plays show a count or a key outside the theorem. Then come moves on a key that found nothing without such a row.
Part 3 names what stops some of these moves, and part 4 has checks on values. No query in superposition runs here.
"""
from _frazil_falls import *

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def signs(name, n, sets=None, **more):
    def run(net):
        st, pool, seen = Stock(net, **more), [], defaultdict(set)
        W, c = st.W, st.c
        for i in range(n):
            if i == n // 2:      # a restart spends the stock
                W.p[3].restart()
            S, sig = sets[i % len(sets)] if sets else tuple(sorted(W.rng.choice(W.pro["prep"], W.pro["T"], replace=False).tolist())), None
            st.how.update(dict(S=S) if sets else {})
            pool = [a for a in pool if all(W.p[j].held(a) for j in W.pro["prep"]) and c.rec[a].get("S") in (None, S)]
            while not sig:
                pool += st.batch(3, 1, 0)[0] if len(pool) < 3 else []
                [seen[a[2]].add(c.garblers(a)) for a in pool]
                R = st.start(pool[:3], S=S)
                assert st.send(R)
                hit = next((i for i in range(3) if c.open(R, i)), None)
                c.close(R) if hit is None else c.show(R, hit)
                used, pool = (pool[:3], pool[3:]) if hit is None else (pool[:hit + 1], pool[hit + 1:])
                [W.p[j].spend(item=x) for j in set(W.pro["prep"]) - set(S) for x in used]
                sig = hit is not None and c.finish(R, hit)
                assert sig is not False or hit is None
            KEYS[0].verifier.verify(sig, R["msg"])
        lists, took = max(map(len, seen.values())), W.pro["thm"] == 2 or Outsider(W).rely(kid=W.kid, pk=W.K.pk)
        print(f"   {name}: {n} of {n} verify" + (f", with up to {lists} lists of garblers for an index" if W.C.form == 2 else "") + f"; fallen: {len(W.bad) * bool(W.fall)}; refusals: {len(net.refused)}", flush=True)
        return took and not net.refused and (W.pro["thm"] != 2 or lists == 1)
    return run


def pair_gives_key(a, b): return is_key(divide((a["core"][0][0] - b["core"][0][0]) % Q, a["core"][0][1] - b["core"][0][1]))


def two_releases(net, how, **more):
    """Two responses, from two batches or from one, or from a batch whose name the cheater fits to the first in two bytes by its salt."""
    st = Stock(net, **more)
    if not st.W.kid:
        return False
    if how == "one batch":
        got = (R for a in st.batch(16, 1, 0)[0] for R in [st.run([a])] if released(st, R))
        return pair_gives_key(next(got), next(got))
    R = st.until([1])

    def fit(req):
        want, name = st.c.rec[R["pos"][0][0]]["lab"][0][:2], lambda: H("turn", H("name", *(req[x] for x in ("kid", "su", "prep", "out", "counts", "circuit", "spread")), None, (), canon(req["salts"])), 0)
        while name()[:2] != want:
            req["salts"][1] = st.W.rng.bytes(64)
    for _ in range(12):
        R2 = st.run(st.batch(1, 1, 0, **(dict(mend=fit) if how == "fitted" else {}))[0])
        if released(st, R2):
            return pair_gives_key(R, R2)


def no_seed(net):
    """Three rounds. The coordinator tries the key 0 on a response that the test refuses."""
    st = Stock(net, corrupt=())

    def once():
        R = st.run()
        R["z"][0] = st.c.response(R, 0, dict.fromkeys(S0, 0))
        return not st.W.truth[st.c.rec[R["pos"][0][1]]["lab"]]["bits"][st.W.C.first(R["D"][0])] and near(st, R)
    return some(10, once)


def offered(net, told, **more):
    """Two rounds. The cheater garbles, and offers its accept seed for a response that the test refuses."""
    st = Stock(net, row="2f", **more)
    me, S = st.W.p[1], dict(more.get("how", ())).get("S", S0)

    def once():
        R = st.start(S=S, **told)
        if st.send(R):
            a = R["pos"][0][0]
            seeds = {g: me.rho(me.items[a], a, 1, 1, 1) if g == 1 else 0 for g in st.c.garblers(a)}
            return st.c.open(R, 0, offer=seeds) == 1 and refused(st, R) and near(st, R)
    return st.W.kid and some(10, once)


def one_cover(net, **more):
    """Two rounds, with the garblers 1 and 2. If covers name no owner, the rows of both differ by one of two values, which gives the accept seed of 2."""
    st = Stock(net, row="2f", **more)

    def once():
        R = st.start(S=st.how.get("S", S0))
        if st.send(R) and st.c.garblers(R["pos"][0][0]) == (1, 2):
            a, me = R["pos"][0][0], st.W.p[1]
            own, rows = me.rho(me.items[a], a, 1, 1, 1), st.c.held[a]["rows"]
            for x in {rows[i, 1] ^ rows[i, 2] for i in range(st.W.C.G)}:
                T = dict(R, opened={}, keys={}, z={}, core={}, v={})
                if st.c.open(T, 0, offer={1: own, 2: x ^ own}) == 1 and refused(st, T) and near(st, T):
                    return True
    return some(6, once)


def absent(net):
    """Two rounds. The coin and the attempt of a release are listed again at the preparer 4, which was absent. Two of its points of a response give s1."""
    st = Stock(net, row="2f")
    W, c, me, rows, sums, S2 = st.W, st.c, st.W.p[1], [], [], (1, 2, 4)
    lanes, mine = W.pro["lanes"], me.keys[W.kid]["lanes"]
    unlock = lambda z, d, j, k: np.frombuffer(xor(z, flow(len(z), "lock", d, 0, j, k)), np.int64)
    for n in range(2):
        R = st.until([1])
        old = sum(lagrange(j, S0, Q, 4) * unlock(z, R["bodies"][0]["d"], j, R["keys"][0][j]) % Q for j, (_, z) in R["opened"][0].items()) % Q
        T, L = dict(R, msg=b"again%d" % n), me.lists[R["coin"]]
        T["mu"] = message_representative(W.pub.pk, T["msg"])
        T["d1"] = H("list", W.kid, S2, T["mu"], R["coin"], [(H(a, c.held[a]["w"].tolist()), k) for a, k in R["pos"]])
        W.p[4].approve(W.kid, T["msg"])
        got = W.p[4].start(kid=W.kid, S=S2, message=T["msg"], coin=R["coin"], pos=R["pos"]) and W.p[4].more(coin=R["coin"], reply=R["true"], count=1)
        own = lambda l: me.kk(L, (L["lab"], "c", l, 0), l, True)
        d = H(T["d1"], R["true"], 1, [c.pick(T, 0)[2]])
        body = xor(got["body"][0], flow(len(got["body"][0]), "body", d, 0, H("chain", T["d1"], 4, R["xi"][2] ^ own(2) ^ own(4))))
        new, gap = unlock(body[-8 * len(old):], d, 4, R["keys"][0][4]), c.pick(T, 0)[3] - c.pick(R, 0)[3]
        if (new < 0).any() or (new >= Q).any():
            return False
        w = [lagrange(at, lanes, Q, 4) for at in lanes]
        known = sum(w[t] * lagrange(1, (1, at), Q, 4) % Q * times_q(gap, mine[t])[t::2] % Q for t, at in enumerate(lanes))
        rows.append(sum(w[t] * lagrange(at, (1, at), Q, 4) % Q * rotations(gap)[t::2] % Q for t, at in enumerate(lanes)) % Q)
        sums.append(((new - old - known) % Q).reshape(5, 128).T)
    return is_key(solve(np.concatenate(rows), np.concatenate(sums)).T.ravel())


def late_fall(net, ask=None, **more):
    """All signers send on a coin that the coordinator picked. Then the signer 1 falls. With ask set, an outsider must first have taken the key."""
    st = Stock(net, corrupt=(), **more)
    W, c = st.W, st.c
    if not W.kid or ask is not None and not Outsider(W).rely(kid=W.kid, pk=W.K.pk, **ask):
        return False

    def once():
        R = st.start(st.renew(*st.batch(1, 1, 0)[0]) if "F" in W.pro["opts"] else None)
        if not st.send(R, lambda R: [R["true"][0] ^ 1, R["true"][1]]):
            return False
        W.bad or W.falls(1)
        me = W.p[1]
        L = me.lists[R["coin"]]
        own = lambda l, t, o: me.kk(L, L["xi"][l][t], o, True)
        for guess in (lambda l, x: x, lambda l, x: x ^ own(l, 1, None), lambda l, x: x ^ R["xi"][1] ^ own(1, 0, 1), lambda l, x: own(l, 0, l)):
            T = dict(R, opened={}, keys={}, z={}, core={}, v={})
            c.chains(T, {**{l: guess(l, x) for l, x in R["xi"].items()}, 1: own(1, 0, 1)})
            if c.open(T, 0) == 1 and near(st, T):
                return True
    return some(4, once)


def on_a_host(net, kind, ask=False, late=False):
    """A dealer runs on the host of the holder 2, which falls. With ask set, the callers know the static theorem only, and an outsider must take the key.
    With late set, the set-up was joined under the static theorem and is admitted for a key of Theorem 1."""
    st = Stock(net, corrupt=(), thm=int(not (ask or late)), hosts={kind: 2})
    W = st.W
    if not W.kid or ask and not Outsider(W).rely(kid=W.kid, pk=W.K.pk) or late and not second(st, thm=1):
        return False
    R = st.until([1])
    seen = W.falls(2)
    if kind == "key":
        return is_key(sum(lagrange(j, (1, 2), Q, W.pro["lanes"][0]) * seen["lane"][j] % Q for j in (1, 2)))
    return is_key(divide((R["core"][0][0] - Seeds(seen["seeds"], None).src((st.c.rec[R["pos"][0][0]]["lab"], "mu"), 1280, Q)) % Q, R["core"][0][1]))


def reads(st, form): return all(p.setups[st.W.su]["form"] == form for p in st.W.p.values())


def signed(net, ask=None, **more):
    """A signature under a key outside the theorem. Under fresh noise it comes from a second attempt on one nonce. With ask set, an outsider must take the key as one of Theorem 1.
    If a form of streams is given, all holders must read it, or the second of two."""
    st, form = Stock(net, **more), more.get("form")
    if not st.W.kid or form and not reads(st, form[1] if type(form) is tuple else form):
        return False
    ask = ask and (dict(su=st.W.setup(st.W.all, form="pages")) if ask == "other" else {})
    run = (lambda: (lambda again: again and st.run(again))(st.renew(*st.batch(1, 1, 0)[0]))) if "F" in st.W.pro["opts"] else st.run
    return (ask is None or Outsider(st.W).rely(kid=st.W.kid, pk=st.W.K.pk, **ask)) and some(12, lambda: (lambda R: released(st, R) and st.c.finish(R, 0))(run()))


def admitted_late(net):
    """A set-up on AES was joined under the static theorem. It is admitted for a key of Theorem 1, which signs."""
    st = Stock(net, thm=0, form="AES")
    return second(st, thm=1) and reads(st, "AES") and some(12, lambda: (lambda R: released(st, R) and st.c.finish(R, 0))(st.run()))


def steer(W, **more):
    W.pro = dict(W.pro, **more)
    [setattr(p, "profile", W.pro) for p in W.p.values()]


def second(st, **more):
    """A second key, by default under a profile whose garblers start one holder later."""
    steer(st.W, **(more or dict(first=1)))
    st.W.kid = st.W.key()
    return st.W.kid


def fields(net, how):
    """The cheater 2 stands in each field of the keys of a verdict at the index 0, so the index names no field of an honest garbler."""
    st = Stock(net, row="2f", corrupt=(2,), **(dict(M=5, opts="1") if how == "S" else {}))
    if how == "list":      # the same machines, one number earlier
        first = st.W.p[3].garblers(*(lambda a: (st.W.p[3].items[a], a))(st.batch(1, 1, 0)[0][0]))
        st = Stock(net, row="2f", names=(2, 3, 4, 5, 1), callers=st.W.callers)
        got = st.batch(1, 1, 0)
        return got and first[1] == 2 and st.W.pro["names"][st.W.p[3].garblers(st.W.p[3].items[got[0][0]], got[0][0])[0] - 1] == 2
    if how == "profile":
        got = [st.batch(1, 1, 0), second(st) and st.batch(1, 1, 0)]
    elif how == "theorem":      # the second profile names Theorem 1
        got = [st.batch(1, 1, 0), second(st, thm=1, first=1) and st.batch(1, 1, 0, turn=0)]
    else:
        got = [st.batch(1, 1, 0, **x) for x in ([dict(turn=t) for t in range(4)] if how == "turn" else [dict(S=S) for S in combinations(st.W.all, 3)])]
    lists = {st.W.p[j].garblers(st.W.p[j].items[a], a) for x in got if x for a in x[0] for j in (3,)}
    return all(any(G[i] == 2 for G in lists) for i in (0, 1))


def two_keys(net, **more):
    """Three rounds. Lists under a second key, with a secret of its own, name attempts of the first. The test then reads u of the first key, and a response opens that the test on the second key refuses.
    The judge moves D by the gap between both values of u."""
    st = Stock(net)
    W, C, K = st.W, st.W.C, OTHER()
    state, use = lambda: dict(K=W.K, pub=W.pub, kid=W.kid, kids=W.kids, pro=W.pro), lambda key: vars(W).update(key)
    one = state()
    W.K, W.pub = K, Public(K)
    if not second(st, **more):
        return False
    two = state()
    for _ in range(50):
        use(one)
        pool = st.batch(8, 1, 0)[0]
        use(two)
        for a in pool:
            R = st.run([a])
            if not R:
                return False
            gap = int(st.c.pick(R, 0)[3] @ (K.u(st.x(a)["x"]) - KEYS[0].u(st.x(a)["x"])))
            if released(st, R) and not W.truth[st.c.rec[R["pos"][0][1]]["lab"]]["bits"][C.first((R["D"][0] + (gap * PP + 2 ** (C.n - 1) >> C.n)) % PP)]:
                return True


def inputs(net, equal):
    """Inputs of first tables or of covers: one address meets the keys of several rows, or two of these keys are equal."""
    st = Stock(net, row="2f", corrupt=())
    st.batch(2, 1, 0)
    rows = sum(st.W.C.primes) * 4
    if equal is None:
        return max(map(len, st.W.covers.values())) == 2
    return sum(map(len, st.W.inputs.values())) < rows if equal else max(map(len, st.W.inputs.values())) == 5


def past(net, how, **later):
    """More runs than the caps allow: two set-ups, two keys at a holder, or two deals at the dealer. later changes the profile after the first key."""
    W = Land(net, Place, corrupt=(), caps=(2, 2 if how in ("keys", "deals") else 9))
    steer(W, **later)
    if how == "deals":
        return all([W.key(deliver=False) for _ in range(2)])
    if how == "keys":
        W.dealer.count = -9      # further dealers
        return all([W.key() for _ in range(2)])
    if how == "failed":
        [W.setup(W.all, fail=True) for _ in range(3)]
        return len(W.p[2].joined) == 3
    W.setup(W.all)
    [p.restart() for p in W.p.values() if how == "restart"]
    return W.setup(W.all) is not None


ONE, SLOTS, SETS = dict(M=5, opts="1"), dict(slots=(0, 7)), ((1, 2, 3), (3, 4, 5), (1, 3, 5))
HONEST = (signs("Theorem 2, 3 of 4 preparers among 5 holders, row 3", 8), signs("the same, row 2f", 6, row="2f"), signs("the same, row 2, two slots", 6, row="2", **SLOTS),
          signs("Theorem 2, option (1), three sets of 3 among 5, row 2f", 6, SETS, row="2f", **ONE), signs("Theorem 2, 5 of 5 preparers among 6, degree 2, row 2f", 4, N=6, M=5, f=2, T=5, row="2f", corrupt=(1, 6)),
          signs("Theorem 1, pages, row 3, a fall", 8, thm=1, corrupt=(), fall=(4, 2)), signs("Theorem 1, pages, turns, row 2f, a fall", 6, thm=1, row="2f", corrupt=(), fall=(4, 2)),
          signs("Theorem 1, streams from F, two slots, row 3, a fall", 6, thm=1, form="F", corrupt=(), fall=(4, 4), **SLOTS), signs("Theorem 1, option (1), turns, row 2, a fall", 6, SETS, thm=1, row="2", corrupt=(), fall=(3, 1), **ONE))
P = lambda play, *a, **k: [lambda net: play(net, *a, **k)]
OTHERS, OTHER = (dict(opts="5"), dict(opts="5", row="2f"), SPREAD, dict(FOUR), dict(opts="F")), lru_cache(None)(lambda: Key(np.random.default_rng(78)))
TURN, ABSENT = dict(how=dict(turn=3), first=1), dict(how=dict(S=(2, 3, 4)), N=4, opts="1", first=1)      # the rule gives the garblers 2 and 3, and the turn or S gives 1 and 2
both = lambda *xs: sum((P(signed, thm=t, **x) for t in (1, 2) for x in xs), [])
TABLE = (
    ("dealer of a key", "A6, a dealer of the key apart from the holders: s1 at one fall", P(on_a_host, "key")),
    ("dealer of a set-up, dealer at admission", "A6, a dealer of the set-up apart from the holders, at its deal and at an admission: s1 from one response and one fall", P(on_a_host, "set-up")),
    ("dealer at admission", "A6, this dealer at an admission: the same, on a set-up of the static theorem", P(on_a_host, "set-up", late=True)),
    ("own garblers", "A11, garblers from the record: a refused response opens", P(offered, dict(told=(1,)))),
    ("owner in a cover", "A13, the owner in a cover: the same, beside an honest garbler", P(one_cover) + P(one_cover, thm=1, how=dict(turn=0))),
    ("name in a stream", "A12, the name: s1 from two responses", P(two_releases, "two batches") + P(two_releases, "two batches", row="2f")),
    ("whole name", "A12, the whole name, where two bytes stand for a short form: the same", P(two_releases, "fitted")),
    ("index in a stream", "A12, the index: the same", P(two_releases, "one batch")),
    ("value in a stream", "A12, the name of the value: a refused response opens, with no cheater", P(no_seed)),
    ("owner in a stream", "A12, the owner: s1, from two points of a preparer that was absent", P(absent)),
    ("holder of a blind", "A12, the holder of a blind: a response on a picked coin", P(coins, "blind", opts="") + P(coins, "blind", "2f", opts="")),
    ("origins on record", "A15, origins: an outsider takes a key that one fall gives", P(on_a_host, "key", True) + P(on_a_host, "set-up", True)),
    ("cap on set-ups", "A8, set-ups: a third one", P(past, "set-ups")),
    ("cap on keys", "A8, keys at a holder: a third one", P(past, "keys")),
    ("cap at a dealer", "A8, deals at a dealer: a third one", P(past, "deals") + P(past, "deals", thm=1)),
    ("cap on set-ups, one profile", "A8 with A4, under a later profile for Theorem 1: a third set-up", P(past, "set-ups", thm=1)),
    ("cap on keys, one profile", "the same: a third key", P(past, "keys", thm=1)),
    ("failed runs count", "A8, failed runs: three more set-ups start", P(past, "failed")),
    ("counts over restarts", "A8, A16, counts over restarts: a third set-up", P(past, "restart")),
    ("one profile", "A4, one profile: the cheater stands in each field", P(fields, "profile") + P(fields, "theorem")),
    ("one list", "A4, one list of holders: the same", P(fields, "list")),
    ("no turn", "A10, no turn: the same", P(fields, "turn")),
    ("garblers read no S", "A11, garblers apart from S: the same", P(fields, "S")),
    ("kid of the items", "the test of the main file on kid, under one profile: a list of one key opens a response on an attempt of another, which its own test refuses", P(two_keys, first=0)),
    ("one profile, kid of the items", "this with A4, under a later profile: the same", P(two_keys)),
    ("prime in the input", "A13, the prime: one address meets five keys", P(inputs, False)),
    ("garbler in a cover", "A13, the garbler of a cover: one address meets two keys", P(inputs, None)),
    ("options", "A1, options: a key signs under (2)", both(SPREAD)),
    ("options", "the same under (4)", both(FOUR)),
    ("options", "the same under (5), in three rounds and in two", both(*OTHERS[:2])),
    ("options", "the same under fresh noise", both(dict(opts="F"))),
    ("form of streams, form at admission", "A5, the form of streams, at a join and at an admission: a key signs on AES, or on pages for Theorem 2", P(signed, thm=1, form="AES") + P(signed, form="AES") + P(signed, form="pages")),
    ("terms as joined, form at admission", "A5, the copy of the form, which the holder then keeps, with the test at an admission: a key signs on AES", P(signed, form=("F", "AES"))),
    ("form at admission", "A5, the form at an admission: the same, on a set-up of the static theorem", P(admitted_late)),
    ("options on record", "A15, options: an outsider takes a key under (2), (5) or fresh noise, and it signs", P(signed, "own", thm=0, **SPREAD) + P(signed, "own", thm=0, opts="5") + P(signed, "own", thm=0, opts="F")),
    ("form on record", "A15, the form: an outsider takes a key on AES, and it signs", P(signed, "own", thm=0, form="AES")),
    ("set-up of the key", "A15, the set-up of the key: the same, on reports for another set-up", P(signed, "other", thm=0, form="AES")))
IDLE = (
    ("options", "A1: a fall after a false coin", sum((P(late_fall, thm=1, **x) for x in OTHERS), [])),
    ("form of streams, form at admission", "A5: the same, and two responses", P(late_fall, thm=1, form="AES") + P(two_releases, "two batches", form="AES") + P(two_releases, "two batches", form="pages")),
    ("one profile", "A4: an attempt of one key in a list of another", P(two_keys)),
    ("one profile", "A4, beside the caps: a third set-up or key under a later profile for Theorem 1", P(past, "set-ups", thm=1) + P(past, "keys", thm=1)),
    ("dealer of a set-up", "A6, the test at the deal of a set-up alone: s1 from one response and one fall", P(on_a_host, "set-up")),
    ("form of streams", "A5, the test at a join alone: a key signs on AES", P(signed, thm=1, form="AES")),
    ("terms as joined", "A5, the test on the copy alone, which the holder then keeps: the same", P(signed, form=("F", "AES"))),
    ("terms as joined, form at admission", "A5, the copy, which the holder then keeps: two responses", P(two_releases, "two batches", form=("F", "AES"))),
    ("garbler in a cover", "A13, the garbler of a cover: the accept seed of an honest garbler, from the rows", P(one_cover) + P(one_cover, thm=1, how=dict(turn=0))),
    ("salt as it is", "A9: two responses", P(two_releases, "two batches")),
    ("no turn", "A10: the accept seed of a cheater, alone or with differences of rows", P(offered, {}, **TURN) + P(one_cover, **TURN)),
    ("garblers read no S", "A11, S: the same", P(offered, {}, **ABSENT) + P(one_cover, **ABSENT)),
    ("name unhashed", "A12, no hash of the name: two responses", P(two_releases, "two batches") + P(two_releases, "one batch")),
    ("no page key", "A12, no key of a page: the same", P(two_releases, "two batches") + P(two_releases, "one batch")),
    ("prime in the input", "A13, the prime: two rows under one stream", P(inputs, True)),
    ("options on record", "A15, options: a fall after a false coin", P(late_fall, {}, thm=0, opts="5")),
    ("form on record", "A15, the form: the same", P(late_fall, {}, thm=0, form="AES")))


def stops():
    """What refuses a move when one rule alone is dropped. Where a cheater becomes a garbler nobody refuses, and its move fails until the covers show the accept seed of the honest garbler."""
    for rule, text, plays, want in (
            ("one profile", "A4, a list of one key on an attempt of another", P(two_keys), {"kid of the items"}),
            ("one profile", "A4, a third set-up or key", P(past, "set-ups", thm=1) + P(past, "keys", thm=1), {"cap on set-ups", "cap on keys"}),
            ("dealer of a set-up", "A6, the test at the deal of a set-up", P(on_a_host, "set-up"), {"dealer at admission"}),
            ("form of streams", "A5, the test at a join", P(signed, thm=1, form="AES"), {"form at admission"}),
            ("terms as joined", "A5, the test on the copy, which the holder then keeps", P(signed, form=("F", "AES")), {"form at admission"})):
        nets = [Ours(i, [rule]) for i in range(len(plays))]
        won, by = any([p(n) for p, n in zip(plays, nets)]), {r for n in nets for _, _, r in n.refused}
        check("%s: refused by %s" % (text, ", ".join(sorted(by))), not won and by == want)
    for rule, text, more in (("no turn", "A10", TURN), ("garblers read no S", "A11, S", ABSENT)):
        nets = [Ours(0, drop) for drop in ([rule], ["owner in a cover"], [rule, "owner in a cover"])]
        got = [bool(one_cover(n, **more)) for n in nets]
        check("%s: the cheater garbles beside one honest holder and nobody refuses; a refused response opens only with the owner in a cover dropped too" % text, got == [False, False, True] and not nets[0].refused)


def values():
    rng, n0, n = np.random.default_rng(5), comb(25, 8), 20000
    sets = np.fromiter((u for U in combinations(range(25), 8) for u in U), np.int8).reshape(n0, 8)
    made = (sets.sum(1, dtype=np.int64) % 17 < 8 - (sets < 8).sum(1) - 1).mean()      # cheaters outside U have the lowest ranks there, and the maker and the next holder have the ranks sum and sum + 1
    check("A12, the set: in the set-up of the engine the cheaters 0 to 7 among 25 are maker and next holder of %.2f of the seeds, which they can make equal" % made, made > 0.1)
    frac, toss = rng.random(n), rng.random(n)
    one, rest = np.floor(frac + toss) - frac, lambda k: rng.normal(0, sqrt(k / 6), n)      # the error of one scaled piece, and a sum of k of them
    tied, free = ((abs(x) > 10.9 * sqrt(n0)).mean() for x in (n0 // 10 * one + rest(n0 - n0 // 10), rest(n0)))
    check("A12, the set: if a tenth of the 1,081,575 seeds among 25 are equal and read one stream, the known error passes the margin in %.2f of %d draws, and else in %.2f" % (tied, n, free), tied > 0.5 and free == 0)
    names = [i.to_bytes(2, "little") for i in range(2 ** 16)]
    load = [Counter(Counter(map(f, names)).values()) for f in (lambda x: flow(2, "pieces", x), lambda x: x)]
    share = [1 - x[1] / 2 ** 16 for x in load]
    check("A12, no hash of the name: among all names of two bytes %.2f share a hash of two bytes with another, up to %d at once, and %.2f share the name itself" % (share[0], max(load[0]), share[1]), share[0] > 0.6 and share[1] == 0)


if __name__ == "__main__":
    print("1. Signing, and 2. moves: plays that work with the rule dropped, and under all rules")
    controls(check, TABLE, IDLE, HONEST, Ours)
    print("   %d plays in %d rows that work, and %d idle rows with %d plays" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE), sum(len(r[2]) for r in IDLE)))
    print("3. What stops a move with one rule dropped")
    stops()
    print("4. On values")
    values()
    sys.exit(1 if bad else 0)
