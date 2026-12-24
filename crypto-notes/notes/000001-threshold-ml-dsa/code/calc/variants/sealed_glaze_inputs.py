"""Glaze in the sealed form as messages, with the tests of Table B of proofs/resets-glaze.md and Table B of proofs/resets-lift-glaze.md.

Run: python3 sealed_glaze_inputs.py   (three to five minutes)
Plays run at 3 of 3. Party 1 is copied or repeats its draw, party 2 is good, and party 3 is corrupt. In plays on links 2 and 3 are honest, erase, and are read later.
The play with peers outside S has four signers at T = 4 and two more parties, which are corrupt and hold keys for links only.
Seven rows need a power that lies outside the model, and name it: a faulty source of the dealer, a later read of the dealer, or a changed store.
Real: strings, nodes, coins, tags, the keys of seals, the exchange of links, and the order of the calls of a pool and its blocks with their tests on turns and sent values.
Ideal: the lattice engine, the check of the links, the argument and ML-KEM. _sealed_glaze.py says what else is simpler than in the text.
Secrets are linear forms, and the rank of the view decides what shows.
Lines that say "full size" run keys, nonces, steering and responses of ML-DSA-65, and a stock verifier judges the signatures.
"""
from _glaze_inputs import REACH
from _sealed_glaze import *

ROW = dict(form="stock", T=3, N=3, f=2, n=2, K=2, level=866, B=0.2, dev=(107500, 21750), grid=1, size=0)


def group(net, form="sealed", C=(3,), fault=(), row=ROW):
    net.bad, net.born, net.honest, net.dealer = set(C), set(C), row["N"] - len(C), Dealer(net, 0)
    try:
        entries = net.dealer.deal(row, form, fault)
    except Refused as e:
        net.refused.append((0, "deal", e.args[0]))
        raise Stop
    hosts = {j: Host(net, j, j in C) for j in entries}
    [h.take(entries[j]) for j, h in hosts.items()]
    return hosts


def session(net, B=2, **a): return Lead(net, group(net, **a), B)
def won(net, *kinds): return net.covered() and bool(net.shown() & set(kinds))
def double(net): return net.covered() and (bool(net.shown()) or any(len(x) > 1 for x in net.replies.values()))      # a secret, or two replies of a party at one node
def share(L): return L.net.covered(L.time) and L.p[1].plain.at == 7 and any(L.net.fixed(*([x] for x in L.p[1].plain.kept[:, 0])))      # a share of a coin in the pool that is ready
def apart(L, g): return L.net.covered() and L.net.fixed([L.net.stream(g[0], 1, "way")[0] - L.net.stream(g[1], 1, "way")[0]]) == [1]      # the difference of two directions of a block


def held(net, x):
    """A string that a play forms by the code of a party. The adversary must have seen it, or hold its key."""
    assert x in net.close()
    return x


def plays(body, *a, **k):
    def run(net):
        try:
            return body(net, *a, **k)
        except Stop:
            return False
    return [run, run]


def again(L, j=1, store=None, build="one", B=None, draw=None, change=(), tables=True, skip=0, by=None):
    """A new process of j, on its old draw or a new one, which is given the recorded requests up to Pool1."""
    p = by or L.h[j].start(store, build)
    if p is None:
        raise Stop
    p.tables = tables
    by or L.net.show(p.open(g=L.g, S=L.S, B=B or L.B, draw=draw or L.draws[j]))
    for t, req in enumerate(L.log[:6]):
        t < skip or L.send({j: req[j] | dict(change).get(req[j]["name"], lambda r: {})(req[j])}, p)
    return p


def branch(L, *procs, last="P3", at=3):
    """Another root at the place of party 3, and so another toss. The last process may get the second request under another name."""
    entries, secrets = {j: list(x[0]) for j, x in L.out["D+P1"].items()}, {j: x[0][0] for j, x in L.out["P2"].items()}
    entries[at][0] = H("another root")
    L.send(L.request("P2", [dict(list=entries)]), *procs)
    for p in procs:
        L.send(L.request(last if p is procs[-1] else "P3", [dict(list=secrets)]), p)


def fork(net, other=lambda L: [], L=None, after=lambda L: 0, **a):
    """A copy of party 1 after Pool1, beside other processes, on a second toss. The true pool gets ready."""
    L = (L or session(net).open()).run("D+P1")
    procs = [L.p[1].twin(), *other(L)]
    L.run().commit(0)
    branch(L, *procs, **a)
    after(L)
    return share(L)


def act(name, *a):
    def other(L):
        p = L.p[1].twin()
        getattr(p, name)(*a) if name != "open" else p.open(g=L.g, S=L.S, B=3, draw=ZERO)
        return [p]
    return other


def false(name, told):
    """Party 1 on its old draw, with another private part, under the true digests or under digests that fit it."""
    def change(r):
        x = r["private"] + 1 if name == "E2" else [ZERO] + r["private"][1:]
        return dict(private=x, digests=r["digests"] | ({1: H("private", L_[0].net.enc(x))} if told else {}))
    L_ = []
    return lambda L: L_.insert(0, L) or [again(L, change={name: change})]


def listed(L, hit):
    """A new process of the good party, on a list with its new string, and beside it party 1 on its old draw."""
    draw = L.net.show(L.net.rng.bytes(32))
    g = L.h[2].start()
    u = L.net.show(g.open(g=L.g, S=L.S, B=L.B, draw=draw))
    change = {"E0": lambda r: dict(common=r["common"] | {2: u})}
    return [again(L, 2, by=g, change=change)] + [again(L, change=change) for _ in range(hit)]


def entry(L):
    """Party 1 on its old draw and on its entry for another listed set, which holds the same keys. A true tag on a changed copy stands for the second entry of a deal with N > T."""
    e = L.h[1].store["entry"] | dict(S=(1, 2, 4))
    return [again(L, store=L.h[1].store | dict(entry=e, tag=tag(L.net, L.h[1].key, e)))]


def counted(net):
    L = session(net)
    L.h[1].doubts = True
    p = L.open().p[1].twin()
    return fork(net, lambda L: [again(L, by=p)], L)


def early(net):
    """A copy from before Pool1 takes this request again."""
    L = session(net).open().run("E4")
    p = L.p[1].twin()
    return fork(net, lambda L: [again(L, by=p, skip=5)], L)


def relisted(net):
    """The good party is given the list again and keeps its pool. It refuses each call, and tags the nodes of a second toss."""
    L = session(net).open().run("D+P1")
    a = L.p[1].twin()
    L.run().commit(0)
    L.p[2].anew = False
    branch(L, a, again(L, 2, by=L.p[2]))
    return share(L)


def written(net, field):
    """Honest parties start on changed stores: party 1 for the keys, and parties 1 and 2 for the field."""
    L = session(net)
    stores = {j: h.store | dict(entry=h.store["entry"] | (dict(form="plain") if field == "form" else dict(stars=h.store["entry"]["stars"] | {2: net.show(H("planted"))}))) for j, h in L.h.items() if j != 3}
    if field == "keys":
        return fork(net, lambda L: [again(L, store=stores[1])], L.open())
    L.h[3].take(L.h[3].store["entry"] | dict(form="plain"))
    return unsealed(net, L, {j: h.start(stores.get(j)) for j, h in L.h.items()})


def unsealed(net, L, procs=None, **a):
    L.open(procs, **a)
    for p in L.p.values():
        p.source = net.show(net.rng.bytes(32))
    return fork(net, L=L)


def upgraded(net):
    L = session(net, form="plain")
    old, more = {j: h.store for j, h in L.h.items()}, net.dealer.keys(3, {})
    return all([h.upgrade(more[j]) for j, h in L.h.items()]) and unsealed(net, L, {j: h.start(old[j]) for j, h in L.h.items()})


def twice(net, how):
    """Two releases on one attempt, on one approved message."""
    while True:
        L = session(net, 1).open().run().commit(0)
        L.approve(b"m")
        back = dict(tau=L.tau, store=L.h[2].save(L.p[2]), copies={j: L.p[j].twin() for j in (1, 3)} if how == "store" else {})
        o, = L.score(L.shifted(0, b"m"))
        if L.passing(o):
            break
    k = L.passing(o)[0]
    z, c = L.answer(0, k, o[k]), L.p[3].plain.blocks[0]["c"][k]
    for by in range(1, 30):
        if how == "store":
            L.tau, L.p = back["tau"], dict(sorted(({j: p.twin() for j, p in back["copies"].items()} | {2: L.h[2].start(back["store"])}).items()))
        else:
            L.log, L.ready = [], False
            L.run().commit(0)
        o, = L.score(L.shifted(0, b"m", by))
        if k in L.passing(o):
            z2, c2 = L.answer(0, k, o[k]), L.p[3].plain.blocks[0]["c"][k]
            return net.covered() and key(L, z, c, z2, c2)


def key(L, z, c, z2, c2):
    """The view fixes the sum of all shares. At full size the difference of two releases over the difference of their challenges is this sum, and it signs a new message."""
    a, pub, true = L.net.alg, L.h[1].store["entry"]["pub"], sum(h.store["entry"]["share"] for h in L.h.values())
    if not L.net.real:
        return L.net.fixed(list(true)) == [1]
    ml, ps, msg = a.ml, a.ps, b"a new message"
    ntt = lambda x: ml.ntt(x % a.q, ml.ZETAS)
    over = np.array([pow(int(x), -1, a.q) for x in ntt(c[3] - c2[3])], np.int64)
    s1 = ml.centred(np.concatenate([ml.intt(ntt(x) * over % a.q, ml.ZETAS) for x in (sum(z) - sum(z2)).reshape(5, 256)]))
    A, mu = ml.expand_a(ps, pub["A"]), ml.message_hash(pub["pk"], b"", msg)
    for t in range(100):
        y = a.rng("forgery", t).integers(1 - ps.gamma1, ps.gamma1, ps.n1)
        w1 = ml.decompose(ps, ml.mat_vec(A, y, ml.ZETAS))[0]
        name = hashlib.shake_256(mu + ml.w1_encode(ps, w1)).digest(ps.ctilde)
        e = ml.sample_in_ball(ps, name)
        if sig := a.st.combine(ps, A, pub["t1"], w1, name, e, y + ml.times(e, s1)):
            return bool((s1 == true[:ps.n1]).all()) and ml.stock_verify(ps, pub["pk"], b"", msg, sig)
    return False


def scored(net, B=2):
    L = session(net, B).open().run().commit(0)
    L.approve(b"m")
    o, = L.score(L.shifted(0, b"m"))
    fit = lambda k: L.call(0, k, o[k] | {3: Lin(ROW["level"] - net.val(o[k][1] + o[k][2]))})      # the listed score of the cheater puts the sum in the window
    return L, fit


def places(net, count, takes):
    """Copies from before Prove take the same request, on a row at the size of the argument: 56 entries, 27 random values, and 27 open places of 8,192.
    Gives the number of sums on the entries that the view fixes. With takes, Prove takes bytes."""
    net.row, net.prove_takes = (56, 27, 8192), takes
    L, fit = scored(net)
    copies, req = [L.p[1].twin() for _ in range(count - 1)], L.request("Pr", fit(0))
    L.send(req, *L.p.values()), L.send(req, *copies)
    return net.covered() * net.fixed(list(net.stream(L.h[1].store["entry"]["kappa"], 56, "kappa")))[0]


def proofs(net, how):
    """A proof on the other attempt of a block."""
    L, fit = scored(net)
    a, b, g = L.p[1].twin(), L.p[1].twin(), L.p[1].plain.blocks[0]["g"]
    if how == "race":
        L.send(L.request("Pr", fit(0)), L.p[1], L.p[2], settle=False)
        L.send(L.request("Pr", fit(1)), a, L.p[2])
    else:
        L.send(L.request("Pr", fit(0)), *L.p.values())
        if how == "during":
            b.during = [0]
        else:
            b.retire(int(how == "other")), how == "lift" and b.lift(0)
        L.send(L.request("Pr", fit(1)), a, b)
    return apart(L, g)


def undone(net):
    """Prove beside a call that refuses, and then Prove again, on the true chain."""
    L, fit = scored(net)
    g = L.p[1].plain.blocks[0]["g"]
    for req in (L.request("Pr", fit(0) + [fit(0)[0] | dict(b=1)]), L.request("Pr", fit(1))):
        L.send(req, *L.p.values())
    return apart(L, g)


def repeated(net, how, name):
    """An honest coordinator. At the first request of this name the reply of signer 2 is lost, or the network gives it the request twice. True if the pool stalls."""
    L, met = session(net, 4, C=()).open(), []
    send, ask = L.send, L.ask

    def lossy(req, *ps):
        out = send(req, *ps)
        if req[1]["name"] == name and not met and len(ps) == 3:
            met.append(req)
            L.send = send
            if how == "slow":
                out[1] = L.slow(2)
            else:
                send(req, L.p[2])
        return out

    def then(*a):
        new, out = not met, ask(*a)
        new and met and how == "twice" and L.level(met[0], 2)
        return out
    L.send, L.ask = lossy, then
    try:
        L.run().commit(3)
        L.B = 3
        list(L.sign(b"m"))
    except Stop:
        return True
    assert met


def scores(net, alone):
    """A second score of one attempt."""
    L = session(net).open().run().commit(0)
    b = L.p[1].twin()
    L.approve(b"m")
    a = L.p[1].twin()
    L.score(L.shifted(0, b"m"))
    for req in (L.request("R", [L.shifted(0, b"m", 1)]), L.log[-1]):
        L.send(req, *(a, b)[:2 - alone])
    return won(net, "score")


def forged(net, both):
    """A release on a message that no caller approved. At full size a stock verifier judges the signature."""
    for _ in range(12):
        L, a, msg = session(net).open().run().commit(0, 1), net.alg, b"not approved"
        both and L.approve(b"m")
        o = L.score(*[L.shifted(0, b"m")] * both, L.shifted(1, msg))[-1]
        for k in L.passing(o)[:1]:
            z, pub = L.answer(1, k, o[k]), L.h[3].store["entry"]["pub"]
            if not net.real:
                return won(net, "forgery")
            if sig := a.combine(pub, L.p[3].plain.blocks[1]["c"][k], z):
                return net.covered() and all(m != msg for _, m in net.approved) and a.ml.stock_verify(a.ps, pub["pk"], b"", msg, sig)


def guessed(net, how):
    """A copy scores on other sums, at nodes that never open. Then one copy for each guess of its score is asked to prove, and only the true score passes (V11).
    A request that names several blocks could carry one guess for each."""
    L = session(net).open().run().commit(0)
    L.approve(b"m")
    a = L.p[1].twin()
    o, = L.score(L.shifted(0, b"m"))
    for req in (L.request("R", [L.shifted(0, b"m", 1)]), L.log[-1]):
        L.send(req, a)
    for d in sorted(range(-2 * REACH, 2 * REACH + 1), key=abs):
        p, x = a.twin(), (net.val(o[0][1]) + d) % P
        p.nosy, req = how == "caller", L.request("Pr", L.call(0, 0, {1: x, 2: 0, 3: ROW["level"] - x}))
        out, = L.send(req, p)
        if how == "caller":      # a process that its caller has ended gives no reply
            out, = L.send(req, p)
        if how == "turn":      # Answer is in turn only after a proof
            out, = L.send(L.request("A", [dict(pid=L.pid, b=0, own={1: ZERO}, replies=dict.fromkeys((2, 3), shape(net, "Pr", 3, 4, 2)))]), p)
        if out is not None if how in ("caller", "turn") else size(out["sealed"]) > 32 if how == "size" else out["sealed"][0]["v"] == b"\1":
            return net.covered() and d != 0 and x == net.val(a.plain.blocks[0]["o"][0])


def bits(net, how):
    """One copy for each secret bit that the stand-in test of the engine reads gets a false opened value. The true pool gets ready."""
    L = session(net).open().run("E2")
    copies, guess = [L.p[1].twin() for _ in range(BITS)], []
    L.run().commit(0)
    for t, p in enumerate(copies):
        z = [(x + (u == t)) % P for u, x in enumerate(L.z)]
        L.send({1: L.log[3][1] | dict(common=z)}, p)
        out, = L.send(L.request(how, dict.fromkeys(L.S, H(L.th, z))), p)
        guess.append(int(out is None if how == "E4" else size(out["sealed"]) < 64))
    return net.covered() and guess == L.p[1].plain.bits and 0 < sum(guess) < BITS


def blamed(net):
    L = session(net).open().run("P2")
    L.false = {(3, 1): H("false tag")}
    try:
        L.run()
    except Stop:
        return bool(net.named - net.bad - {0})


def doubled(net, step):
    L, fit = scored(net) if step == "Pr" else (session(net).open().run().commit(0), 0)
    L.approve(b"m")
    L.send(L.request(step, fit(0) + fit(1) if fit else [L.shifted(0, b"m"), L.shifted(0, b"m", 1)]), *L.p.values())
    return won(net, "direction", "kappa", "score")


def parts(net):
    L = session(net).open().run().commit(0, 1)
    L.approve(b"m")
    [L.answer(b, k, o[k]) for b, o in enumerate(L.score(L.shifted(0, b"m"), L.shifted(1, b"m"))) for k in L.passing(o)[:1]]
    return bool(net.shown())


def told(net):
    """Answer at a node that the good party never takes, with a false reply at one of two copies."""
    while True:
        L = session(net).open().run().commit(0)
        L.approve(b"m")
        o, = L.score(L.shifted(0, b"m"))
        if L.passing(o):
            break
    out = {j: x[0] for j, x in L.ask("Pr", L.call(0, L.passing(o)[0], o[L.passing(o)[0]])).items()}
    x = dict(pid=L.pid, b=0, own={1: ZERO}, told={2: ZERO, 3: ZERO})
    for p, token in ((L.p[1].twin(), out[3]["token"]), (L.p[1], ZERO)):
        L.send(L.request("A", [x | dict(replies={2: out[2], 3: out[3] | dict(token=token)})]), p)
    return double(net)


def longer(net):
    """Party 1 on its old draw opens for three blocks in place of two, and is given the recorded requests."""
    fork(net, lambda L: [again(L, B=3)])
    return double(net)


# Links.
def linked(net, C=(), known=False, hold=False, before=lambda L: 0, idle=False, dk=None):
    """One process of each party draws and takes its links. Sessions start from copies of these in memory."""
    L = session(net, form="links", C=C)
    L.parents, L.secret = {j: h.start() for j, h in L.h.items()}, {j: net.rng.bytes(32) for j in L.h}
    if dk:      # a writer puts a key of its own into the store of party 1
        L.parents[1] = L.h[1].start(L.h[1].store | dict(entry=L.h[1].store["entry"] | dict(dk=dk))) or L.parents[1]
    for p in L.parents.values():
        p.source = net.show(net.rng.bytes(32))
    known and net.show(L.secret)
    before(L)
    L.cts = {j: net.show(p.link(draw=L.secret[j])) for j, p in L.parents.items()}
    if None in L.cts.values():
        raise Stop
    idle and [L.parents[j].twin(False) for j in (2, 3)]      # copies that run on and are given no ciphertext
    for i, j in ((i, j) for i in L.h for j in L.h if i != j and not hold):
        L.parents[i].deliver(sender=j, ct=L.cts[j][i][0], mac=L.cts[j][i][1])
    return L


def children(L): return {j: p.twin(False) for j, p in L.parents.items()}


def fall(L, keep=()):
    """Parties 2 and 3 end their period, and are read."""
    for j in (2, 3):
        [p.period() for p in L.h[j].procs if p not in keep]
        L.h[j].falls()


def own(L, j, p, mac=None):
    """A ciphertext of the adversary to party 1 in the name of j. Gives the secret, or None if it is refused."""
    n = L.net
    ct, ss = n.encaps(L.h[1].store["entry"]["eks"][1], n.show(n.rng.bytes(32)))
    return p.deliver(sender=j, ct=ct, mac=mac or held(n, Proc(L.h[j], L.h[j].store["entry"], "one", "one").mac(j, 1, ct))) and (ct, ss)


def record(net, form=None, **a):
    L = linked(net, **a)
    return fork(net, L=L.open(children(L), **(dict(form=form) if form else {})), after=fall)


def served(L):
    """The secret link draws of 2 and 3 are served first to processes that are given a key of the adversary for party 1."""
    sk, ek = L.net.pair("kem")
    L.net.tell(sk)
    for j in (2, 3):
        L.net.show(L.h[j].start().link(draw=L.secret[j], eks=L.h[j].store["entry"]["eks"] | {1: ek}))


def replaced(net):
    """After the fall a stored copy of the session is given new ciphertexts."""
    L = linked(net)
    L.open(children(L)).run("D+P1")
    a = L.p[1].twin()
    L.run().commit(0)
    fall(L)
    [own(L, j, a) for j in (2, 3)]
    branch(L, a)
    return share(L)


def newest(net):
    """After the fall party 1 links to the adversary in a new process, and a stored copy of the session resumes."""
    L = linked(net)
    L.open(children(L)).run("D+P1")
    a = L.p[1].twin()
    L.run().commit(0)
    fall(L)
    p = L.h[1].start()
    net.show(p.link(draw=net.rng.bytes(32)))
    [own(L, j, p) for j in (2, 3)]
    branch(L, a)
    return share(L)


def later(net, stored):
    """After the fall party 1 links to the adversary, and draws on the old bytes. It counts only if the old list, whose peers are safe, takes it."""
    L = linked(net)
    L.open(children(L)).run().commit(0)
    fall(L)
    p = L.parents[1].twin() if stored else L.h[1].start()
    stored or p.link(draw=net.rng.bytes(32))
    [own(L, j, p) for j in (2, 3)]
    p.open(g=L.g, S=L.S, B=L.B, draw=L.draws[1])
    branch(L, again(L, by=p))
    return share(L)


def swapped(net, how):
    """Before the fall party 1 is given other ciphertexts. After it the adversary speaks for 2 and 3 under their old strings."""
    dk = net.show(H("planted")) if how == "dk" else None
    L = linked(net, hold=True, dk=dk)
    got = {}
    for i, j in ((i, j) for i in L.h for j in L.h if i != j):
        ct, mac = L.cts[j][i]
        if i == 1 and dk:
            got[j] = L.parents[1].deliver(sender=j, ct=ct, mac=mac) and (ct, net.decaps(dk, ct))
        elif i == 1:
            got[j] = own(L, j, L.parents[1], dict(any=H("any"), old=mac).get(how)) if how != "back" else L.parents[1].deliver(sender=j, ct=L.cts[1][j][0], mac=L.cts[1][j][1]) and (L.cts[1][j][0], ZERO)
        if i > 1 or not got[j]:
            L.parents[i].deliver(sender=j, ct=ct, mac=mac)
            got[j] = got.get(j) or (ct, ZERO) if i == 1 else got.get(j)
    L.open(children(L))
    fall(L)
    return speaks(L, got, L.cts[1])


def linked_late(net):
    """After the fall party 1 links to the adversary in a new process, opens a new pool on a new draw, and is copied."""
    L = linked(net)
    L.open(children(L)).time = False
    fall(L)
    p = L.p[1] = L.h[1].start()
    sent = net.show(p.link(draw=net.rng.bytes(32)))
    got = {j: own(L, j, p) for j in (2, 3)}
    L.strings[1] = net.show(p.open(g=L.g, S=L.S, B=L.B, draw=net.show(net.rng.bytes(32))))
    return speaks(L, got, sent)


def withheld(net):
    """Parties 2 and 3 never get the ciphertexts of party 1, so their secrets wait until the period ends. Party 1 opens on its links, beside strings that no process holds."""
    L = linked(net, hold=True)
    [L.parents[1].deliver(sender=j, ct=L.cts[j][1][0], mac=L.cts[j][1][1]) for j in (2, 3)]
    L.p = {1: L.parents[1].twin(False)}
    L.strings = {1: net.show(L.p[1].open(g=L.g, S=L.S, B=L.B, draw=net.show(net.rng.bytes(32)))), 2: H("two"), 3: H("three")}
    fall(L)
    return speaks(L, {j: (L.cts[j][1][0], held(net, L.parents[j].out[1][1] or ZERO)) for j in (2, 3)}, L.cts[1])


def relinked(net):
    """Two copies of party 1 are stored with their links before the fall. After it both are given the same new ciphertexts and the same draw.
    The new pool has no safe signer, as in linked_late. The rule keeps stored copies that hold their links from such a pool."""
    L = linked(net)
    a, b = L.parents[1].twin(), L.parents[1].twin()
    L.open(children(L)).time = False
    fall(L)
    first, got, draw = {j: (L.cts[j][1][0], ZERO) for j in (2, 3)}, {}, net.show(net.rng.bytes(32))
    for j in (2, 3):
        ct, ss = net.encaps(L.h[1].store["entry"]["eks"][1], net.show(net.rng.bytes(32)))
        mac = held(net, a.mac(j, 1, ct))
        got[j] = (ct, ss) if all([p.deliver(sender=j, ct=ct, mac=mac) for p in (a, b)]) else first[j]
    L.p[1], L.strings[1] = a, [net.show(p.open(g=L.g, S=L.S, B=L.B, draw=draw)) for p in (a, b)][0]
    speaks(L, got, L.cts[1], first, False).run().commit(0)
    branch(L, again(L, by=b))
    return share(L)


def speaks(L, got, sent, first=None, play=True):
    """The adversary runs 2 and 3 under their listed strings. got holds the ciphertexts that party 1 took, each with a secret, and sent those that it made.
    The key of tags from party 1 reads the first ciphertext that it took, which first holds if there were two. With play, a copy of party 1 then takes a second toss."""
    net, first = L.net, first or got
    for j in (2, 3):
        e, mine = L.h[j].store["entry"], sent[j][0]
        L.h[j].corrupt, p = True, Proc(L.h[j], e, "one", "one")
        p.corrupt = True
        p.open(g=L.g, S=L.S, B=L.B, draw=ZERO)
        key = lambda a, b, x, *cts: net.join((x, e["stars"][1]), "link", (a, b), cts)
        p.lk = {1: [key(j, 1, got[j][1], got[j][0], mine), key(1, j, net.decaps(e["dk"], mine), mine, first[j][0])], 5 - j: [net.show(ZERO)] * 2}
        L.p[j] = p
    return fork(net, L=L) if play else L


def outside(net):
    """Four signers at T = 4, beside two corrupt peers outside S whose numbers lie next below and next above that of party 2 (1.5 and 2.5 stand for them). Parties 1, 3 and 4 are hit, and party 2 erases and falls.
    At restarts on old draws the ciphertext of the lower peer comes as that of 2, and the one of 2 as that of the higher peer, so the order by rising number stays."""
    L, hit, far_ = session(net, form="links", C=(), row=ROW | dict(T=4, N=4, f=3)), (1, 3, 4), {x: net.pair("kem") for x in (1.5, 2.5)}
    net.tell(*(dk for dk, _ in far_.values()))
    e = {j: h.store["entry"] for j, h in L.h.items()}
    for j, h in L.h.items():
        for x, (_, ek) in far_.items():
            e[j]["stars"][x], e[j]["eks"][x] = net.show(net.rng.bytes(32)), ek
        h.take(e[j])
    draw = {j: net.rng.bytes(32) for j in e}
    first = {j: h.start() for j, h in L.h.items()}
    cts = {j: net.show(p.link(draw=draw[j])) for j, p in first.items()}
    y = {i: net.encaps(e[i]["eks"][i], net.show(net.rng.bytes(32)))[0] for i in hit}
    give = lambda p, *sent: [p.deliver(sender=j, ct=ct, mac=held(net, p.mac(j, p.name, ct))) for j, ct in sent]      # each MAC is recorded, or under a key that is out
    rest = lambda i: [(j, cts[j][i][0]) for j in hit if j != i]
    for i in hit:
        give(first[i], (1.5, y[i]), (2, cts[2][i][0]), *rest(i)), give(first[2], (i, cts[i][2][0]))
    L.open({j: p.twin(False) for j, p in first.items()}).run().commit(0)
    [p.period() for p in L.h[2].procs]
    L.h[2].falls()
    new = {i: L.h[i].start() for i in hit}
    for i, p in new.items():
        p.link(draw=draw[i]), give(p, (2, y[i]), (2.5, cts[2][i][0]), *rest(i))
        p.open(g=L.g, S=L.S, B=L.B, draw=L.draws[i])
        again(L, i, by=p)
    branch(L, *new.values(), at=2)
    return share(L)


def forks(net):
    """All hosts write the count, sessions start from copies of one process that has not drawn, and the sources repeat. Nobody is corrupt."""
    while True:
        L = session(net, 1, C=())
        L.parents = {j: h.start() for j, h in L.h.items()}
        for h in L.h.values():
            h.doubts = True
        L.open(children(L)).run().commit(0).approve(b"m")
        o, = L.score(L.shifted(0, b"m"))
        if L.passing(o):
            break
    k = L.passing(o)[0]
    z, c = L.answer(0, k, o[k]), L.p[3].plain.blocks[0]["c"][k]      # the pick is public
    for by in range(1, 30):
        M = Lead(net, L.h, 1)
        M.p = children(L)
        M.strings = {j: net.show(p.open(g=L.g, S=L.S, B=1, draw=L.draws[j])) for j, p in M.p.items()}
        M.run().commit(0).approve(b"m")
        o, = M.score(M.shifted(0, b"m", by))
        if k in M.passing(o):
            return key(L, z, c, M.answer(0, k, o[k]), M.p[3].plain.blocks[0]["c"][k])


def stale(net):
    """All periods have ended, and sessions start from the processes that held the links. Nobody is corrupt or read."""
    L = linked(net)
    [p.period() for p in L.parents.values()]
    return fork(net, L=L.open(children(L)))


def short(net):
    """Unseen link draws of ten bits. After the fall the recorded ciphertexts test each guess."""
    def search(L):
        fall(L)
        for j, x in ((j, H(x)) for j in (2, 3) for x in range(1024)):
            e = L.h[j].store["entry"]
            if net.encaps(e["eks"][1], net.join((e["star"], x), "kem", j, 1, e["eks"][1]))[0] == L.cts[j][1][0]:
                net.tell(x)
    L = linked(net, before=lambda L: L.secret.update({j: H(int(net.rng.integers(1024))) for j in (2, 3)}))
    return fork(net, L=L.open(children(L)), after=search)


def stalls(net):
    try:
        L = linked(net)
        L.open(children(L)).run()
    except Stop:
        return True


def honest(net, form="sealed", both=False):
    """Signs in blocks that are left after a retirement. A copy of party 1 repeats each step with equal bytes."""
    L = linked(net) if form == "links" else session(net, C=())
    L.B = 4
    L.open(children(L) if form == "links" else None)
    for p in L.p.values():
        p.both = both
    twin, send, same = L.p[1].twin(), L.send, []
    twin.approve(b"m")

    def beside(req, *procs):
        out = send(req, *procs)
        same.append(H(net.enc(send(req, twin)[0])) == H(net.enc(out[0])))
        return out
    L.send = beside
    L.run().commit(3)
    L.p[2].retire(3)
    L.B = 3
    list(L.sign(b"m"))
    return all(same) and len(same) > 17 and net.covered() and not net.shown() and not net.refused


def walk(net):
    """A lying coordinator. The true chain also takes repeats, requests under other names and steps with no delivery. Copies of party 1 get marks, ends and other approvals,
    follow on recorded requests, and at the end take changed ones. True if a secret shows, or a node has two replies of one party."""
    L, r = session(net, 3).open(), net.rng
    send, ask, side, past, pairs = L.send, L.ask, [], [], []

    def disturb(p): (lambda: p.retire(int(r.integers(3))), p.finish, lambda: p.during.append(int(r.integers(3))), p.approvals.clear, lambda: 0)[r.integers(5)]()

    def follow(req, *ps):
        if r.random() < 0.3:
            pairs.append((L.p[1].twin(), L.p[1].twin(), len(past)))
            side.append(L.p[1].twin())
            disturb(side[-1])
        [send(req if r.random() < 0.85 else past[r.integers(len(past))] if past else req, p) for p in side]
        past.append(req)
        return send(req, *ps)

    def junk(name, common, private=None):
        while len(past) > 1 and r.random() < 0.25:
            req = past[r.integers(1, len(past))]
            old = req[1]["name"]
            if r.random() < 0.5 and old in ("P3", "P5", "P6", "D+P1", "P7+C"):
                req = L.request({"D+P1": "P1", "P7+C": "C"}.get(old) or ("P3", "P5", "P6")[r.integers(3)], req[1]["common"][old == "P7+C":])
            L.tau = L.after(req)
            follow(req, *L.p.values())
        return ask(name, common, private)
    L.send, L.ask = follow, junk
    L.run().commit(0, 1).approve(b"m")
    o = L.score(L.shifted(0, b"m"))[0]
    [L.answer(0, k, o[k]) for k in L.passing(o)[:1]]
    entries = {j: list(x[0]) for j, x in L.out["D+P1"].items()}
    fit = lambda k: L.call(0, k, o[k] | {3: Lin(ROW["level"] - net.val(o[k][1] + o[k][2]))})
    other = dict(P2=lambda x: [dict(list=entries | {3: [H("another root")] + entries[3][1:]})], R=lambda x: [L.shifted(0, b"m", 1)], Pr=lambda x: fit(1 - x[0]["k"]))
    for p, q, t in pairs:
        p.approvals.add(b"m"), q.approvals.add(b"m")
        when = r.integers(t, len(past))
        for u, req in list(enumerate(past))[t:]:
            u == when and disturb(p)
            name = req[1]["name"]
            send(L.request(name, other[name](req[1]["common"])) if name in other and r.random() < 0.5 else req, p, q)
    return double(net)


NAMES = Lead.ORDER[1:] + ("P7+C", "C", "R", "S")
coin = lambda *a, **k: plays(fork, *a, **k)
TABLE = (("no zero key", "no key of zero, on a faulty source of the dealer: a share of a coin", plays(lambda n: fork(n, L=session(n, fault={(1, 2): None}).open()))),
         ("keys apart", "keys of one party apart, on such a source: the same", plays(lambda n: fork(n, L=session(n, fault={(1, 2): (1, 3)}).open()))),
         ("dealer erases", "the dealer erases both keys: the same, at a later read of the dealer", coin(after=lambda L: L.net.show(L.net.dealer.kept))),
         ("one deal", "no keys after the deal: the same, from old stores", plays(upgraded)),
         ("tag on keys", "the tag covers the keys, on a changed store: the same", plays(written, "keys")),
         ("tag on form", "the tag covers the field, on two changed stores: the same", plays(written, "form")),
         ("form from entry", "the form comes from the entry: the same", plays(lambda n: unsealed(n, session(n), form="plain"))),
         ("memory only", "a process lives in memory: the key", plays(twice, "store")),
         ("no last pool", "no identifier of an earlier pool: a share of a coin", coin(lambda L: [again(L)])),
         ("first opening", "one opening: the same", coin(act("open"))),
         ("set of entry", "the set of the entry: the same", coin(entry)),
         ("count in draw", "the count stands in the draw: the same", plays(counted)),
         ("count raised at draw", "it is raised in the act of the draw: the key", plays(forks)),
         ("build in string", "the build in the string: a share of a coin", coin(lambda L: [again(L, build="two")])),
         ("own digest of build", "the program forms this digest: the same", coin(lambda L: [again(L, build="two")])),
         ("own tables", "own tables: the same", coin(lambda L: [again(L, tables=False)])),
         ("list once", "one list, if a second list starts the calls again: the key", plays(twice, "list")),
         ("list once", "one list, if a second list only sets the first node again: a share of a coin", plays(relisted)),
         ("own string", "the own string: the same", coin(lambda L: [again(L, 2, draw=L.net.show(H("new")))])),
         ("strings in start", "the list in the first node: the same", coin(lambda L: listed(L, False))),
         ("request in start", "the request in the first node: two replies of a party at one node", plays(longer)),
         ("own digest", "the own digest, of slots and of tags: a share of a coin", coin(false("E2", False)) + coin(false("E3", False))),
         ("digests in node", "digests in the node: the same", coin(false("E2", True)) + coin(false("E3", True))),
         ("marks first", "marks before the tags: a second proof, with the difference of two directions", plays(proofs, "mark")),
         ("approval", "the approval: a release on a message that no caller approved", plays(forged, False)),
         ("each message", "each message: the same", plays(forged, True)),
         ("approval first", "no call reads an approval: a second score", plays(scores, False)),
         ("parent", "the parent in the node: a share of a coin", coin()),
         ("name", "the name in the node: the same", coin(lambda L: [L.p[1].twin()], last="P5")),
         ("whole request", "the sums of Reveal in the node: a second score", plays(scores, True)),
         ("formed digests", "formed digests in Answer: two replies of a party at one node", plays(told)),
         ("coins of the node", "no fresh bytes, at Pool1: a share of a coin", plays(early)),
         ("coins of the node", "no fresh bytes, where Prove takes bytes: four proofs fix all 56 entries of a row", plays(lambda n: places(n, 4, True) == 56)),
         ("node in coins", "the node in the coins: a share of a coin", coin(lambda L: listed(L, True))),
         ("first solution", "the first solution of the work: four proofs fix all 56 entries of a row", plays(lambda n: places(n, 4, False) == 56)),
         ("none undone", "no call is undone: a second proof, with the difference of two directions", plays(undone)),
         ("turn sealed", "a round out of turn is sealed: 16 bits of the stand-in test of the engine", plays(bits, "E4")),
         ("named round", "the named round: the same", plays(bits, "E1")),
         ("call sealed", "a call on a block out of turn is sealed: a second score, by one copy for each guess", plays(guessed, "turn")),
         ("filled", "refusals are filled: the same", plays(guessed, "size")),
         ("verdict sealed", "verdicts under the seal: the same", plays(guessed, "byte")),
         ("blind caller", "the caller sees no verdict, for a caller that would end the pool on a refusal: the same", plays(guessed, "caller")),
         ("seal", "the seal: a share of a coin", coin()),
         ("tag node", "the node in a tag: the same", coin()),
         ("tag ends", "sender and receiver in a tag: the same", coin()),
         ("all tags", "the tags of all others: the same", coin()),
         ("one act", "one act: a second proof, with the difference of two directions", plays(proofs, "race")),
         ("calls between", "calls of the caller between requests: the same", plays(proofs, "during")),
         ("mark stays", "a mark stays: the same", plays(proofs, "lift")),
         ("tree kept", "a wipe keeps the tree: the same", plays(proofs, "other")),
         ("no early wipe", "no wipe before the pool is ready: a share of a coin", coin(act("retire", 0))),
         ("silent", "silent at the end of the pool: the same", coin(act("finish"))),
         ("names nobody", "a failed test names nobody: an honest party was named", plays(blamed)),
         ("stored reply", "a slow signer is asked for its stored reply: the pool stalls", [p for x in NAMES for p in plays(repeated, "slow", x)[:1]]),
         ("copy to all", "a second copy goes to all: the same", [p for x in NAMES for p in plays(repeated, "twice", x)[:1]]),
         ("links named", "the field names links: a share of a coin, after the fall", plays(record, "sealed")),
         ("tag on kem", "the tag covers the keys of ML-KEM, on a changed store: the same", plays(swapped, "dk")),
         ("maker erases", "their maker erases them: the same, at a later read of the dealer", plays(lambda n: fork(n, L=(L := linked(n)).open(children(L)), after=lambda L: (fall(L), n.show(n.dealer.kept))))),
         ("own bytes", "a link draw has bytes of its own: the same", plays(record)),
         ("receiver in coins, key in coins", "receiver and its key in the coins: the same", plays(record)),
         ("own list, key in coins", "keys from the entry, and the key in the coins: the same", plays(record, before=served)),
         ("draw erased", "the draw is erased: the same", plays(record)),
         ("mac", "the MAC: the same", plays(swapped, "any")),
         ("mac on ciphertext", "the ciphertext in the MAC: the same", plays(swapped, "old")),
         ("one from each", "one ciphertext from each peer, on copies that were stored with their links: the same, in a new pool with no safe signer", plays(relinked)),
         ("keys kept", "the session keeps the keys of its opening: a share of a coin, after the fall", plays(newest)),
         ("secret of the sender", "the secret of the sender: the same", plays(record)),
         ("secrets erased", "both secrets are erased: the same", plays(record)),
         ("both ciphertexts, key held", "both ciphertexts and the key are held, and a link key that is not held refuses the step (the pair key stands for it): the same", plays(record, hold=True)),
         ("both ciphertexts, key held, period ends all", "these two (an erased key reads as zeros), and the end of a process with no session: the same, with no fall", plays(stale)),
         ("list in string", "the list in the string: the same", plays(later, False)),
         ("names in list", "senders and receivers in the list, beside two corrupt peers outside S: the same", plays(outside)),
         ("each process erases", "each process erases: the same", plays(record)),
         ("waiting erased", "waiting secrets are erased: the same", plays(record, idle=True) + plays(withheld)),
         ("exchange passes", "the exchange passes rules 1 and 5: no pool opens", plays(stalls)))
IDLE = (("star key", "the key in the string", coin()), ("no twice", "no block twice", plays(doubled, "Pr") + plays(doubled, "R")),
        ("own parts", "a part of the coins for each call", plays(parts)), ("stream node", "node, set and number in the stream", coin()),
        ("receiver in coins", "the receiver in the coins", plays(record)), ("key in coins", "its key in the coins", plays(record) + plays(record, before=served)),
        ("own list", "keys from the entry", plays(record, before=served)), ("mac ends", "both ends in the MAC", plays(swapped, "back")),
        ("one from each", "one ciphertext from each peer, on the recorded pool", plays(replaced) + plays(later, True)), ("none after opening", "no ciphertext after the opening", plays(replaced)),
        ("one from each, none after opening", "these two together, on the recorded pool", plays(replaced) + plays(newest)),
        ("both ciphertexts", "the test that both ciphertexts and the key are held", plays(record, hold=True) + plays(stale)),
        ("key held", "the refusal of a link key that is not held", plays(record, hold=True) + plays(stale)),
        ("period ends all", "the end of a process with no session", plays(stale)),
        *((r, "two of these three, once all periods have ended, with %s kept" % w, plays(stale)) for r, w in (("both ciphertexts, key held", "the end"), ("both ciphertexts, period ends all", "the refusal"), ("key held, period ends all", "the test"))),
        *((r, r, plays(record) + plays(record, before=served) + plays(record, idle=True) + plays(replaced) + plays(later, False) + plays(later, True) + plays(outside)) for r in ("pair key in link", "numbers in link", "ciphertexts in link")))

if __name__ == "__main__":
    check = lambda text, ok: print("ok  " if ok else "FAIL", text, flush=True)
    controls(check, TABLE, IDLE, [honest, lambda n: honest(n, both=True), lambda n: honest(n, "links"), lambda n: honest(n, "links", True)], Net2)
    out = [x for rules, _, row in TABLE for i, p in enumerate(row) for n in [Net2(i, rules.split(", "), xor=True)] for x in [bool(p(n))] if n.ranked]
    check("the plays that read a rank also work if two values under one stream show nothing until one is known: %d of %d" % (sum(out), len(out)), all(out))
    for rule, takes in (("coins of the node", True), ("first solution", False)):
        out = [[places(Net2(0, drop), count, takes) for count in (2, 3, 4)] for drop in ((), [rule])]
        check("sums on the 56 entries of a row from 2, 3 and 4 proofs, with and without %s: %s" % (rule, out), out[0] == [0, 0, 0] and 20 < out[1][0] <= 27 and 47 < out[1][1] <= 54 and out[1][2] == 56)      # places may repeat
    unit = np.log(2) / (3 * 2 ** 37)      # the unit of a score in nats; a difference of two scores has a deviation of about B sqrt(2) at most, and guesses rise from zero on both sides
    print("     estimate: mean count of guesses at one score, for the least and the largest norm B of Table 1 of specs/glaze.md (0.089 and 0.157), at most about 2^%.1f and 2^%.1f" % tuple(np.log2(2 * np.sqrt(2 / np.pi) * B * np.sqrt(2) / unit) for B in (0.089, 0.157)))
    check("without formed digests in Answer no secret shows, and no single response", all(plays(told)[0](n) and not n.shown() and n.answers and not n.fixed([a[4] for a in n.answers])[0] for n in [Net2(i, ["formed digests"]) for i in range(2)]))
    check("without the request in the first node no secret shows", all(plays(longer)[0](n) and not n.shown() for n in [Net2(i, ["request in start"]) for i in range(2)]))
    for text, two in (("known link draws", plays(record, known=True)), ("link draws of ten bits", plays(short)), ("links taken after the fall, beside a copied pool,", plays(linked_late))):
        check("outside the premises, %s show a share: %d of 2" % (text, sum(out := [p(Net2(i)) for i, p in enumerate(two)])), all(out))
    check("pools on links taken after the fall have no safe signer", all(p(n) and not n.covered() for p, n in ((plays(linked_late)[0], Net2(0)), (plays(relinked)[0], Net2(0, ["one from each"])))))
    two = plays(lambda n: fork(n, L=session(n, fault={(1, 2): 3}).open()))
    check("outside the premises, the source of the dealer gives the pair of 1 and 2 the key of party 3, and a share shows: %d of 2" % sum(out := [p(Net2(i)) for i, p in enumerate(two)]), all(out))
    check("random walks under all rules: %d of 200 show a secret or two replies at a node" % sum(out := [walk(Net2(i)) for i in range(200)]), not any(out))
    rules = ("marks first", "silent", "approval first", "calls between", "no early wipe", "tree kept", "parent", "whole request")
    check("walks without one rule, of 40 each: %s" % (out := {r: sum(walk(Net2(i, [r])) for i in range(40)) for r in rules}), all(out.values()))
    for text, rows in (("s1 from two releases, and a signature on a new message", (("list once", plays(twice, "list")), ("memory only", plays(twice, "store")), ("count raised at draw", plays(forks)))),
                       ("a signature on a message that no caller approved", (("approval", plays(forged, False)), ("each message", plays(forged, True))))):
        for rule, two in rows:
            out = [sum(bool(p(Net2(i, drop, real=True))) for i, p in enumerate(two)) for drop in ([rule], ())]
            check("full size, without %s: %s: %d of 2, and %d under the rule" % (rule, text, *out), out == [2, 0])
    row = dict(form="stock", T=5, N=5, f=4, n=12, K=8, level=2394, B=0.0943, dev=(107500, 21750), grid=1, size=0)
    for form in ("sealed", "links"):
        net, count = Net2(5, real=True), dict(calls=0, signed=0, verified=0, forged=0)
        hosts, a = group(net, form, (), row=row), net.alg
        parents, pub = {j: h.start() for j, h in hosts.items()}, hosts[1].store["entry"]["pub"]
        if form == "links":
            cts = {j: p.link(draw=net.rng.bytes(32)) for j, p in parents.items()}
            [parents[i].deliver(sender=j, ct=x[0], mac=x[1]) for j in cts for i, x in cts[j].items()]
        while count["signed"] < 3:
            L, msg = Lead(net, hosts).open({j: p.twin(False) for j, p in parents.items()}).run(), net.rng.bytes(8)
            for b, k, z in L.sign(msg):
                sig = a.combine(pub, L.p[1].plain.blocks[b]["c"][k], z)      # the pick is public
                count["calls"] += 1
                if sig:
                    count["signed"] += 1
                    count["verified"] += a.ml.stock_verify(a.ps, pub["pk"], b"", msg, sig)
                    count["forged"] += a.ml.stock_verify(a.ps, pub["pk"], b"", msg + b"x", sig)
        check("full size at 5 of 5, %s: %s" % (form, count), count["verified"] == count["signed"] and not count["forged"] and not net.refused)
