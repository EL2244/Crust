"""Plays for gyre_twins_inputs.py that give True if the key shows or is lost. Most have a lying coordinator and meet a test of Table 1 inside the budget that the callers chose. The plays again() and reopened() are outside the budget, believed() keeps only that of the verifier, lost() and reopened() have an honest coordinator, and reopened() meets a rule of Table 2."""
from _gyre_twins_side import *


def halves(K, e, a, b):
    """Two sets that share the corrupt members and e copied ones, with a and b further members."""
    hit, rest = K.good[:e], K.good[e:]
    return hit, K.C + hit + rest[:a], K.C + hit + rest[len(rest) - b:]


def two(K, e=1, r=None, times=1):
    """Two messages on one nonce."""
    v = Side(K, K.task("sign", r=r))
    v = v.ok and v.test().upto("lock")
    if v:
        hit, A, B = halves(K, e, 2, 2)
        a, b = v.part(A, hit), v.part(B)
        return K.falls(from_two(a.sign(b"one", times), b.sign(b"two", times)))


def messages(net): return two(born(net))
def repeated(net): return two(born(net), 0, times=2)
def altered(net): return two(K := born(net), r=K.r | dict(byte=(0, False)))


def noted(net, byte):
    """The purpose of a key generation shows another byte than its callers chose."""
    K = Com(net, 7, 5, 2, (2, False), (6, 7), shown=byte)
    got = K.ok and Lead(net).serve(K.task("keygen"), K.at)
    if got:
        K.pk, K.name, K.certs = got
        return two(K)


def believed(net):
    """Callers are told e_0 = 0, and the verifier has noted 2."""
    K = born(net, 0)
    t = dict(kind="keygen", B=1, rec=K.r, name=None, pk=None, new=None)
    return Verifier(net, K.r | dict(byte=(2, False))).trust(t=t, pk=K.pk, name=K.name, certs=K.certs) and two(K)


def lost(net, byte):
    """A move to a byte out of range, with nobody corrupt. No list signs or moves the key on, and the old shares are gone."""
    A = born(net, c=0)
    B = Com(net, 7, 5, 2, byte, (), A)
    B.ok and move(A, B) and B.approve(b"m")
    if all(x.gone for x in A.at.values()):
        tasks = lambda: ((B.task("sign"), [(b"m", {})]), (B.task("reshare", new=Com(net, 5, 5, 2, (0, False), (), B)), ()))
        return not any(Lead(net).serve(t, {j: B.at[j] for j in range(1, m + 1)}, msgs, 2) for m in (5, 6, 7) for t, msgs in tasks())


def again(net):
    """All sources repeat. The key generation runs again on the live disks, up to a disclosure."""
    K, draws = Com(net, 7, 5, 2, (2, False), (6, 7)), {j: net.rng.bytes(64) for j in range(1, 8)}
    t = K.task("keygen")
    Lead(net).serve(t, K.at, draws=draws)
    v = Side(K, t, draws=draws)
    return v.ok and K.falls(extract(v.M, known(v, v.test().seeds()), 2)[9:11])


def played(net, how):
    """A twin votes with all others, and the coordinator plays the committee to the other twin."""
    K = born(net)
    l, more = K.good[0], {}
    if how == "unsigned":
        more = dict(objections=[(i, l, ZERO) for i in K.good[1:]])
    if how == "reused":
        c = K.C[0]
        K.at[c].lie = lambda s, kind, x: resealed(s, x) if kind == "start" else x
        v = Side(K, K.task("sign")).test()
        K.at[c].lie = None
        more = dict(objections=[(i, l, g) for j, x in v.got.items() if x[0] == "objections" and j != l for i, _, g in x[1]])
    v = Side(K, K.task("sign"), **more, **(dict(form="plain") if how == "form" else {}))
    v = v.ok and v.test().upto("ends")
    if not v:
        return False
    one, rest = v.part([l]), v.part(v.M, [l])
    one.got = v.got
    X = shadows(net, v.t, v.log, rest.seeds(), None)
    one.open()
    rows = [(k, e["kind"], e["common"], e["own"]) for k, e in enumerate(one.log)]
    [x.deliver(row=[(k, kind, common | own.get(j, {})) for k, kind, common, own in rows]) for j, x in X.items()]
    x, shown = X[l], rest.shown[l][2]
    key = lambda i: v.procs[i].key(l, True) if i in K.C else shown[i] if shown else xor(v.dealt[l][3][i][1], k[i]) if how == "mask" else H("tag-key", k[i], x.sid, l, i)
    k = deal(net, v.t, tuple(v.M), x.sid, l, rest.shown[l][1])[0]
    forge = lambda kind, body: dict(senders=[i for i in v.P if i != l], proofs=[net.tag(key(i), x.sid, i, l, net.statement(kind, x.sid, x.V, body(i))) for i in v.P if i != l], signed=False)
    K.approve(b"m", [l])
    step_ = lambda kind, body: (one.send(kind, body), [y.deliver(row=[(y.seen, kind, body)]) for y in X.values() if kind != "opened"])[0]
    step_("sign", dict(msg=b"m", approvals={}))
    got, w = step_("echoed", forge("use", lambda i: None)), {i: y.local for i, y in X.items()}
    got = got and one.send("opened", forge("first", lambda i: H(w[i])) | dict(vectors={c: w[c] for c in K.C}))
    if got:
        c = challenge(K.pk, b"m", int(mul(lag(tuple(w), (0,)), np.array(list(w.values())))[0][0]))
        held = {j: K.at[j].disk["share"]["s"] for j in K.C} | {l: (got[l][1] - x.ready[0]) * inv(c) % p}
        return K.falls(mul(lag(tuple(held), (0,)), np.array(list(held.values())))[0])


def resealed(s, x, to=None, item=False):
    """A dealing with a false mask on each key, or a false item, under a true digest and signature."""
    parcels = {l: y if to and l not in to else (y[0], y[1] if item else ZERO, y[2], (y[3] + 1) % p if item else y[3]) for l, y in x[3].items()}
    digests = {l: H("parcel", y) for l, y in parcels.items()}
    _, at, _, after = deal(s.net, s.t, s.M, s.sid, s.j, s.seed)
    s.header = digests, {l: combine(int(vals(1, "gamma", s.sid, s.j, digests)[0]), at[l]) for l in after}
    return "deal", s.header, s.place.sign("header", s.sid, s.j, s.header), parcels


def raw(net):
    """The draw behind one link seed is known. All run truly, and one message is signed."""
    K = born(net)
    l, v = K.good[0], Side(K, K.task("sign"))
    v.test().upto("lock")
    x = Member(net, l, True, v.t, K.at[K.C[0]]).begin(K.draws[l], v.draws[l], None)
    try:
        x.deliver(row=[(k, e["kind"], e["common"] | e["own"].get(l, {})) for k, e in enumerate(v.log)])
        pts = {j: v.procs[j].ready[0] for j in K.C} | {l: x.ready[0]}
    except (AttributeError, KeyError, TypeError):
        return False
    c, psi = v.sign(b"m")
    return K.falls((psi - mul(lag(tuple(pts), (0,)), np.array(list(pts.values())))[0]) * inv(c) % p)


def drawn(net):
    """The draws of three hellos are known. All run truly."""
    K = born(net)
    v = Side(K, K.task("sign")).test()
    seeds = {j: H("session", flow(64, "batch", None, v.draws[j], net.task(v.t)), v.spy().sid, j) for j in K.good[:3]} | {c: v.procs[c].seed for c in K.C}
    rows0 = known(v, seeds)
    v = v.upto("lock")
    return K.falls(from_nonce(signs([(v.P, v.opened[0])], rows0, 2), v.sign(b"m")))


def outsider(net):
    """Two messages at 5 of 8, on signatures in place of tags. One corrupt party is not listed and signs too."""
    K = born(net, size=(8, 5, 2))
    v = Side(K, K.task("sign"), M=range(1, 8)).test().upto("lock")

    def sign(w, msg):
        K.approve(msg, w.procs)
        got, x = w.send("sign", dict(msg=msg, approvals={})), w.spy()
        st = net.statement("use", x.sid, x.V, None)
        sig = {j: w.procs[j].deliver(row=[(None, "attest", st)])[1] for j in sorted(got)} | {8: K.at[8].sign("statement", st)}
        w.got = w.send("echoed", dict(senders=list(sig), proofs=list(sig.values()), signed=True))
        first = w.value()
        psi = None if first is None else w.open().value()
        return None if psi is None else (challenge(K.pk, msg, int(first[0])), psi)
    return K.falls(from_two(sign(v.part([7, 1, 2, 3, 4], [1, 2]), b"one"), sign(v.part([7, 1, 2, 5, 6]), b"two")))


def beside(net, how):
    """Some members disclose while others sign. The votes are those of twins, or those of an older batch, as tags or as signatures."""
    K, old, signed = born(net), None, None
    if how != "twins":
        w = Side(K, K.task("sign")).test().upto("ends")
        old = w.send("vote")
    if how == "signed":
        st = net.statement("vote", w.spy().sid, None, None)
        signed = {j: x.deliver(row=[(None, "attest", st)])[1] for j, x in w.procs.items()}
    v = Side(K, K.task("sign")).test().upto("ends")
    hit, A, B = halves(K, 2, 1, 2) if how == "twins" else ([], K.C + K.good[:1], K.C + K.good[1:])
    a, b = v.part(A, hit), v.part(B)
    seeds, b.got = a.seeds(old, signed), v.got
    return K.falls(from_nonce(signs([(v.P, v.opened[0])], known(v, seeds), 2), b.open().sign(b"m")))


def dealers(net):
    """Two sets of dealers in one batch, which share the corrupt members and one twin. The batch shrinks from two attempts to one."""
    K = born(net)
    v = Side(K, K.task("sign", B=2))
    hit, A, B = halves(K, 1, 2, 2)
    a, b = v.part(A, hit).test(A), v.part(B).test(B).next()
    seeds = {c: v.procs[c].seed for c in K.C}
    a = a.upto("lock")
    return K.falls(from_nonce(signs([(a.P, a.opened[0]), (b.P, b.opened[0])], known(v, seeds), 2), a.sign(b"m")))


def giving(net):
    """A move to a committee with e_0 = 0. Some old members disclose while others give."""
    A = born(net)
    B = Com(net, 5, 5, 2, (0, False), (4, 5), A)
    v = Side(A, A.task("reshare", new=B)).test()
    hit, X, Y = halves(A, 1, 2, 2)
    a, b = v.part(X, hit), v.part(Y)
    rows0, b.got = known(v, a.seeds()), v.got
    gifts, x = b.echoed().echoed().got, b.spy()
    U, eq, y = sorted(set(v.P) - set(rows0)), [], []
    for l in B.C:
        vec = {i: (g[3][l - 1][1] - vals(2, "give", net.decaps(H("link-kem", B.at[l].disk["link"]), g[3][l - 1][0]), g[3][l - 1][0], x.sid, x.V, i, l)) % p for i, g in gifts.items()}
        got = mul(lag(tuple(vec), (0,)), np.array(list(vec.values())))[0]
        for c in (0, 1):
            eq.append([c == 0, c == 1] + [sum(l ** (k + 1) * i ** (2 * k + c) for k in (0, 1)) for i in U])
            y.append(int(got[c]) - sum(l ** (k + 1) * i ** (2 * k + c) * int(rows0[i][0]) for k in (0, 1) for i in rows0))
    s = solve(eq, y)
    return len(gifts) > 2 and s is not None and A.falls(np.array(s[:2]))


def split(net, how):
    """False squares for twins, beside the true sums for the others. The products of both views lie under one mask."""
    K = born(net, 4 if how == "groups" else 2, how != "lock")
    hit, A, B = halves(K, 4, 0, 1) if how == "groups" else halves(K, 2, 1, 2)
    A, B, t = sorted(A), sorted(B), K.task("sign")
    wide = sorted(A + [max(set(B) - set(A))])
    if how == "option":
        draws, r = {j: net.rng.bytes(64) for j in K.at}, K.r | dict(byte=(2, False))
        got = {j: K.at[j].join(K.task("sign", r=r), draws[j]) for j in A}
        if not all(got.values()):
            return False
        v = Side(K, t, draws=draws)
        a, b = v.part(A, A), v.part(B)
        a.procs, a.seen = {j: x[0] for j, x in got.items()}, dict.fromkeys(A, 0)
        a.send("start", v.log[0]["common"])
        a.test(v.M, None), b.test(v.M)
        b.next()
    else:
        v = Side(K, t).test(S=wide if how == "node" else 0)
        a, b = v.part(A, hit), v.part(B)
        b.got, b.last = v.got, v.last
        sq = np.concatenate([x for _, x in sorted(v.add(v.got, v.last).items())])
        a.tokens = dict(v.tokens) if how == "node" else {}
        b.next(sq)
    false = (net.rng.integers(1, p, 66) ** 2) % p
    S = dict(lock=None, option=None, absent=None, small=A, repeat=A + A[:1], outside=A + [9]).get(how, wide)
    place = lambda k: block(31, 7, k)
    if how == "groups":
        sets = [K.C + list(x) for x in itertools.combinations(hit, 3)] + [K.C[:1] + hit]
        got = [a.add(a.next(false, S, active=sets[0]).got, a.last, False)] + [a.add(a.send("again", dict(req=q)), q, False) for q in [a.req(S, x) for x in sets[1:]]]
        seen = [([(k, 1)], int(sum(x[n][k - place(n).start] for x in got[:4])) - 3 * int(got[4][n][k - place(n).start])) for n in range(1, 8) for k in place(n)] if all(len(x) == 7 for x in got) else []
    else:
        got = a.add(a.next(false, S).got, a.last, how != "blocks")
        at = {k: (k - place(n).start, int(got[n][k - place(n).start])) for n in got for k in place(n)}
        seen = [([(k, 1), (m, -1)], at[k][1] - at[m][1]) for k, m in itertools.combinations(at, 2) if at[k][0] == at[m][0]] if how == "blocks" else [([(k, 1)], x) for k, (_, x) in at.items()]
    b = b.upto("lock")
    return b and K.falls(from_nonce(pairs(b.opened[0], false, b.opened[1], seen), b.sign(b"m")))


def reopened(net):
    """All sources repeat, and an honest coordinator serves a second message. The network reads both responses."""
    K = born(net)
    lead, t, draws = Lead(net), K.task("sign"), {j: net.rng.bytes(64) for j in K.at}
    got = [lead.serve(t, K.at, [(m, K.approvals(m))], 1, draws) for m in (b"one", b"two")]
    return all(got) and K.falls(from_two(*[(challenge(K.pk, m, w), psi) for (m, w, psi, _), in got]))
