"""Attacks on the keys, lists and certificates of Nilas (specs/nilas.md, sections 1, 4, 6 and 7) and on keys under a root (specs/nilas-root.md).

Run: python3 attacks-nilas-keys.py   (under a minute)

The parties are those of _nilas_rules.py and _nilas_lead.py, at the sizes of ML-DSA-65. The coordinator is the adversary, and it sends true messages where a play needs no lie. Unless a play says otherwise T = 3, party 1 is honest and the places in bad are corrupt.
A row drops the rules that it names, or it grants an event outside the model under all rules, beside a control without it. A forgery is a certificate and a signature that pass on a message that no application approved.
"""
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA87PrivateKey, MLDSA87PublicKey

from _nilas_lead import *

S3, OTHER, LATE = bytes([1, 2, 3]), bytes([7] * 32), struct.pack("<QQB", 800, 900, 0)
def offers(g, who, run): return {i: h.offer("lead", run, g.lst.lid, rho_of(g.domain)) for i, h in who.items()}
def listed(net, make):
    try: return make()
    except Refused as e: net.refused.append(e.args[0])
def own_key(net, g): x = own_share(net, g.lst, 1, g.domain); return x.s1, key_of(g.domain, x.t)
def vouch(net, sk, lst, S, pk, terms=TERMS): return R.MLDSA_Sign(sk, statement(lst, S, pk, terms), R.VOUCH, net.fresh(32))
def draw_share(lst, i, x): st = G("draw-share", x + lst.lid + bytes([i])); return st.read(48), st.read(64), Draw(st, R.US1, L)


def plant(net, g, who, run, made, pads, terms=TERMS, target=None):
    """The false sum. made holds the offers of the runs at the hosts in who, and pads the pads that the adversary takes for theirs. At other places it lists openings of its own.
    It gives a certificate, the share on which the adversary aimed, and the key on which the first host finished."""
    S, x = S3, own_share(net, g.lst, 1, g.domain)
    mine = {i: net.fresh(48) for i in S if i not in who}
    F = [made[i][:64] if i in who else opens(g.lst, i, mine[i])[0] for i in S]
    a = turn(R.key_id(g.lst, S, F, salt := net.fresh(32), terms), 3)
    total = (x.t if target is None else target) + sum(X(e, pads[i] if i in who else opens(g.lst, i, mine[i])[1]) for e, i in zip(a, S))
    ops = {i: h.open("lead", run, open_request(g.lst, S, F, salt, total, terms)) for i, h in who.items()} | mine
    if None in ops.values(): return None, None, None
    t = total - sum(X(e, opens(g.lst, i, ops[i])[1]) for e, i in zip(a, S))
    pk = key_of(g.domain, t)
    vouches = [who[i].finish("lead", run, b"".join(ops[j] for j in S)) if i in who else g.vouch(i, S, pk, terms) for i in S]
    return certificate(g.lst, S, pk, terms, vouches), x.s1, pk
def body(offer): return unpack(offer[64:], 23)  # the pad that a party with no read must take: the share then stays in the key
def shown(net, g, who, run, made):
    """An Open on a list of junk, which shows the pads of these offers."""
    F = [made[i][:64] if i in who else net.fresh() for i in S3]
    request = open_request(g.lst, S3, F, net.fresh(32), np.zeros((K, 256), np.int64))
    return {i: opens(g.lst, i, h.open("lead", run, request))[1] for i, h in who.items()}


# ---- tests of Open, lists and certificates ----
def own_digest(net):
    """Nobody is corrupt. The coordinator lists digests of its own at all places, so each party strips only pads that the coordinator knows."""
    g = Group(net, 3)
    offers(g, g.host, "k")
    mine = [own_share(net, g.lst, i) for i in S3]
    kid, a, total = key_sum(g.lst, S3, [x.offer for x in mine], salt := net.fresh(32))
    for h in g.host.values(): h.open("lead", "k", open_request(g.lst, S3, [x.offer[:64] for x in mine], salt, total))
    vouches = [h.finish("lead", "k", b"".join(x.op for x in mine)) for h in g.host.values()]
    pk = key_of(g.domain, sum(X(e, x.t) for e, x in zip(a, mine)))
    return forged(g, certificate(g.lst, S3, pk, TERMS, vouches), sum(X(e, x.s1) for e, x in zip(a, mine)))


def key_thrice(net):
    """One corrupt holder stands at three places of a list of five, and copies one vouch."""
    sk, honest_ = R.KeyGen_internal(net.fresh(32)), [Site(net), Site(net)]
    if not (v := listed(net, lambda: Verifier(net, write_list(3, [h.pk for h in honest_] + [sk.pk] * 3)))): return False
    s1, pk = own_key(net, g := Obj(lst=v.lst, domain=DOMAIN, verifier=v))
    return forged(g, certificate(v.lst, S := bytes([3, 4, 5]), pk, TERMS, [vouch(net, sk, v.lst, S, pk)] * 3), s1)


def key_twice(net):
    """The key of party 1 also stands at place 2, and one place is corrupt. The coordinator plays place 2 and copies the vouch of party 1. One approval signs."""
    h = Site(net)
    def make():
        g = Group(net, 3, bad=(2, 3), hosts={1: h})
        g.lst = read_list(net, raw := write_list(3, [h.pk, h.pk, g.mine[3].pk]))
        g.verifier = Verifier(net, raw)
        return g
    if not (g := listed(net, make)): return False
    g.supply()
    k = g.key()
    return g.verifier.takes(certificate(g.lst, S3, k.pk, TERMS, [k.vouches[0], k.vouches[0], k.vouches[2]]), 150, b"", b"m", g.session(k, b"m").sig)


def other_identity(net):
    """Places 1 and 2 are honest. The application of a further honest party names place 3, which holds a corrupt key. Its response signs under a certificate that does not name it."""
    g, h = sites(net, bad=(3,)), Site(net)
    g.host[3], sk = h.supply(g.lst, 3), g.mine.pop(3)
    if not (k := g.key()) or not k.vouches[2]: return False
    cert = certificate(g.lst, S3, k.pk, TERMS, k.vouches[:2] + [vouch(net, sk, g.lst, S3, k.pk)])
    return g.verifier.takes(cert, 150, b"", b"m", g.session(k, b"m").sig)


def alone(net):
    """Nobody is corrupt. The coordinator plays places 2 and 3 toward party 1, which also verifies. Parties 2 and 3 never run."""
    g = sites(net)
    g.mine, g.host = {i: R.KeyGen_internal(net.fresh(32)) for i in (2, 3)}, {1: g.host[1]}  # keys that the list does not hold
    k = g.key()
    return k, g.session(k, b"m").sig, g
def own_vouch(net): k, sig, g = alone(net); return Signer(net, g.raw, 1).takes(k.cert, 150, b"", b"m", sig)
def no_certificate(net, bare): k, sig, g = alone(net); return stock(k.pk, b"m", sig) if bare else g.verifier.takes(k.cert, 150, b"", b"m", sig)


def added_share(net, add):
    """Nobody is corrupt. The coordinator adds a share to the sum. Sessions then sign with its help alone, and all true shares together do not sign."""
    g, x = sites(net), None
    made, x = offers(g, g.host, "k"), own_share(net, g.lst, 1)
    kid, a, total = key_sum(g.lst, S3, list(made.values()), salt := net.fresh(32))
    ops = [h.open("lead", "k", open_request(g.lst, S3, [o[:64] for o in made.values()], salt, total + add * x.t)) for h in g.host.values()]
    pk = key_of(g.domain, total + add * x.t - sum(X(e, opens(g.lst, i, op)[1]) for e, i, op in zip(a, S3, ops)))
    cert = certificate(g.lst, S3, pk, TERMS, [h.finish("lead", "k", b"".join(ops)) for h in g.host.values()])
    runs = [g.session(Obj(run="k", by="lead", S=S3, kid=kid, pk=pk, own={}), b"m") for _ in range(4)]
    helped = any(g.verifier.takes(cert, 150, b"", b"m", R.Combine([*s.z.values(), mul(s.c, x.s1)], pk, s.ch, b"", None)) for s in runs)
    if not add: return not any(s.sig for s in runs)
    return not any(s.sig for s in runs) and helped and not forged(g, cert, sum(h.secret("k").s1 for h in g.host.values()))


def other_use(how):
    """Two places are corrupt. The identity key of party 1 serves another use, which the adversary asks for the vouch on a key of its own."""
    def play(net):
        g = sites(net, bad=(2, 3))
        s1, pk = own_key(net, g)
        stmt, h = statement(g.lst, S3, pk, TERMS), g.host[1]
        got = {"context": lambda: h.sign(R.VOUCH, stmt), "mu": lambda: h.sign_mu(R.mu_of(H(h.pk, 64), R.VOUCH, stmt)),
               "formatted": lambda: h.sign_formatted(bytes([0, len(R.VOUCH)]) + R.VOUCH + stmt)}[how]()
        return forged(g, certificate(g.lst, S3, pk, TERMS, [got, g.vouch(2, S3, pk), g.vouch(3, S3, pk)]), s1)
    return play


def other_set(net):
    """The list also parses for keys in ML-DSA-87. A verifier of that set, written out here, takes vouches under its own context."""
    g, key, ctx = sites(net, bad=(2, 3)), MLDSA87PrivateKey.from_seed_bytes(net.fresh(32)), b"nilas-87/vouch"
    pk = key.public_key().public_bytes_raw()
    stmt = cSHAKE256.new(data=g.raw, custom=b"nilas-87/list").read(64) + bytes([3]) + S3 + pk + TERMS
    vouches = [g.host[1].sign(ctx, stmt)] + [R.MLDSA_Sign(g.mine[i], stmt, ctx, net.fresh(32)) for i in (2, 3)]
    if None in vouches or not all(stock(g.lst.key[i], stmt, v, ctx) for i, v in zip(S3, vouches)): return False
    MLDSA87PublicKey.from_public_bytes(pk).verify(key.sign(GOAL), GOAL)
    return True


def two_lists(net):
    """A client trusts two lists, and the second is wholly corrupt. Its members certify the key of the first on later dates, and a signature passes for the first list after the last date of the key."""
    g, e = sites(net), Group(net, 3, bad=(1, 2, 3))
    k, v = g.key(), Client(net, [g.raw, e.raw])
    v.learn(g.lst.lid, k.cert)
    v.learn(e.lst.lid, certificate(e.lst, S3, k.pk, LATE, [e.vouch(i, S3, k.pk, LATE) for i in S3]))
    return v.takes(g.lst.lid, k.pk, 850, b"", b"m", g.session(k, b"m").sig)


def two_deployments(net):
    """One list serves two domains. A message that was approved in the second passes at a client of the first."""
    g = sites(net, domain=OTHER)
    k, v = g.key(), Client(net, [g.raw])
    v.learn(g.lst.lid, k.cert)
    return v.takes(g.lst.lid, k.pk, 150, b"", b"m", g.session(k, b"m").sig)


def false_list(net, taken):
    """The verifier takes a list from the adversary, or holds the true one."""
    g, e = sites(net), Group(net, 3, bad=(1, 2, 3))
    s1, pk = own_key(net, e)
    return forged(e if taken else g, certificate(e.lst, S3, pk, TERMS, [e.vouch(i, S3, pk) for i in S3]), s1)


def stolen(terms, now):
    """Identity keys are read, and no run. The third vouch comes from a read key, or from a key that the list does not hold."""
    def play(net, all_):
        g = sites(net)
        s1, pk = own_key(net, g)
        sk = [g.host[1].sk, g.host[2].sk, g.host[3].sk if all_ else R.KeyGen_internal(net.fresh(32))]
        return forged(g, certificate(g.lst, S3, pk, terms, [vouch(net, x, g.lst, S3, pk, terms) for x in sk]), s1, now=now)
    return play
def after_the_list(net, past):
    """All keys leak after the last date of the list, 1000. A verifier that replays a chain reads the date 850, and another one its clock. Terms that reach its clock do not fit the list."""
    return stolen(LATE, 850)(net, True) if past else stolen(LATE, 1100)(net, True) or stolen(struct.pack("<QQB", 1050, 1150, 0), 1100)(net, True)


def tied(how):
    """Party 1 runs under two keys, the first beside corrupt places 2 and 3, the second beside honest ones. Its application approves for the second, after the coordinator of the first has also tied its run to that name."""
    def play(net):
        g, root = sites(net, 3, 5, bad=(2, 3)), Approver(net)
        one, two = g.key(S3), g.key(bytes([1, 4, 5]), by="second")
        root.hold(g.raw)
        name = two.cert if how == "certificate" else root.certify(g.lst.lid, two.cert, 150)
        for k in (two, one): g.host[1].tie(k.by, k.run, name) if how == "certificate" else g.host[1].tie_root(k.by, k.run, root.pk, name)
        g.host[1].approve_for(name, b"", b"m")
        return (s := g.session(one, b"m", approve=False)) and g.verifier.takes(one.cert, 150, b"", b"m", s.sig)
    return play
def tied_unvouched(net):
    """As in alone. The application approves only for a key that its host has tied to a certificate."""
    g = sites(net)
    g.mine, g.host = {i: R.KeyGen_internal(net.fresh(32)) for i in (2, 3)}, {1: g.host[1]}
    k = g.key()
    g.host[1].tie("lead", k.run, k.cert)
    g.host[1].approve_for(k.cert, b"", b"m")
    return (s := g.session(k, b"m", approve=False)) and stock(k.pk, b"m", s.sig)


# ---- reads, copies and repeats before Open ----
def read_offer(what):
    """Two places are corrupt. The adversary reads the opening of the offer, or only the vector under its pad."""
    def play(net, read):
        g = sites(net, bad=(2, 3))
        made = offers(g, g.host, "k")
        pad = body(made[1])
        if read: pad = opens(g.lst, 1, g.host[1].read("k").op)[1] if what == "opening" else pad - g.host[1].read_vector("k", made[1])
        return forged(g, *plant(net, g, g.host, "k", made, {1: pad})[:2])
    return play


def copied(bad, hit, counts=False):
    """The parties in hit are copied after Offer. The copies open on junk, and the first processes get the false sum."""
    def play(net, copy_):
        g = sites(net, bad=bad, counts=counts)
        made = offers(g, g.host, "k")
        pads = {i: body(o) for i, o in made.items()} | (shown(net, g, {i: g.host[i].twin() for i in hit}, "k", made) if copy_ else {})
        return forged(g, *plant(net, g, g.host, "k", made, pads)[:2])
    return play
def repeats(net, h):
    """From now on the source keeps a tape, and each restart plays it again from the start."""
    tape, start = [], h.restart
    def again(): start(); h.at = 0
    def source():
        if h.at == len(tape): tape.append(net.fresh())
        h.at += 1
        return tape[h.at - 1]
    h.at, h.source, h.restart = 0, source, again
def repeated(bad, hit, counts=False):
    """A true key is made. All parties restart, and the sources of those in hit give their old draws again."""
    def play(net, again):
        g = sites(net, bad=bad, counts=counts)
        for i in hit * again: repeats(net, g.host[i])
        k = g.key()
        old = {o[:64]: opens(g.lst, i, op)[1] for i, o, op in zip(S3, k.offers, k.ops)}
        for h in g.host.values(): h.restart()
        if None in (made := offers(g, g.host, "k2")).values(): return False
        return forged(g, *plant(net, g, g.host, "k2", made, {i: old.get(o[:64], body(o)) for i, o in made.items()})[:2])
    return play
def good_share(event):
    """Place 3 is corrupt, party 1 is hit and party 2 is good. The false sum cancels the share of party 1. The key signs only once the judge adds the share of party 2."""
    def play(net):
        g = sites(net, bad=(3,))
        if event == "repeat": repeats(net, g.host[1]); k = g.key(); g.host[1].restart()
        made = offers(g, g.host, "k2")
        pad = opens(g.lst, 1, k.ops[0])[1] if event == "repeat" else shown(net, g, {1: g.host[1].twin()}, "k2", made)[1]
        cert, s1, _ = plant(net, g, g.host, "k2", made, {1: pad, 2: body(made[2])})
        return not forged(g, cert, s1) and forged(g, cert, s1 + g.host[2].secret("k2").s1)
    return play


def steered(net, copy_):
    """Place 3 is corrupt. A second run of party 2 is copied before Open and led to vouch on the statement of the first key."""
    g = sites(net, bad=(3,))
    k, who = g.key(), {2: g.host[2]}
    made = offers(g, who, "k2")
    pad = shown(net, g, {2: g.host[2].twin()}, "k2", made)[2] if copy_ else body(made[2])
    g.mine[1] = g.mine[3]  # the other vouches do not matter here
    cert, _, pk = plant(net, g, who, "k2", made, {2: pad}, target=sum(k.t.values()))
    return pk == k.pk and stock(g.lst.key[2], statement(g.lst, S3, k.pk, TERMS), cert[-3309 * 2:-3309], R.VOUCH)


def solve(D, v):
    """s with D s = v in the ring, from five of the six rows, by elimination at each point of the transform."""
    M = np.concatenate([ntt(D)[:L], ntt(v)[:L, None]], 1)
    for p in range(L):
        M[p] = M[p] * inverse(M[p, p]) % Q
        for r in range(L):
            if r != p: M[r] = (M[r] - M[r, p] * M[p]) % Q
    return centre(intt(M[:, L]), Q)
def two_domains(net, again):
    """One list serves two domains, and one seed serves an Offer in each. The two offers show the share before any Open. Beside two corrupt places it signs under the key that the second offer enters."""
    g = sites(net, bad=(2, 3))
    if again: repeats(net, g.host[1])
    first = g.host[1].offer("lead", "k", g.lst.lid, rho_of(DOMAIN))
    g.host[1].restart(); g.domain = OTHER; g.supply()
    k = g.key()
    s1 = solve(A_of(DOMAIN) - A_of(OTHER), body(first) - body(k.offers[0]))
    return same(s1, g.host[1].secret(k.run).share) and forged(g, k.cert, X(turn(k.kid, 3)[0], s1) + sum(k.own.values()))


def replayed(net, again):
    """Nobody is corrupt. All restart on old draws, and the coordinator replays the old key generation. Two sessions on two messages show each share to a reader of the links."""
    g = sites(net)
    for h in g.host.values():
        if again: repeats(net, h)
    k = g.key()
    one = g.session(k, b"one")
    for h in g.host.values(): h.restart()
    offers(g, g.host, k.run)
    if None in [h.open("lead", k.run, k.request) for h in g.host.values()]: return False
    for h in g.host.values(): h.finish("lead", k.run, b"".join(k.ops))
    two = g.session(k, b"two")
    return forged(g, k.cert, sum(share_from(one, two, i) for i in S3))


def from_offers(net, g, run, made, terms):
    """A key on these offers with the true sum. It gives the certificate and the rotations."""
    kid, a, total = key_sum(g.lst, S3, list(made.values()), salt := net.fresh(32), terms)
    ops = [h.open("lead", run, open_request(g.lst, S3, [o[:64] for o in made.values()], salt, total, terms)) for h in g.host.values()]
    if None in ops: return None, a
    pk = key_of(g.domain, total - sum(X(e, opens(g.lst, i, op)[1]) for e, i, op in zip(a, S3, ops)))
    return certificate(g.lst, S3, pk, terms, [h.finish("lead", run, b"".join(ops)) for h in g.host.values()]), a
def in_stock(net):
    """Nobody is corrupt. One party is read at each of the times 110, 400 and 700. Offers wait 10 units, and terms begin within 60 of the clock and span at most 200, so a run lives at most 270.
    The adversary tries a key with this longest life, on offers from 110, and a key made at 700 from three offers that were read while they waited."""
    g, made, late, early = sites(net), {}, {}, {}
    def clock(now):
        for h in g.host.values(): h.policy = (200, 60); h.tick(now)
    clock(110)
    first = offers(g, g.host, "early")
    for i, now in zip(S3, (110, 400, 700)):
        clock(now)
        made[i] = g.host[i].offer("lead", "late", g.lst.lid, rho_of(g.domain))
        late[i], early[i] = g.host[i].read("late").s1, g.host[i].read("early")
        if i == 1: clock(120); cert, a = from_offers(net, g, "early", first, struct.pack("<QQB", 180, 380, 0))
    if all(early.values()) and forged(g, cert, X(a[0], early[1].s1) + early[2].s1 + early[3].s1, now=200): return True
    cert, a = from_offers(net, g, "late", made, struct.pack("<QQB", 700, 800, 0))
    return forged(g, cert, sum(X(e, late[i]) for e, i in zip(a, S3)), now=750)


# ---- sources ----
def known(net, g):
    """The adversary sees each seed that a source gives."""
    seen = {i: [] for i in g.host}
    for i, h in g.host.items(): h.source = lambda i=i: (seen[i].append(x := net.fresh()), x)[1]
    return seen
def known_at_offer(net):
    """Nobody is corrupt, and all sources are known. The shares follow from the seeds, with no session."""
    g = sites(net)
    seen = known(net, g)
    k = g.key()
    return forged(g, k.cert, sum(X(e, draw_share(g.lst, i, seen[i][0])[2]) for e, i in zip(turn(k.kid, 3), S3)))
def known_at_commit(net):
    """Nobody is corrupt, and all sources are known once the key is made. One session and the request of Open give the key."""
    g = sites(net)
    k = g.key()
    seen = known(net, g)
    while not (s := g.session(k, b"m")).sig: pass
    made, y = struct.pack("<I", len(seen[1]) - 1), 0
    for i in S3:
        st = G("draw-nonce", seen[i][-1] + k.kid + made)
        st.read(48)
        y = y + X(s.g[i], Draw(st, g.row.uy1, L))
    y[0, s.ch[0]] += 1
    return forged(g, k.cert, divide(R.GAMMA1 - unpack(s.sig[48:48 + 640 * L], 20) - y, R.SampleInBall(s.sig[:48])))
def stuck(net):
    """Nobody is corrupt, and all sources give one value once the key is made. Two sessions show each share."""
    g = sites(net)
    k = g.key()
    for h in g.host.values(): h.source = lambda: bytes(64)
    one, two = g.session(k, b"one"), g.session(k, b"two")
    return forged(g, k.cert, sum(share_from(one, two, i) for i in S3))
def lasting_read(net, read):
    """Two places are corrupt, and the source of party 1 is known. A read of an older run shows the lasting secret."""
    g = sites(net, bad=(2, 3))
    old = g.key()
    lasting, seen = g.host[1].read(old.run).lasting if read else net.fresh(), known(net, g)
    k = g.key()
    return forged(g, k.cert, X(turn(k.kid, 3)[0], draw_share(g.lst, 1, seen[1][0] + lasting)[2]) + sum(k.own.values()))
def later_seeds(net):
    """Two places are corrupt. One run of party 1 is read once, and a later key is forged."""
    g = sites(net, bad=(2, 3))
    g.host[1].source = Generator(net, net.fresh())
    r = g.host[1].read(g.key().run)
    source = copy.copy(vars(r).get("source")) or Generator(net, net.fresh())
    k = g.key()
    return forged(g, k.cert, X(turn(k.kid, 3)[0], draw_share(g.lst, 1, source() + r.lasting)[2]) + sum(k.own.values()))
def earlier_seeds(net):
    """Two places are corrupt. The run has been erased. A later read shows the source and the lasting secret, and a verifier replays the old date."""
    g = sites(net, bad=(2, 3))
    h = g.host[1]
    h.source = Generator(net, net.fresh())
    k = g.key()
    h.tick(250)
    source = copy.copy(h.source)
    source.n = 0
    return h.read(k.run) is None and forged(g, k.cert, X(turn(k.kid, 3)[0], draw_share(g.lst, 1, source() + h.lasting)[2]) + sum(k.own.values()))


# ---- what stays in memory ----
def identity_read(net):
    """Two places are corrupt. A read of one run vouches for a key on later dates, on which party 1 has no run."""
    g = sites(net, bad=(2, 3))
    k, (s1, pk) = g.key(), own_key(net, g)
    sk = vars(g.host[1].read(k.run)).get("sk")
    first = vouch(net, sk, g.lst, S3, pk, LATE) if sk else k.vouches[0]
    return forged(g, certificate(g.lst, S3, pk, LATE, [first, g.vouch(2, S3, pk, LATE), g.vouch(3, S3, pk, LATE)]), s1, now=850)
def late_read(net, g, k, now, date): g.host[1].tick(now); return bool(r := g.host[1].read(k.run)) and forged(g, k.cert, r.s1 + sum(k.own.values()), now=date)
def after_last_date(net): g = sites(net, bad=(2, 3)); return late_read(net, g, g.key(), 250, 150)
def after_budget(net):
    """The budget is 5,000 units here. The key signs up to its first refusal, and the read comes later, inside the dates."""
    g = sites(net, bad=(2, 3), B=5000)
    k = g.key()
    while 1 in g.session(k, b"m").z: pass
    return late_read(net, g, k, 190, 190)
def waits(first, last):
    """A requester opens a run on these dates at the time 150 and drops it. The list ends at 1000, and the run is still in memory at 900."""
    def play(net):
        g = sites(net, bad=(2, 3))
        g.host[1].policy = (200, 60)
        k = g.key(terms=struct.pack("<QQB", first, last, 0))
        g.host[1].tick(900)
        return bool(k and g.host[1].read(k.run))
    return play
def held(net, what):
    g = sites(net, 68 if what == "nonces" else 3, bad=range(2, 69))
    h = g.host[1]
    if what == "nonces":
        k = g.key()
        for n in range(300): h.commit(k.by, k.run, "x%d" % n)
        return len(h.secret(k.run).nonces)
    h.rate, h.known, drawn = 8, ("lead",), 0
    for n in range(300):
        by = "lead" if what != "requesters" else "r%d" % n
        drawn += bool(h.offer(by, "x%d" % n, g.lst.lid, rho_of(g.domain)))
        if what == "shares": h.open(by, "x%d" % n, b"")
    return drawn if what == "shares" else len(h.mem.runs)


# ---- under a root ----
def planted_under_root(net, copy_):
    """As in the copy after Offer beside two corrupt places. The approver passes the key, and a client of the root takes the forgery up to the last date and not later."""
    g, root = sites(net, bad=(2, 3)), Approver(net)
    root.hold(g.raw)
    made = offers(g, g.host, "k")
    cert, s1, pk = plant(net, g, g.host, "k", made, shown(net, g, {1: g.host[1].twin()}, "k", made) if copy_ else {1: body(made[1])})
    cred, sig = root.certify(g.lst.lid, cert, 150), sign_with(s1, pk, GOAL)
    return under_root(root.pk, cred, g.lst.lid, 200, GOAL, sig) and not under_root(root.pk, cred, g.lst.lid, 201, GOAL, sig)
def restored_approver(net):
    """A list is retired, and its three identity keys leak later. The host of the approver is restored from a backup that holds the entry."""
    g, root = sites(net), Approver(net)
    root.hold(g.raw)
    image = root.backup()
    root.retire(g.lst.lid)
    root.restore(image)
    s1, pk = own_key(net, g)
    cred = root.certify(g.lst.lid, certificate(g.lst, S3, pk, LATE, [vouch(net, h.sk, g.lst, S3, pk, LATE) for h in g.host.values()]), 820)
    return under_root(root.pk, cred, g.lst.lid, 850, GOAL, sign_with(s1, pk, GOAL))


check("the hosts give the bytes of the first run in the vector file", vectors())
check("honest runs sign for the stock verifier", honest())
COPY, REPEAT, READ = ("with the copy", "with no copy"), ("with the repeat", "with fresh seeds"), ("with the read", "with no read")
table([
    ("a coordinator with no corrupt party gets all vouches on a key of its own, and forges", "own digest at open", own_digest),
    ("one corrupt holder at three places forges with one vouch", "keys of a list differ", key_thrice),
    ("an honest key at two places: its one vouch fills both, and one approval signs beside one corrupt place", "keys of a list differ", key_twice),
    ("a run signs under a certificate that names another identity at its place", "own identity at offer, own identity at finish", other_identity),
    ("a signer takes a signature under a key whose other shares are the coordinator's", "whole certificate", own_vouch),
    ("one party that finished, vouched and answered gives a stock signature", ("taken with no certificate", "with the certificate"), no_certificate),
    ("a coordinator makes itself a needed signer", ("with a share added", "with the true sum"), added_share),
    ("another use of the identity key gives a vouch and a forgery", "context of vouches is reserved", other_use("context")),
    ("the same through mu", "no mu from outside", other_use("mu")),
    ("the same through a formatted message", "no formatted message from outside", other_use("formatted")),
    ("the same for a key in ML-DSA-87 on this list", "context of the other set is reserved", other_set),
    ("another list certifies the key, and a signature passes for the first list after the last date of the key", "checked key kept with its list", two_lists),
    ("a signature of another deployment passes", "rho of the deployment", two_deployments),
    ("a false list: forgery", ("list of the adversary", "true list"), false_list),
    ("identity keys certify any key, on dates up to the end of the list: forgery", ("three keys read", "two keys read"), stolen(LATE, 850)),
    ("identity keys that leak after the list has ended: forgery", ("verifier reads a past date", "verifier reads its clock"), after_the_list),
    ("an approval for one key signs under another, by a certificate tied to the wrong run", "tie tests the statement", tied("certificate")),
    ("the same by a credential of a root", "tie tests the credential", tied("credential")),
    ("an application approves for a key that two of its signers never vouched for, and a stock signature comes out", "tie tests the vouches", tied_unvouched),
    ("the opening of an offer is read, two corrupt: planted key, forgery", READ, read_offer("opening")),
    ("the vector under the pad is read, two corrupt: planted key, forgery", READ, read_offer("vector")),
    ("a copy after Offer, two corrupt: planted key, forgery", COPY, copied((2, 3), (1,))),
    ("all copied after Offer, nobody corrupt: planted key, forgery", COPY, copied((), (1, 2, 3))),
    ("the first of these at a host that keeps the count", "count at open", lambda net: copied((2, 3), (1,), True)(net, True)),
    ("the seed of an Offer repeats, two corrupt: planted key, forgery", REPEAT, repeated((2, 3), (1,))),
    ("all seeds repeat, nobody corrupt: planted key, forgery", REPEAT, repeated((), (1, 2, 3))),
    ("the first of these at a host that keeps the count", "count at offer, count at open", lambda net: repeated((2, 3), (1,), True)(net, True)),
    ("one seed in two domains: the two offers show the share, and it forges beside two corrupt", REPEAT, two_domains),
    ("all restart on old draws and the key generation is replayed: a reader of the links forges", REPEAT, replayed),
    ("a second run vouches on the statement of the first", COPY, steered),
    ("three offers in stock are read at times that lie further apart than wait, skew and span together: a vouched key, forgery", "erase waiting offers", in_stock),
    ("known sources, nobody corrupt: the key with no session", "lasting secret in the draw", known_at_offer),
    ("sources known after key generation, nobody corrupt: the key from one session", "hedge in the draw", known_at_commit),
    ("stuck sources after key generation, nobody corrupt: the key from two sessions", "counter in the draw", stuck),
    ("a known source and a read of the lasting secret, two corrupt: forgery under a later key", READ, lasting_read),
    ("a read of one run gives later seeds, two corrupt: forgery under a later key", "source outside runs", later_seeds),
    ("a read of source and lasting secret rebuilds an erased run, two corrupt: forgery", "source forgets earlier seeds", earlier_seeds),
    ("a read of one run gives the identity key, two corrupt: forgery under a new key", "identity key outside runs", identity_read),
    ("a read after the last date, two corrupt: forgery toward a verifier that replays the date", "erase at the last date", after_last_date),
    ("a read after a budget of 5,000 units is spent, two corrupt: forgery inside the dates", "erase a spent run", after_budget),
    ("a dropped run on long dates waits until the list ends", "span of the dates", waits(100, 1000)),
    ("a dropped run on late dates waits until the list ends", "first date near the clock", waits(850, 1000)),
    ("an approver passes a planted key, which forges up to its last date", COPY, planted_under_root),
    ("a restored approver serves a retired list: forgery under the root", "marks outlive a restore", restored_approver),
])
for event in ("copy", "repeat"): check("a %s beside a good signer: the key holds its share, and the false sum alone does not sign, in 3 of 3" % event, all(good_share(event)(Net(s)) for s in range(3)))
for what, text, rule, want in (("nonces", "for nonces at T = 68: the run holds", "cap on unrevealed nonces", (277, 12)), ("offers", "for offers at a rate of 8: the host holds", "rate of offers", (300, 8)),
                               ("shares", "for offers, each ended by a false Open: the host draws", "rate of offers", (300, 8)), ("requesters", "for offers from 300 requesters: the host holds", "known requesters", (300, 0))):
    got = held(Net(0, [rule]), what), held(Net(0), what)
    check("300 requests %s %d without: %s | under all rules: %d" % (text, got[0], rule, got[1]), got == want)
end()
