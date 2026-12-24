"""Plays on Table A of proofs/exact-outside.md: profiles, channels, keys, entries and reports. A play gives True if the move worked."""
from _exact_outside_world import *

four = lambda n, **o: World(n, 4, **dict(flat=True) | o)      # four servers, all online, no folds
ZERO = [bytes(32)] * 5


def scene(w, k, **more):
    """A batch, a list G on it, a message on which its first attempt signs, and the true fields."""
    b = w.batch(k, **more); M = w.find(k, b.atts[0])
    return Box(b=b, G=(b.last,) * 2, M=M, mu=mu_of(k.pk, M), md=J("message", M), tk=w.net.rng.bytes(32), a=b.atts[0])


def alone(w, k, signers, I=None, zero=0, **told):
    """These corrupt signers, and zero for MACs that cancel, sign a message that no honest signer approved."""
    s = scene(w, k); I = I if I is not None else tuple(k.members.index(i) for i in signers)
    ak = w.take(k, s.G, s.tk, s.mu, s.md, I, [w.yes(i, k, s.M, s.G, s.tk) for i in signers] + [ZERO] * zero, **told)
    sig = w.sign(k, ak, s.a, s.M)
    return bool(sig) and verify(k.pk, sig, s.M) and not w.count(k, s.M)


def twin(n, of, kind):
    """A node of the adversary that names the key of another one and lacks its secret."""
    t = kind(n, getattr(of, "j", "x"), True); t.ek, t.engine = of.ek, of.engine
    return t


def own_key(w, n, p, servers):
    sk = mldsa.MLDSA65PrivateKey.from_seed_bytes(n.rng.bytes(32))
    return Box(p=p, kid=n.rng.bytes(64), pk=sk.public_key().public_bytes_raw(), v=servers, sk=sk)


def holds(i, name, pk): return name is not None and i.entries[name].pk == pk


def solve(M, n, m):
    """The one solution of a system in n unknowns modulo a prime, for each further column as right side, or None."""
    M = M % m
    for i in range(n):
        r = np.nonzero(M[i:, i])[0]
        if not len(r): return None
        M[[i, i + r[0]]] = M[[i + r[0], i]]; M[i] = M[i] * pow(int(M[i, i]), -1, m) % m
        x = M[:, i].copy(); x[i] = 0; M = (M - x[:, None] * M[i]) % m
    return None if M[n:].any() else M[:n, n:]


def joined(k, at):
    """s2 from the shares of these servers."""
    return centre(sum(k.v[j].keys[k.kid].key.q2 * int(weight(P.fam, 0, j, at).ravel()[0]) for j in at) % Q)


def forge(w, k, s2):
    """s1 follows from s2 and the public t. The adversary then signs alone, by the loop of FIPS 204."""
    pub, M = k.g.pub, form(b"never approved"); rhs = ntt((k.g.t1 * 2**13 + pub.t0 - s2) % Q)
    s1 = [solve(np.concatenate([pub.A[:, :, i], rhs[:, i:i + 1]], 1), 5, Q) for i in range(256)]
    if any(x is None for x in s1): return False
    key = Box(mv=k.g.mv, pub=pub, s1=centre(intt(np.concatenate(s1, 1))), s2=s2)
    tries = (stock(key, w.net.rng.integers(1 - G1, G1 + 1, (5, 256)), mu_of(k.pk, M)).sig for _ in range(200))
    return w.forged(k, M, next((x for x in tries if x), None))


DEALT = lambda: seeds(4, 1, "dealt").seeds[0]      # all seeds of a set-up, at its dealer
def unmask(w, k, setup, held, size=32):
    """The adversary holds these seeds. On one true ask it runs the attempts of two batches up to Fetch for the low part, on marks that it tells as 0.
    The seeds give the mask of each reply, and the row of the last test slot, which is empty, is 24 coefficients of c s2. It gives up at a value that cannot be one."""
    bs = [w.batch(k, size, setup=setup) for _ in range(2)]
    if None in bs: return False
    M, at, rows = form(b"approved"), ("fetch", "w"), []; mu = mu_of(k.pk, M); ak = w.ask(k, M, tuple(b.last for b in bs), who=range(1, k.p["T"] + 1))[0]
    for a in bs[0].atts + bs[1].atts:
        r = Lead(w, k, ak, a, mu).start().go(until=at, quiet=True).end()
        if at not in r.log: return False
        e = centre(r.log[at] + sum(values(N_, 26 * 24, None, key, V, "mask", a, (4 if k.p["flat"] else 2, at)) for V, key in held.items()), p)[-24:]
        if abs(e).max() > BETA: return False
        c = sample_in_ball(challenge(mu, word(r.log["top",].reshape(4, -1))))
        rows.append(np.concatenate([times(c, np.eye(256, dtype=np.int64), p).T[::64], e.reshape(6, 4).T], 1))
    s2 = solve(np.concatenate(rows), 256, p)
    return s2 is not None and forge(w, k, centre(s2.T, p))


def never(w, k, i, name, pk):
    """The entry is stored and its signer approves, but beside two cheaters no honest server takes the ask, on the mu of either key."""
    if name is None: return False
    s = scene(w, k); mine = w.yes(i, k, s.M, s.G, s.tk, entry=name)
    return mine is not None and all(w.take(k, s.G, s.tk, mu, s.md, (0, 1, 2), [w.yes(x, k, s.M, s.G, s.tk, mu=mu) for x in w.x[:2]] + [mine], who=(j,)) is None for mu in (s.mu, mu_of(pk, s.M)) for j in (2, 3, 4))


def repeated(n, told=False):
    w = four(n); members = [w.h[0], w.h[0], w.x[0]]
    if told: w.give(w.profile(), w.x[:2] + w.h)
    k = w.key(members, told=told, enrol=False)
    return k and alone(w, k, [w.x[0]], (2, 0, 1), 2)
def shared_key(kind):
    def play(n):      # a key stands in two roles
        w = four(n); v = w.v[2]
        if kind == "list": members = w.x[:2] + [twin(n, v, Signer)] + w.h[1:]
        else: w.v[1].ek = v.ek if kind == "channel" else w.h[0].ek; members = None
        k = w.key(members, enrol=False, skip=(members or [None] * 3)[2:3])
        return k and alone(w, k, w.x[:2], (0, 1, 2), 1)
    return play
def no_place(n):      # h2 is given the profile of a group that lacks it
    w = four(n); w.give(w.profile(), w.h); k = w.key(w.x[:2] + w.h[:2] + w.x[2:3])
    return w.h[2].profile(profile=k.p) and w.enrol(w.h[2], k.p, k) is not None
def no_place_signed(n):      # under (V3) it is shown the vouches that were made for h0
    w = four(n, variants=("V3",)); k = w.key(w.x[:2] + w.h[:2] + w.x[2:3]); i = w.h[2]
    return i.profile(profile=k.p) and i.enrol(profile=tag(k.p), kid=k.kid, pk=k.pk, proofs=[v.vouch(kid=k.kid, signer=w.h[0].vk) for v in w.v.values()]) is not None
def threshold(Tp):
    def play(n):
        w = four(n); k = w.key(Tp=Tp)
        if not k or k.entry not in w.h[0].entries: return False
        if Tp == 0: return alone(w, k, [], ())
        s = scene(w, k)
        return w.ask(k, s.M, s.G, k.members)[0] is None      # all five approve, and nothing is taken
    return play
def no_batch(n):      # an entry is stored, and no ask is taken on none, one or two batches
    w = four(n); k = w.key(r=0)
    if not k or k.entry not in w.h[0].entries: return False
    s = scene(w, k)
    return all(w.ask(k, s.M, s.G[:r])[0] is None for r in range(3))
def other_group(how, told=None, mine=None):
    def play(n):      # h0 holds the profile of its group and is given the key of another one, under which cheaters sign alone
        w = four(n); A = w.profile(); w.give(A, w.x[:2] + w.h)
        k = w.key(w.x[:3] + w.h[:2], 12, enrol=False) if how == "list" else w.key(seed=12, Tp=2, enrol=False)
        got = w.enrol(w.h[0], A, k, told and {"pf": pf_of(n, A)}, mine and {"pf": k.pf})
        return holds(w.h[0], got, k.pk) and alone(w, k, w.x[:k.p["Tp"]])
    return play
def other_servers(n):      # the three servers of h0 and one more of the adversary hold a key, under a profile that differs in its servers only
    w = World(n, 3); A = w.profile(); w.give(A, w.x[:2] + w.h); more = w.v | {4: Server(n, 4, True)}; w.setup("four", None, more)
    k = w.key(servers=more, setup="four", enrol=False, M=3, T=3)
    return holds(w.h[0], w.enrol(w.h[0], A, k), k.pk) and forge(w, k, joined(k, (1, 4)))
def dealt(named=False, seeds_=False):
    def play(n):      # the callers of the servers name a dealer of the adversary, for the key or for its set-up
        w = four(n); A = w.profile(); w.give(A, w.x[:2] + w.h); on = w.setup("dealt", b"dealer")
        k = w.key(enrol=False, setup=on) if seeds_ else w.key(seed=12, enrol=False, dealer=b"dealer", names=b"dealer" if named else None)
        return holds(w.h[0], w.enrol(w.h[0], A, k), k.pk) and (not seeds_ or unmask(w, k, on, DEALT()))
    return play
def later(how):
    """Batches run on a set-up whose dealer the profile does not name."""
    def play(n):
        w = four(n); on = w.setup("dealt", b"dealer")
        if how == "owner": k = w.key(setup=on, dealer=b"owner", names=b"owner")
        else: k = w.key(early=(lambda kid: [v.admit(kid=kid, setup=on) for v in w.v.values()]) if how == "before" else None)
        if how == "after": [v.admit(kid=k.kid, setup=on) for v in w.v.values()]
        if how == "copy": on = "own"; w.setup("own", b"dealer", seed="dealt")
        return k.entry in w.h[0].entries and unmask(w, k, on, DEALT())
    return play
def lost(n):      # a dealer copies the name of the admitted set-up, and an honest batch is refused
    w = four(n); k = w.key(); w.setup("own", b"dealer", seed="dealt")
    return k.entry in w.h[0].entries and w.batch(k) is None
def first(n):      # a dealer comes first under the name of an own set-up in work. The callers then admit this name, and an honest batch on it is refused.
    w = four(n); k = w.key(); w.setup("new", b"dealer", seed="dealt"); w.setup("new", None); [v.admit(kid=k.kid, setup="new") for v in w.v.values()]
    return k.entry in w.h[0].entries and w.batch(k, setup="new") is None
def again(what):
    def play(n):      # the owner that the profile names deals again on the salt of the admitted set-up. The adversary holds the second deal only. Such an owner lies outside the theorem.
        w = four(n); on = w.setup("salt", b"owner", seed="first"); k = w.key(setup=on, names=b"owner"); old = w.v[1].setups[on]
        if w.setup("salt", b"owner", seed="dealt") is None: w.v[1].setups[on] = old      # the others refuse, so server 1 stays with them
        return k.entry in w.h[0].entries and (w.batch(k) is None if what == "lost" else unmask(w, k, on, DEALT()))
    return play
def stranger(early=False):
    def play(n):      # the callers admit an own set-up in which a stranger stands at number 4, so that it and server 1 hold all seeds
        w = World(n, 4, M=3, T=3); w.setup("new", None, holders=tuple(v.engine for v in w.v.values())[:3] + (n.rng.bytes(1568),))
        admit = lambda kid: [v.admit(kid=kid, setup="new") for v in w.v.values()]; k = w.key(early=admit if early else None)
        if not early: admit(k.kid)
        return k.entry in w.h[0].entries and unmask(w, k, "new", seeds(4, 1, "new").seeds[1] | seeds(4, 1, "new").seeds[4])
    return play
def split_profile(n):      # any three of four: server 2 is given the profile of a fit group, and the others that of the adversary's group
    w = World(n, 4, T=3); A = w.profile(); w.give(A, w.x[:2] + w.h); k = w.key(w.x[:3] + w.h[:2], enrol=False, by={2: A})
    if not k: return False
    s = scene(w, k); ak = w.take(k, s.G, s.tk, s.mu, s.md, (0, 1, 2), [w.yes(i, k, s.M, s.G, s.tk) for i in w.x[:3]], who=(1, 3, 4))
    sig = w.sign(k, ak, s.a, s.M, O=(1, 3, 4))
    return bool(sig) and verify(k.pk, sig, s.M) and w.v[2].keys[k.kid].p == A


def as_signer(n):      # the adversary makes channels in the name of h0
    w = four(n); k = w.key(); t = twin(n, w.h[0], Signer)
    for v in w.v.values(): w.channel(t, v)
    return alone(w, k, w.x[:2] + [t], (0, 1, 2))
def as_servers(n):      # and in the name of all servers
    w = four(n, bad=()); A = w.profile(); w.give(A, w.x[:2] + w.h); fake = {j: twin(n, v, Server) for j, v in w.v.items()}
    for v in fake.values(): w.channel(w.h[0], v)
    k = own_key(w, n, A, fake)
    return all(w.h[0].ek in v.chans for v in fake.values()) and holds(w.h[0], w.enrol(w.h[0], A, k), k.pk)
def renamed(n):      # another profile pairs the true engine keys with keys for channels of the adversary
    w = four(n, bad=()); A = w.profile(); w.give(A, w.x[:2] + w.h); fake = {j: Server(n, j, True) for j in w.v}
    for j, v in fake.items(): v.engine = w.v[j].engine
    w.give(w.profile(servers=fake), w.h[:1], fake); k = own_key(w, n, A, {}); i = w.h[0]
    proofs = [v.mac(v.chans[i.ek], "vouch", *vouch_text(n, pf_of(n, A), k.kid, k.pk), *v.both(w.v[j].ek, i.ek, "a vouch")) for j, v in fake.items()]
    return holds(i, i.enrol(profile=tag(A), kid=k.kid, pk=k.pk, proofs=proofs), k.pk)
def cut(how):
    def play(n):      # the coordinator alone replaces the channel at server 2, with no act of the signer
        w = four(n); w.give(w.profile(), w.h); i, v = w.h[0], w.v[2]; old = v.chans[i.ek]
        v.named(peer=i.ek, salts=(bytes(64), v.salt(peer=i.ek))); mac = v.keyed(peer=i.ek, ct=mlkem.MLKEM1024PublicKey.from_public_bytes(v.ek).encapsulate()[1])
        v.joined(peer=i.ek, mac=mac if how == "reflect" else bytes(32))
        return v.chans[i.ek] is not old
    return play
def changed(n):      # a changed ciphertext in a true run
    w = four(n); w.give(w.profile(), w.h); i, v = w.h[0], w.v[2]; w.channel(i, v, lambda c: bytes([c[0] ^ 1]) + c[1:])
    return i.chans[v.ek].k != v.chans[i.ek].k
def replayed(how):
    def play(n):      # a recorded run is shown again on its old salts, or a step comes twice. The move works if the server then holds a key that the signer lacks.
        w = four(n); w.give(w.profile(), w.h); i, v = w.h[0], w.v[2]; salts = (i.salt(peer=v.ek), v.salt(peer=i.ek))
        ca, cb = i.named(peer=v.ek, salts=salts), v.named(peer=i.ek, salts=salts); mi, mv = i.keyed(peer=v.ek, ct=cb), v.keyed(peer=i.ek, ct=ca); i.joined(peer=v.ek, mac=mv)
        if how == "salts": v.joined(peer=i.ek, mac=mi); w.channel(i, v); v.salt(peer=i.ek); v.named(peer=i.ek, salts=salts); v.keyed(peer=i.ek, ct=ca)
        else: old = v.chans[i.ek]; v.named(peer=i.ek, salts=salts); v.keyed(peer=i.ek, ct=ca)
        v.joined(peer=i.ek, mac=mi)
        return v.chans[i.ek].k != i.chans[v.ek].k and (how == "salts" or v.chans[i.ek] is not old)
    return play
def copied(n):      # x0 copies the ciphertext of h0 into its own run, and shows the MACs of h0 as its own
    w = four(n); k = w.key(); i, x, v = w.h[0], w.x[0], w.v[2]; a, b = i.salt(peer=v.ek), v.salt(peer=i.ek); ca = i.named(peer=v.ek, salts=(a, b)); mi = i.keyed(peer=v.ek, ct=v.named(peer=i.ek, salts=(a, b)))
    old = v.chans[x.ek]; v.named(peer=x.ek, salts=(a, v.salt(peer=x.ek))); v.keyed(peer=x.ek, ct=ca); v.joined(peer=x.ek, mac=mi)
    return v.chans[x.ek] is not old
def peers(how):
    def play(n):      # two signers are told that the other is a server; a signer meets itself; a stranger joins a server. The move works if a vouch or an ask then passes.
        w = four(n); k = w.key(); a, b = w.h[:2]
        if how == "stranger": return all([w.channel(w.x[3], v) for v in w.v.values()]) and alone(w, k, w.x[:2] + w.x[3:], (0, 1, 2))
        b = a if how == "self" else b; p = w.profile([a], {1: b}, Tp=1); o = own_key(w, n, p, {})
        for i, x in ((a, b), (b, a)): i.profile(profile=w.profile([i], {1: x}, Tp=1))
        ends = [(a, b), (b, a)][:1 if a is b else 2]; got = {i: i.salt(peer=x.ek) for i, x in ends}
        if None in got.values(): return False
        salts = (got[a], got[b]) if a.ek <= b.ek else (got[b], got[a]); cts = {i: i.named(peer=x.ek, salts=salts) for i, x in ends}
        if None in cts.values(): return False
        macs = {i: i.keyed(peer=x.ek, ct=cts[x]) for i, x in ends}; [i.joined(peer=x.ek, mac=macs[x]) for i, x in ends]
        return any(a.enrol(profile=tag(p), kid=o.kid, pk=o.pk, proofs=[m]) for m in macs.values())
    return play
def short_salt(n):      # a salt of another length, in a run that the coordinator plays alone
    w = four(n); w.give(w.profile(), w.h); i, v = w.h[0], w.v[2]; old = v.chans[i.ek]
    if v.named(peer=i.ek, salts=(b"", v.salt(peer=i.ek))): v.joined(peer=i.ek, mac=v.keyed(peer=i.ek, ct=bytes(1568)))
    return v.chans[i.ek] is not old


def false_vouch(how, **o):
    def play(n):
        w = four(n, **o); k = w.key(enrol=False); i = w.h[0]; x = own_key(w, n, k.p, w.v)
        if how == "one": return holds(i, i.enrol(profile=tag(k.p), kid=x.kid, pk=x.pk, proofs=[w.v[1].vouches(k.p, k.pf, x.kid, x.pk, i.me(k.p))]), x.pk)
        if how == "none": return holds(i, i.enrol(profile=tag(k.p), kid=x.kid, pk=x.pk, proofs=[bytes(32)] * 4), x.pk)
        if how == "told": return holds(i, w.enrol(i, k.p, k, {"pk": x.pk}, pk=x.pk), x.pk)
        if how == "swap": return holds(i, w.enrol(i, k.p, k, pk=x.pk), x.pk)
        if how == "kid": return never(w, k, i, w.enrol(i, k.p, k, kid=x.kid), k.pk)
        if how == "moved": return never(w, k, i, w.enrol(i, k.p, k, kid=k.kid + k.pk[:1], pk=k.pk[1:]), k.pk[1:])
        if how == "again": return outside(w, n, k, i, k.pk) and holds(i, outside(w, n, k, i, x.pk), x.pk)
        if how == "carried":      # the MACs toward h1 are shown to h0
            return i.enrol(profile=tag(k.p), kid=k.kid, pk=k.pk, proofs=[v.vouch(kid=k.kid, signer=w.h[1].ek) for v in w.v.values()]) is not None
    return play


def outside(w, n, k, i, pk, kid=None):
    """A profile outside the game: the same servers and one more. Honest servers vouch for any key under it."""
    w.fifth = getattr(w, "fifth", None) or Server(n, 5, True); more = w.v | {5: w.fifth}; p = w.profile(servers=more); i.profile(profile=p); w.channel(i, more[5]); kid = kid or k.kid
    return i.enrol(profile=tag(p), kid=kid, pk=pk, proofs=[v.vouches(p, pf_of(n, p), kid, pk, i.ek) for v in more.values()])


def published(how):
    def play(n):
        w = four(n); k = w.key(); x = own_key(w, n, k.p, w.v); out = Publisher(n, "publisher"); links = [i.link[1] for i in k.members]
        false = lambda i: report(n, i.link[0], k.pf, k.kid, x.pk); reports = [(0, false(w.x[0])), (1, false(w.x[1]))]
        if how == "cheaters": links[1] = links[0]; reports = [(i, reports[0][1]) for i in range(3)]      # one link at the two positions that cheaters hold
        if how == "honest": links[3] = links[2]; reports += [(i, w.h[0].report(entry=k.entry)) for i in (2, 3)]      # one link at two honest positions
        if how == "twice": reports.append(reports[0])
        if how == "wrap": reports.append((-5, reports[0][1]))
        if how == "zero": k.p, reports = w.profile(Tp=0), []
        if how == "pf": reports.append((2, w.h[0].report(entry=outside(w, n, k, w.h[0], x.pk))))
        if how == "pk": reports.append((2, w.h[0].report(entry=k.entry)))
        return out.set(profile=k.p, links=links) and out.publish(kid=k.kid, pk=x.pk, reports=reports) == x.pk
    return play
