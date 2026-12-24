"""The world of the toy on outside servers: the ideal parts, the callers of honest parties and the coordinator."""
from _exact_outside_parties import *


@lru_cache(None)
def group(N, f, seed): return Group(N, f, seed)
@lru_cache(None)
def seeds(N, f, seed): return Keys(N, f, seed)
@lru_cache(None)
def pool(N, f, seed, index, count):
    """Points and values of one batch. Each play is a world of its own, so plays share them. A batch of two keeps nonces that sign often, to shorten the plays."""
    g = group(N, f, seed); atts, gates = g.batch(count, count) if count > 2 else ([], g.batch(1, 2)[1])
    while len(atts) < count: atts += [a for a in g.batch(6, 0)[0] if sum(bool(stock(g, g.true[a].y, H(n)).sig) for n in range(6)) > 3][:count - len(atts)]
    mem = g.keys.mem; keep = lambda x, *ks: {k: flat(getattr(x, k)) for k in ks}
    items = {j: {("attempt", i): keep(mem[j][a], "y", "w", "F", "w1") for i, a in enumerate(atts)} | {("K", i): keep(mem[j][mem[j][a].K], "y", "slots") for i, a in enumerate(atts)}
             | {("gate", i): keep(mem[j][x], "m") for i, x in enumerate(gates)} for j in g.all}
    return items, [g.true[a].y for a in atts], [g.true[x] for x in gates]


def stock(g, y, mu, omega=55, m=None):
    """One pass of FIPS 204. With a gate, also whether Band runs."""
    w = g.mv(y); w1 = high_bits(w); ct = challenge(mu, w1); c = sample_in_ball(ct); e0 = centre(times(c, g.pub.t0, Q))
    z, r = y + centre(times(c, g.s1, Q)), (w - times(c, g.s2, Q)) % Q; h = high_bits(r + e0) != high_bits(r)
    good, band = abs(centre(r - G * high_bits(r))).max() < G2 - BETA and abs(z).max() < G1 - BETA and h.sum() <= omega, None
    if good and m is not None:
        V = ((((Q - 1) // 2 - 16 * w - w1) * pow(16, -1, Q) + times(c, g.s2, Q)).ravel() + m) % Q; R = (g.f + 1) * (2**BITS - 1)
        band = (hints(np.maximum(V - R, 197), e0.ravel(), w1.ravel()) | hints(np.minimum(V, G - 197), e0.ravel(), w1.ravel())).sum() > omega
    return Box(sig=sig_encode(ct, z, h) if good else None, band=band, c=c)


def verify(pk, sig, M):
    """OpenSSL's verifier, on context and message if M begins with the byte 0, and else on mu."""
    key = mldsa.MLDSA65PublicKey.from_public_bytes(pk)
    try: key.verify(sig, M[2 + M[1]:], M[2:2 + M[1]] or None) if M[0] == 0 else key.verify_mu(sig, mu_of(pk, M)); return True
    except Exception: return False


class World:
    """Server 1 and the signers x are corrupt, unless said. The list is x0, x1, h0, h1, h2 with threshold 3."""

    def __init__(w, net, N=3, bad=(1,), **over):
        w.net, w.N, w.made, w.true, w.words, w.over = net, N, {}, {}, [], over
        w.v = {j: Server(net, j, j in bad) for j in range(1, N + 1)}
        w.h, w.x = [Signer(net, "h%d" % i) for i in range(3)], [Signer(net, "x%d" % i, True) for i in range(4)]
        w.setup("own", None)

    def setup(w, name, origin, servers=None, f=1, seed=None, holders=None):
        """Gives the name under which the last server files the set-up."""
        servers = servers or w.v; ks = seeds(len(servers), f, seed or name)
        return [v.setup(name=name, origin=origin, holders=holders or tuple(x.engine for x in servers.values()), N=ks.N, f=f, seeds=ks.seeds[j], pairs={x: k for x, k in ks.pairs.items() if j in x}) for j, v in servers.items()][-1]

    def profile(w, members=None, servers=None, **over):
        servers, o = servers or w.v, w.over | over; key = (lambda n: n.vk) if "V3" in o.get("variants", ()) else (lambda n: n.ek)
        p = dict(f=1, M=len(servers), T=len(servers), named=False, flat=False, one=False, omega=55, dealer=None, Tp=3, r=2, variants=()) | o
        p.setdefault("approvers", p["T"])
        return p | dict(servers=tuple((v.engine, key(v)) for v in servers.values()), group=tuple(key(i) for i in (w.x[:2] + w.h if members is None else members)))

    def channel(w, i, v, swap=None, last=True):
        """A run between two nodes. last=False holds back the MAC toward the second."""
        a, b = i.salt(peer=v.ek), v.salt(peer=i.ek); salts = (a, b) if i.ends(v.ek)[0] == i.ek else (b, a)
        if None in salts: return False
        ca, cb = i.named(peer=v.ek, salts=salts), v.named(peer=i.ek, salts=salts)
        if None in (ca, cb): return False
        mi, mv = i.keyed(peer=v.ek, ct=cb), v.keyed(peer=i.ek, ct=swap(ca) if swap else ca)
        return bool(i.joined(peer=v.ek, mac=mv)) & bool(v.joined(peer=i.ek, mac=mi) if last else True)

    def give(w, p, members, servers=None, skip=()):
        """Callers set the profile, and missing channels are made."""
        servers = servers or w.v
        if not all([n.profile(profile=p) for n in list(servers.values()) + list(members)]): return False
        for i in members:
            for v in servers.values():
                if "V3" not in p["variants"] and i.ek not in v.chans and i not in skip: w.channel(i, v)
        return True

    def key(w, members=None, seed=11, servers=None, setup="own", dealer=None, enrol=True, skip=(), by=None, told=False, names=None, early=None, **over):
        """A key with its group. by gives other profiles to some servers. Gives None if an honest party refuses."""
        servers, members = servers or w.v, w.x[:2] + w.h if members is None else members; p = w.profile(members, servers, dealer=names, **over)
        if not told and not w.give(p, members, servers, skip): return None
        g, salts = group(len(servers), p["f"], seed), w.net.rng.bytes(64); pub = flat(g.pub); at = lambda j: flat(g.keys.mem[j]["key"])
        if dealer: kids = {v.dealt(profile=tag(p), setup=setup, dealer=dealer, salt=salts, points=at(j), pub=pub) for j, v in servers.items()}
        else:
            names = {j: v.keygen(profile=tag((by or {}).get(j, p)), setup=setup, salts=salts, **({"told": p} if told else {})) for j, v in servers.items()}
            true = {x for j, x in names.items() if not servers[j].corrupt}
            if len(true) > 1 or None in true: return None
            if early: early(H("keyname", *true))      # the name of the key is public before the pass
            kids = {v.made(name=names[j], points=at(j), pub=pub) for j, v in servers.items() if names[j] in true}
        k = Box(p=p, kid=kids.pop(), pk=g.pub.pk, g=g, v=servers, seed=seed, members=members, setup=setup); k.pf = pf_of(w.net, p); k.entry = J("entry", k.pf, k.kid)
        for i in members if enrol else ():
            if not i.corrupt and i not in skip: w.enrol(i, p, k)
        return k

    def enrol(w, i, p, k, told=None, mine=None, pk=None, kid=None):
        """The servers of p vouch for the key k, and corrupt ones for what the signer expects."""
        kid, pk, me = kid or k.kid, pk or k.pk, i.me(p); by = {c: v for v in list(w.v.values()) + list(k.v.values()) for c in (v.ek, v.vk)}
        proofs = [by[c].vouches(p, (mine or {}).get("pf", pf_of(w.net, p)), kid, pk, me) if by[c].corrupt else by[c].vouch(kid=k.kid, signer=me, **told or {}) for c in chans_of(p)]
        return i.enrol(profile=tag(p), kid=kid, pk=pk, proofs=proofs, **mine or {})

    def batch(w, k, count=2, prep=None, O=(), to=None, setup=None, wait=False):
        """An ideal batch. to maps numbers to processes. With wait it gives the pass later."""
        to = to or k.v; prep = prep or tuple(k.v)[:k.p["M"]]; salts = w.net.rng.bytes(64); n = w.made[k.seed, count] = w.made.get((k.seed, count), -1) + 1
        rid = {to[j].join(kid=k.kid, setup=setup or k.setup, prep=prep, O=O, salts=salts) for j in prep}
        if len(rid) > 1 or None in rid: return None
        rid = rid.pop(); items, ys, ms = pool(k.g.N, k.g.f, k.seed, n, count); b = Box(last=H("last", rid), k=k)
        b.atts, b.gates = [(b.last, "attempt", i) for i in range(count)], [(b.last, "gate", i) for i in range(count)]
        w.true |= dict(zip(b.atts + b.gates, ys + ms)); b.give = lambda: [to[j].passed(rid=rid, last=b.last, items=items[j]) for j in prep]
        if not wait: b.give()
        return b

    def find(w, k, *atts, shape=form, gates=None, band=False, word=b"m", pk=None):
        """A message on which all these attempts sign, with or without Band. It reads the true nonces, in place of many more runs. pk is the key under which mu is formed."""
        for n in range(3000):
            M = shape(word + b" %d" % n); mu = mu_of(pk or k.pk, M)
            if all((x := stock(k.g, w.true[a], mu, k.p["omega"], w.true[(gates or {}).get(a, (a[0], "gate", a[2]))])).sig and x.band == band for a in atts): return M

    def word(w, i, entry, M):
        i.consent(entry=entry, context=M[2:2 + M[1]], message=M[2 + M[1]:]); w.words.append((entry, form(M[2 + M[1]:], M[2:2 + M[1]])))

    def yes(w, i, k, M, G, tk, I=None, entry=None, word=True, mu=None, md=None, **told):
        """The reply of a signer. A corrupt one gives MACs on any fields."""
        if i.corrupt:
            ak = ask_of(w.net, k.pf, k.kid, G, tk, mu or mu_of(k.pk, M), md or J("message", M), I)
            return i.sk.sign(text("yes", ak, i.vk)) if "V3" in k.p["variants"] else [i.mac(i.chans[c], "yes", ak, *i.both(i.ek, c, "an approval")) for c in chans_of(k.p)]
        if word: w.word(i, entry or k.entry, M)
        return i.approve(entry=entry or k.entry, M=M, G=G, tk=tk, **({} if I is None else {"I": I}), **({"mu": mu} if mu else {}), **told)

    def take(w, k, G, tk, mu, md, I, replies, who=None, to=None, at=None, **told):
        """replies are aligned with at, or with I. Gives the ask if all servers that are asked take it."""
        V, to, got = told.get("variants", k.p["variants"]), to or k.v, set()
        if None in replies: return None
        for j in who or to:
            mine = replies if "V3" in V else [x[j - 1] for x in replies]
            proof = dict(each=list(zip(at or I, mine))) | ({"I": I} if "V1" in V else {}) if {"V2", "V3"} & set(V) else dict(I=I, sum=total(mine))
            got.add(to[j].take(G=G, tk=tk, mu=mu, md=md, **proof, **told))
        return got.pop() if len(got) == 1 else None

    def ask(w, k, M, G, signers=None, **more):
        """One ask on true fields. Gives it with a call that shows the recorded MACs again."""
        signers = signers or w.x[:2] + w.h[:1]; tk, I = w.net.rng.bytes(32), tuple(k.members.index(i) for i in signers)
        replies = [w.yes(i, k, M, G, tk, I if "V1" in k.p["variants"] else None) for i in signers]
        again = lambda G=G, **x: w.take(k, G, tk, mu_of(k.pk, M), J("message", M), I, replies, **x)
        return again(**more), again

    def sign(w, k, ak, att, M, **more): return ak and Lead(w, k, ak, att, mu_of(k.pk, M), **more).start().go().signature()
    def count(w, k, M): return w.words.count((k.entry, M))
    def forged(w, k, M, sig): return bool(sig) and verify(k.pk, sig, M) and w.count(k, M) < k.p["Tp"] - sum(i.corrupt for i in k.members)
    def twice(w, k, M, *sigs): return all(sigs) and distinct(sigs) and all(verify(k.pk, s, M) for s in sigs) and w.count(k, M) < len(sigs)


class Lead(Seat):
    """The coordinator of one run. It adds what it gets, and holds no secret."""

    def __init__(s, w, k, ak, att, rep, gate=None, O=None, to=None, by=None, **told):
        super().__init__(w.net, "coordinator")
        s.k, s.mu, s.to, s.by, s.log, s.out, s.whole = k, rep, to or k.v, by or {}, {}, {}, {}
        s.req = dict(kid=k.kid, O=O or tuple(k.v)[:k.p["T"]], attempt=att, gate=gate or (att[0], "gate", att[2])) | ({"ak": ak} if ak else {}) | told

    def start(s, who=None):
        for j in who or s.req["O"]: s.out[j] = s.to[j].start(**s.req | s.by.get(j, {}))
        return s

    def go(s, rounds=99, hold=None, spoil=None, lie=None, until=None, quiet=False):
        """At the first Verdict after Low, hold gets no reply and spoil a false one. lie changes the sums of Release to which server 1 adds a term. With quiet all marks are told as 0."""
        for _ in range(rounds):
            live = {j: x for j, x in s.out.items() if x and x["out"] is not None}
            if not live or until in s.log: break
            first = next(iter(live.values()))["out"]
            if any(type(x["out"]) is not type(first) for x in live.values()): break
            if isinstance(first, list):
                for x in first:
                    got = {j: m["msg"] for j, t in live.items() for m in t["out"] if m["name"] == x["name"] and m["msg"] is not None}
                    s.log[x["name"]] = add_up(Box(join=None, n=x["n"], ring=RING[x["ring"]], mod=None), got.values()); s.whole[x["name"]] = set(x["senders"]) <= set(got)
                    if lie and x["name"][0] == "z" and 1 in x["senders"]: s.log[x["name"]] = lie(s.log[x["name"]])
                reply = dict.fromkeys(live, {x["name"]: 0 * s.log[x["name"]] if quiet and x["name"][0] == "mark" else s.log[x["name"]] for x in first})
            else:
                rings = next(iter(first.values())); late = ("low", 0) in s.log
                reply = {v: {n: RING[n].total(np.concatenate([t["out"][v][n] for t in live.values() if v in t["out"]] + [RING[n].zero(1)])) for n in rings} for v in live}
                if late and spoil: reply[spoil] = {n: RING[n].add(x, RING[n].up(RING[n].at(1))) for n, x in reply[spoil].items()}
                if late and hold: s.to[hold].close(run=live[hold]["run"]); del reply[hold]
            s.out = {j: s.to[j].reply(run=live[j]["run"], reply=reply[j]) for j in reply}
        return s

    def end(s):
        for j, x in s.out.items():
            if x: s.to[j].close(run=x["run"])
        return s

    def signature(s, honest=False):
        if ("z", 0) not in s.log: return None
        w1 = word(s.log["top",].reshape(4, -1)); ct = challenge(s.mu, w1); z = np.concatenate([s.log["z", i] for i in range(len(s.req["O"]))])
        try: sig = s.k.g.signature(Box(z=centre(z.reshape(5, 256)), ct=ct, c=sample_in_ball(ct), w1=w1.reshape(6, 256)))
        except (IndexError, ValueError): sig = sig_encode(ct, centre(z), np.zeros((6, 256)))      # too many hints
        if honest and s.keeps("Verify"):
            try: mldsa.MLDSA65PublicKey.from_public_bytes(s.k.pk).verify_mu(sig, s.mu)
            except Exception: return None
        return sig
