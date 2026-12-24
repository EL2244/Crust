"""Plays on Tables A, B and D of specs/moulin-tracked.md. Each takes a world, N, T and the corrupt set."""
from _moulin_tracked_inputs_scene import *


def shifted(d, **pub): return dict(wire(d), pub=dict(d["pub"], **pub))
def moved(d): return shifted(d, shift=dict(d["pub"]["shift"], G=bump(d["pub"]["shift"]["G"], 0, 99)))
def signs(K, l, msg=MSG, **kw): return any(isinstance(l.session(a, msg, **kw), bytes) for a in l.live()) if l else False
def held(K, who): return K.is_key(join({j: x[0] for j, x in K.points(who).items()}, P))
def edit(r, field, f): return dict(r, sums=dict(r["sums"], **{field: f(r["sums"].get(field))}))


def described(net, N, T, C, how):
    """A key under a description that no operator approved, that lists one key twice, or whose threshold passes N. Or two keys on one approval."""
    if how == "lower":
        K = Group(net, 4, 2, {3, 4}, Group(net, 4, 3, {3, 4}).hosts, approve=False)
        return K.born() and held(K, K.C)
    if how == "twice":
        x = Host(net, True)
        K = Group(net, 3, 2, {2, 3}, {1: Host(net), 2: x, 3: x})
        return K.generate(starts=2) and K.acknowledge() and held(K, K.C)
    if how == "above":
        K = Group(net, 3, 4, {3})
        return K.born() and not held(K, K.hosts)
    K = Group(net, N, T, C).born()
    for j in K.C:
        K.hosts[j].starts = 99
    return K.generate(starts=0)


def request(net, N, T, C, how):
    K = Group(net, N, T, C).born()
    a, c = K.good[0], sorted(C)
    if how == "stranger":
        return K.batch(K.lead(accepted=False))
    if how == "relay":      # a second coordinator starts a party on the request of the first, and relays frames both ways
        A, B = K.lead(False), K.lead()
        A.load(K.data, K.acks), B.load(K.data, K.acks)
        S = tuple(sorted([a] + c))
        req, who = dict(kind="batch", group=A.group["name"], S=S, lead=A.key, fresh=A.fresh()), {j: Signer(K.hosts[j]) for j in S}
        [p.load(data=K.data, acks=K.acks, index=j) for j, p in who.items()]
        B.begin({a: who[a]}, req)
        first = B.M[1][a] and dict(n=0, body=B.M[1][a], tag=H(B.link[a], "up", 0, B.M[1][a]))
        A.down = lambda j, f: dict(f, tag=H(B.link[a], "down", f["n"], f["body"])) if j == a and f["n"] else f
        A.up = lambda j, f: first if j == a and A.count[a] == 0 and first else f
        A.run_(who, req)
        return bool(first) and (K.framed(A) or a not in A.silent)
    if how == "approval":      # an approval for another group
        [h.approved.add((b"other", b"", b"m")) for h in K.hosts.values()]
        return signs(K, K.batch(K.lead()), b"m", hook=lambda r, x: dict(x, group=b"other") if r == 1 else x)
    if how == "other":      # two keys of one description, and an honest coordinator asks for the one that this process has not loaded
        first, acks, S = K.data, K.acks, tuple(sorted([a] + c))
        K.generate(), K.acknowledge(), K.name(first["name"])
        K.hosts[a].group = K.data["name"]
        l, who = K.lead(False), {j: Signer(K.hosts[j]) for j in S}
        l.load(first, acks), [p.load(data=K.data if j == a else first, acks=K.acks if j == a else acks, index=j) for j, p in who.items()]
        l.run_(who, dict(kind="batch", group=l.group["name"], S=S, lead=l.key, fresh=l.fresh()))
        return K.framed(l)
    par = dict(net.L.sets["small"], window=(0, P))
    return K.bent(K.batch(K.lead(), **dict(short=dict(S=tuple(sorted([a] + c[1:]))), repeat=dict(S=tuple(sorted([a] + c[1:])) + (max([a] + c[1:]),)), wide=dict(par=par))[how]))


def stored(net, N, T, C, how):
    """Recovery data that were changed, at a load, at a read back, at a verifier or at the coordinator."""
    K = Group(net, N, T, C)
    if how in ("back", "unread"):
        K.generate()
        if how == "back":
            return K.acknowledge(dict(moved(K.data), name=group_name(moved(K.data)))) and K.bent(K.batch(K.lead()))
        b, name = K.good[-1], K.data["name"]      # b is handed no data and never reads back, and the applications take the name as a verifier does
        [Signer(h).write(data=K.data, index=j) for j, h in K.hosts.items() if j != b]
        K.acks = [Signer(h).back(name=name, data=K.data, index=j) if j != b else (bytes(32),) for j, h in K.hosts.items()]
        if Verifier(net, H(K.desc)).take(data=K.data, acks=K.acks):
            K.name(name)
        return K.batch(K.lead(), tuple(j for j in K.hosts if j != b))
    K.born()
    V, coms, a = Verifier(net, H(K.desc)), K.data["pub"]["coms"], K.good[0]
    false = shifted(K.data, coms=[dict(c, body=bump(c["body"])) if j == a else c for j, c in enumerate(coms, 1)])
    if how == "load":
        return K.bent(K.batch(K.lead(), data=moved(K.data)))
    if how == "point":
        return K.batch(K.lead(), data=false)
    if how == "second":      # the application names one key, and a second key of the same description is loaded
        first = K.data["name"]
        K.generate(), K.acknowledge(), K.name(first)
        return K.batch(K.lead())
    if how == "withheld":      # a cheater gives its acknowledgement to the coordinator alone
        l, S, few = K.lead(False), tuple(sorted([a] + sorted(C))), [x if j != max(C) else (bytes(32),) for j, x in enumerate(K.acks, 1)]
        who = {j: Signer(K.hosts[j]) for j in S}
        l.load(K.data, K.acks), K.applied(l.hand() or few), [p.load(data=K.data, acks=l.hand() or few, index=j) for j, p in who.items()]
        l.run_(who, dict(kind="batch", group=K.data["name"], S=S, lead=l.key, fresh=l.fresh()))
        return a in l.silent
    if how == "planted":      # false acknowledgements come to a load first and true ones later, and then the first verifier is gone
        [Signer(K.hosts[j]).load(data=K.data, acks=x, index=j) for x in ([(bytes(32),)] * N, K.acks) for j in K.good]
        kept = [K.hosts[j].store[K.data["name"]] for j in K.good]
        return all("acks" in x for x in kept) and not any(V.take(data=x["data"], acks=x["acks"]) for x in kept)
    if how == "unacknowledged":      # a cheater gives its acknowledgement to the verifier of the applications only, and what this verifier hands out is late
        l, S, few = K.lead(False), tuple(sorted([a] + sorted(C))), [x if j != max(C) else (bytes(32),) for j, x in enumerate(K.acks, 1)]
        who = {j: Signer(K.hosts[j]) for j in S}
        if l.load(K.data, few):
            [p.load(data=K.data, acks=l.hand(), index=j) for j, p in who.items()]
            l.run_(who, dict(kind="batch", group=l.group["name"], S=S, lead=l.key, fresh=l.fresh()))
        return a in l.silent
    if how == "uncalled":      # applications and caller name one key, and the coordinator is handed a second key of the same description, which all acknowledged
        first, acks, S = K.data, K.acks, tuple(sorted([a] + sorted(C)))
        K.generate(), K.acknowledge(), K.name(first["name"])
        l, who = K.lead(False), {j: Signer(K.hosts[j]) for j in S}
        [p.load(data=first, acks=acks, index=j) for j, p in who.items()]
        if l.load(K.data, K.acks):
            [p.load(data=K.data, acks=l.hand(), index=j) for j, p in who.items()]
            l.run_(who, dict(kind="batch", group=l.group["name"], S=S, lead=l.key, fresh=l.fresh()))
        return a in l.silent
    if how == "judge":
        l, S = K.lead(False), tuple(sorted([a] + sorted(C)))
        who = {j: Signer(K.hosts[j]) for j in S}
        [p.load(data=K.data, acks=K.acks, index=j) for j, p in who.items()]
        if l.load(false, K.acks):
            l.run_(who, dict(kind="batch", group=K.data["name"], S=S, lead=l.key, fresh=l.fresh()))
        return K.framed(l)
    other = shifted(K.data, t=bump(K.data["pub"]["t"], m=Q))
    if how == "name":
        return V.take(data=other, acks=K.acks)
    if how == "weaker":
        W = Group(net, 4, 2, {3, 4}, Group(net, 4, 3, {3, 4}).hosts).born()
        return Verifier(net, H(dict(W.desc, T=3))).take(data=W.data, acks=W.acks) and held(W, W.C)
    return V.take(data=other, acks=[(net.sign(K.hosts[min(C)].sk, "ack", group_name(other)) if how == "one" else bytes(32),)] * N)


def network(net, N, T, C, how):
    """The network changes frames beside an honest coordinator, or swaps two links of one operator."""
    link = net.rng.bytes(32)
    K = Group(net, N, T, (), {j: Host(net, link=link if j < 3 else None) for j in range(1, N + 1)})
    l = K.lead(False)
    if how == "down":
        l.down = lambda j, f: dict(f, body=dict(f["body"], fresh=b"x")) if j == 1 and f["n"] == 2 else f
    if how == "up":
        l.up = lambda j, f: dict(f, body=dict(f["body"], entry=dict(f["body"]["entry"], kl=bump(f["body"]["entry"]["kl"])))) if j == 1 and f and f["n"] == 2 and "entry" in f["body"] else f
        l.stop = 4
    K.generate(lambda: l, tries=1, who=lambda: {j: Signer(K.hosts[3 - j if how == "swap" and j < 3 else j]) for j in K.hosts})
    return K.framed(l)


def middle(net, N, T, C):
    """The coordinator sits between two honest parties in key generation and reads both dealt points."""
    K, (a, b), L = Group(net, 3, 2, {3}), (1, 2), net.L
    def make():
        l, dk = K.lead(), net.rng.bytes(32)
        ek, seeds, n = net.key("kem", dk), {}, L.ns + L.ng + L.rows
        def three(r, j):
            if j == b:
                key, ct = l.M[2][b]["peer"][a], r["parts"][a]
                new, ss = net.encaps(key, net.rng.bytes(32))
                seeds.update(a=F(net.decaps(dk, ct), l.run, a, b, ek, ct), b=F(ss, l.run, a, b, key, new))
                r["parts"][a] = new
            return r
        pad = lambda e, x, y: np.r_[draw(P, n, seeds[e], "pad", ("deal", P), x, y), draw(Q, L.n1 + L.rows + 1, seeds[e], "pad", ("deal", Q), x, y)]
        def four(r, j):
            if j in (a, b):
                i, (x, y) = a + b - j, ("ab" if j == b else "ba")
                word = l.M[4][i]["to"][j] - pad(x, i, j)
                l.seen[i] = word[:L.ns] % P
                new = word + pad(y, i, j)
                r["mine"] = (r["mine"] - l.M[4][i]["to"][j] + np.r_[new[:n] % P, new[n:] % Q]) % P
            return r
        l.seen, l.tweak = {}, {(2, "each"): lambda r, j: dict(r, parts=r["parts"] | {b: ek}) if j == a else r, (3, "each"): three, (4, "each"): four}
        return l
    l = K.generate(make)
    if not (l and K.acknowledge()):
        return False
    c = l.who[3]
    at3 = lambda i: (l.M[4][i]["to"][3][:L.ns] - draw(P, L.ns + L.ng + L.rows, c.kept[i], "pad", ("deal", P), i, 3)[:L.ns]) % P
    return K.is_key(K.data["pub"]["shift"]["s"] + sum(join({a + b - i: l.seen[i], 3: at3(i)}, P) for i in (a, b)) - c.k)


def ends(net, N, T, C):
    """Pads that name no sender cancel between the two dealings of a pair."""
    K, L = Group(net, 3, 2, {2}), net.L
    l = K.generate()
    if not (l and K.acknowledge()):
        return False
    c, word = l.who[2], lambda i, j: l.M[4][i]["to"][j][:L.ns]
    at2 = add(word(i, 2) - draw(P, L.ns + L.ng + L.rows, c.kept[i], "pad", ("deal", P), *((i, 2) if "pad ends" not in net.drop else ()))[:L.ns] for i in (1, 3))
    f = {i: (word(i, 2) - draw(P, L.ns + L.ng + L.rows, c.kept[i], "pad", ("deal", P), *((i, 2) if "pad ends" not in net.drop else ()))[:L.ns]) % P for i in (1, 3)}
    slope = word(1, 3) - word(3, 1) - f[1] + f[3]
    return K.is_key(K.data["pub"]["shift"]["s"] + at2 - 2 * slope - c.k)


def wrap(net, N, T, C):
    """A delivered sum is moved next to P/2. True if some runs end and some fail, so that the verdict follows a hidden pad."""
    seen, n = set(), net.L.ns + net.L.ng + net.L.rows
    for _ in range(8):
        K = Group(net, 3, 2, {3})
        def four(r, j):
            x = K.last.who[3]
            y = int(r["mine"][n]) - int(draw(Q, net.L.n1 + net.L.rows + 1, x.kept[1], "pad", ("deal", Q), 3, 1)[0])
            return dict(r, mine=bump(r["mine"], n, (P // 2 - y) // Q * Q)) if j == 1 else r
        seen.add(bool(K.generate(lambda: K.lead(e4=four))))
    return len(seen) == 2


def keygen(net, N, T, C, how):
    """A cheater or the coordinator changes key generation. The shift lies on Gamma, on t or on the sharing modulo q."""
    K, L = Group(net, N, T, C), net.L
    g, G, tweak = L.ns, lambda x: bump(x, L.ns, 99), {}
    true5 = lambda e, s: dict(e, five=(e["five"] - dot(s.rows()[2], bump(np.zeros(L.ns + L.ng), g, 99))) % P)
    rows_on = lambda e, s: dict(e, rP=(e["rP"] - dot(s.rows()[0], bump(np.zeros(L.ns + L.ng), g, 99))) % P)
    deal = lambda d, s: dict(d, mG=bump(d["mG"], 0, 99))
    early = lambda s: kernel(draw(P, (L.rows, L.ns + L.ng), s.views[3], 2)[:, L.ns:])
    lies = dict(degree=dict(polynomials=lambda f, s: tuple(np.r_[x, [bump(0 * x[0], g * (m == P), 99 * (m == P))]] for x, m in zip(f, (P, Q)))),
                zero=dict(polynomials=lambda f, s: (G(f[0]), f[1])), field=dict(polynomials=lambda f, s: (f[0], bump(f[1], m=Q))), wide=dict(mask=lambda k, s: bump(k, 0, P // 2)),
                below=dict(mask=lambda k, s: k - (np.arange(len(k)) == 0) * (P // 2 + 2 ** 37)),
                five=dict(dealing=deal, lists=true5), sum=dict(dealing=deal), one=dict(stored_point=lambda a, s: G(a)), rows=dict(point=lambda p, s: dict(p, P=G(p["P"])), lists=rows_on),
                early=dict(dealing=lambda d, s: dict(d, mG=(d["mG"] + early(s)) % P)),
                image=dict(image=lambda x, s: bump(x, m=Q)), long=dict(image=lambda x, s: L.image(s.rho(), bump(s.deal["k"])), witness=lambda w, s: dict(d=dict(w["d"], k=bump(w["d"]["k"])), seed=LONG)),
                kernel=dict(image=lambda x, s: (x + kernel(draw(Q, (2, len(x)), H("rows", (s.run, s.i, "image"), s.views[-1], dict(deal=s.E[4][s.i]["deal"]), 0), 2), Q)) % Q))
    K.lie(**lies.get(how, {}))
    if how == "point":
        tweak = dict(e4=lambda r, j: dict(r, mine=G(r["mine"])) if j == K.good[0] else r)
    if how == "adds":
        tweak = dict(r11=lambda r, j: edit(r, "image", lambda _: bump(add((e["image"] for e in r["entries"].values()), Q), m=Q)))
    if how == "bits":
        tweak = dict(r3=lambda r, j: edit(r, "bits", lambda b: 1 + 0 * b))
    if how == "rho":
        def fill(n, M):
            c = min(C)
            while n == 10 and all(M.values()) and H("rho", [M[j]["entry"]["share"] for j in K.hosts], K.last.views[9])[0]:
                M[c]["entry"]["share"] = net.rng.bytes(48)
        return K.born(lambda: K.lead(fill=fill)) and K.data["pub"]["rho"][0] == 0
    if how in ("bits", "failed"):
        return any(K.born(lambda: K.lead(**tweak)) and not L.bits(K.s).all() for _ in range(12))
    if not K.born(lambda: K.lead(**tweak)):
        return False
    K.lie()
    if how == "field":
        return not K.is_key(join({j: x[1] for j, x in K.points(list(K.hosts)[:T]).items()}, Q), Q)
    return K.false_t() if how in ("wide", "below", "image", "long", "kernel", "adds") else K.bent(K.batch(K.lead()))


def opened(net, N, T, C, how):
    """One process exits and takes the key step."""
    K = Group(net, N, T, C).born()
    a, got = K.good[0], {}
    def ask(l): got.update(l.send(a, "ask", "exit") or {})
    l = K.lead()
    if how == "before":
        l.tweak = {(9, "each"): lambda r, j: (ask(l) if j == a else 0) or r}
    if how == "after":
        l.tweak = {(12, "each"): lambda r, j: (ask(l) if j == a else 0) or r}
    K.batch(l)
    if "exit" not in got or not l.M.get(12, {}).get(a):
        return False
    return with_others(K, l, a, (l.M[12][a]["entry"]["ks"] + shadow(l, a, got["exit"], 3).b["masks"]["r"])[:net.L.ns])


def stand_in(net, N, T, C):
    """The coordinator plays an honest party toward another, with a process of its own. True if all acknowledge the key."""
    K = Group(net, N, T, C)
    x, b = Host(net, True), K.good[1]
    x.starts = 99
    def make():
        l = K.lead()
        l.links[b] = x.link
        return l
    return K.generate(make, who=lambda: {j: Signer(x if j == b else h) for j, h in K.hosts.items()}) and K.acknowledge()


def unnamed(net, N, T, C, how):
    """A cheater breaks key generation beside an honest coordinator. True if it is neither identified nor silent."""
    K = Group(net, N, T, C)
    lie5 = lambda m, s: dict(m, to={j: bump(x) for j, x in m["to"].items()})
    K.lie(**dict(range=dict(image=lambda x, s: x + Q), stored=dict(message_12=lambda m, s: dict(m, entry=dict(stored=m["entry"]["stored"][:2] + (bytes(32),)))),
                 number=dict(message_4=lie5, exit=lambda m, s: dict(m, last=1)))[how])
    done = K.generate(lambda: K.lead(False))
    return not (done and K.acknowledge()) and K.escaped(K.last) and 4 in K.last.M


def late(net, N, T, C):
    """A cheater sends its exit in the commit round. True if it is neither identified nor silent."""
    K = Group(net, N, T, C)
    def make():
        l = K.lead(False)
        def up(j, f):
            if j == min(C) and f and f["n"] == 9:
                b = dict(exit=l.who[j].old, last=9, complaint=False)
                return dict(f, body=b, tag=H(l.link[j], "up", 9, b))
            return f
        l.up = up
        return l
    K.lie(message_9=lambda m, s: setattr(s, "old", s.open) or m)
    return not K.generate(make) and K.escaped(K.last)
