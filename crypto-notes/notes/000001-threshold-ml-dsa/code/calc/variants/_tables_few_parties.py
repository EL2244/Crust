"""Parties for tables_few_toy.py. A step takes one message and makes the tests of Tables A to C in proofs/tables-large-alone.md.

need() and keeps() name tests, which a corrupt party skips. has() names a rule on how a value is formed, which all parties follow. hard() is a test that no net drops.
After the request of a hand-off, groups and wires are named by their places in it.
"""
from pathlib import Path

exec((Path(__file__).resolve().parent / "tables_large_toy.py").read_text().split("class Group:")[0].split('"""', 2)[2])
from _inputs_kit import Net, Party, Refused, controls, rising, step      # noqa: E402
from _tables_few import Wide, add, cut, ints, kapply, limbs, sub, val, wapply, winv, wsum, wweights      # noqa: E402

RINGS, WIDE, MEMO = {5: Ring(5, 3), 8: Ring(8, 4)}, {w: Wide(w) for w in (5, 8)}, {}
stream = lru_cache(40000)(lambda key, label, n: raw(n, key, label))
DEG = dict(U=1, G=1, rho=1, lam=1, a=1, beta=1, a2=1, b0=1, b1=1, lU=2, lrho=2, lG=2, ba=2, lb=2, b0a=2, b1a=2, s1=0)
FIELDS = "kid runs S salts L k att kit groups wires pairs".split()
memo = lambda key, make: MEMO[key] if key in MEMO else MEMO.setdefault(key, make())
name_of = lambda req: H("hand", *[repr(req[x]) for x in FIELDS])
root_of = lambda hid, i, cms: H("root", hid, i, list(cms))
commit = lambda kid, j, salt, i, e: H("commit", kid, j, salt, i, e)


def hard(*tests):
    if not all(tests):
        raise Refused("hard")


def later(*fields):
    """A step on an open list. A message with other fields closes the list too."""
    def mark(f):
        g = step(*fields)(f)
        def run(s, **msg):
            n, out = len(s.net.refused), g(s, **msg)
            if s.net.refused[n:] and s.net.refused[-1][2] == "fields" and msg.get("name") in s.lists:
                s.end(s.lists[msg["name"]])
            return out
        return run
    return mark


def has(net, rule):
    net.met.add(rule)
    return rule not in net.drop


def public(rho, t):
    """The public part of a key, from rho and t."""
    def make():
        k, a = object.__new__(Key), expand_a(rho)
        k.A, k.off, k.t, k.t1 = Matrix(a), Offsets(a), t, power2round(t)[0]
        k.pk = rho + pack(k.t1, 10)
        k.verifier = mldsa.MLDSA65PublicKey.from_public_bytes(k.pk)
        return k
    return memo(("pub", rho, t.tobytes()), make)


PICKS = {}


def picked(pub, mu, w, seed):
    key = pub.pk[:32], mu, w.shape, w.tobytes(), seed
    if len(PICKS) > 3000:
        PICKS.clear()
    return PICKS[key] if key in PICKS else PICKS.setdefault(key, pub.pick(mu, w, seed))


class Prof:
    """What a party forms from the fields of a profile."""

    def __init__(p, x):
        p.__dict__.update(x)
        p.N, p.inside, p.R, p.W, p.hash = len(p.holders), p.signers is None, RINGS[p.w], WIDE[p.w], H(repr(sorted(x.items())))
        p.n, p.n1, p.g, p.top, p.nK, p.lanes = 64 + p.more, 17 + p.more, p.T.bit_length(), (p.N - 2 * p.f + 1) // 2, p.W.n, p.R.L

    def line(p, role, n): return "holder" if role == "helper" or p.inside else "signer", n
    def keys(p, role): return p.holders if role == "holder" else p.signers
    def key(p, line): return p.keys(line[0])[line[1]] if 0 <= line[1] < len(p.keys(line[0])) else None
    def part(p, L, k): return rising(L) and all(0 <= a < p.N for a in L) and (len(L), k) in p.panels
    def set(p, S): return len(S) == p.T and rising(S) and all(p.key(p.line("signer", j)) for j in S)
    def wt(p, who, k): return memo(("wt", p.w, p.top, tuple(who), k), lambda: wweights(p.W.at([p.top + a for a in who]), p.W.at(range(k)), p.W.taps))
    def panel(p, req): return p.panels.get((len(req["L"]), req["k"])) or next(iter(p.panels.values()))
    def wanted(p, req, kind): return (p.f + 1, p.f + req["k"], 2 * (p.f + req["k"]) - 1)[DEG[kind]]
    def senders(p, req, hid, kind): return (2 * req["L"])[hid[0] % len(req["L"]) * p.turns:][:p.f if p.short == "senders" and kind != "s1" else p.wanted(req, kind)]

    def makers(p, req, g, slot):
        R = [req["L"][(5 * (g * req["k"] + slot) + i) % len(req["L"])] for i in range(p.panel(req)[1])]
        return R[:p.f if p.short == "makers" else p.panel(req)[0]], R

    def widths(p, req):
        T1, T2, _ = p.panel(req)
        return (CON.hid[0] * CON.d1 ** 2 + 32 * 1183 ** 2) / max(1, T1 - p.f), (CON.hid[1] * CON.d2 ** 2 + 1200 ** 2) / max(1, T2 - p.f)

    def shape(p, kind):
        T, w = p.T, p.w
        if kind in ("U", "lU"): return "n1", -(-256 // w)
        if kind in ("G", "lG"): return "n", -(-128 // w)
        if kind in ("s1", "y"): return "q", 1280
        return ("n" if kind in ("rho", "lam", "a", "lrho", "beta", "ba") else "K"), dict(beta=T, ba=T, b0=T, b1=T, b0a=T, b1a=T, lb=128).get(kind, 1)

    def rows(p, req):
        todo = [("U", g) for g in range(len(req["groups"]))] + [("lU", x) for x in req["pairs"]] + [("G", 0), ("s1", 0)]
        return todo + [(k, x) for x in range(len(req["wires"])) for k in DEG if k not in ("U", "lU", "G", "s1") and (p.chain or k[:2] != "b0")]

    def r(p, net, key, kid, hid, a, j, kind, wire):
        """The stream from helper a to signer j."""
        ring, n = p.shape(kind)
        if kind == "lU": wire = wire[0] * has(net, "pair group"), wire[1] * has(net, "pair kit")
        ends = (("helper", a), ("signer", j)) if has(net, "ends") else tuple(sorted((a, j)))
        named = has(net, "kind")
        label = ("hand", kid, hid, ends, ring, kind if named else 0, wire if has(net, "wire") else 0)
        if ring == "q": return np.frombuffer(stream(key, label, 5120), np.uint32).astype(I) % q
        if ring == "K": return stream(key, label, 128 * p.nK)[:n * p.nK].reshape(n, p.nK) & B8(2 ** p.w - 1)
        return cut(stream(key, label, 16 * p.w * (n if named else 64)).view(U).reshape(-1, p.w, 2)[:n], getattr(p, ring))

    def pad(p, net, key, kid, l, j, d, step_, use, i, ring, n):
        """The pad between signers l and j, with one value for each owner."""
        x = raw(n * dict(K=p.nK, n=16 * p.w, b=32)[ring], key, step_, use * has(net, "pad use"), kid, d * has(net, "pad digest"), i * has(net, "pad position"), min(l, j), max(l, j))
        return x.view(U).reshape(n, p.w, 2) if ring == "n" else x.reshape(n, -1) & B8(2 ** p.w - 1 if ring == "K" else 255)

    def total(p, ring, xs, signs=None):
        if ring == "q": return sum(x * y for x, y in zip(xs, signs or [1] * len(xs))) % q
        if ring == "K": return xor(xs)
        return cut(wsum(np.array(xs).reshape(len(xs), -1, 2), np.array(signs or [1] * len(xs))).reshape(xs[0].shape), getattr(p, ring))

    def weigh(p, who, k, kind, slot, xs):
        ring = p.shape(kind)[0]
        if ring == "q": return memo(("q", tuple(who)), lambda: qweights([a + 1 for a in who], [0]))[0] @ np.array(xs) % q
        wt = p.wt(who, k)[slot:slot + 1]
        if ring == "K": return kapply(p.W.byte(wt), np.array(xs).reshape(len(xs), -1), p.W.tab).reshape(xs[0].shape)
        return cut(wapply(wt, np.array(xs), p.W.taps)[0], getattr(p, ring))

    def tops(p, x): return ints(x) >> 63 - p.g
    def whole(p, x, ring): return x.shape == ((p.w, 2) if ring == "n" else (p.nK,)) and (x == (cut(x, p.n) if ring == "n" else x & B8(2 ** p.w - 1))).all()


prof = lambda x: memo(("prof", repr(sorted(x.items()))), lambda: Prof(x))


class Pool:
    """The shares of one hand-off: from streams at a signer, and from rows at the coordinator."""

    def __init__(o, p, req, hid, source, senders=None, makers=None, cache=True):
        o.p, o.req, o.hid, o.source, o.told, o.made, o.known, o.cache = p, req, hid, source, senders or {}, makers, {}, cache

    def senders(o, kind): return o.told.get(kind) or o.p.senders(o.req, o.hid, kind)
    def makers(o, g, slot): return o.made or o.p.makers(o.req, g, slot)

    def share(o, kind, wire, slot):
        if (kind, wire, slot) not in o.known or not o.cache:
            who = o.senders(kind)
            o.known[kind, wire, slot] = o.p.weigh(who, o.req["k"], kind, slot, [o.source(a, kind, wire) for a in who])
        return o.known[kind, wire, slot]

    def number(o, pos, pick, tag):
        """The share of W(c), or of lambda W(c)."""
        (g, t, x, t2), p = pos, o.p
        eta, eta2 = (limbs(np.pad(v, (0, -len(v) % p.w)).reshape(-1, p.w)) for v in pick[3:])
        u = p.W.dot(eta, o.share("lU", (g, x), t) if tag else o.share("U", g, t))
        G = p.W.dot(eta2, o.share("lG", x, t2) if tag else o.share("G", 0, t2))
        return cut(limbs((ints(u) << 47) + G64 * ints(G) + ints(o.share("lrho" if tag else "rho", x, t2)[0])), p.n)

    def opened(o, pos, pick, Ws):
        (x, t), p = pos[2:], o.p
        e = cut(sub(sub(o.number(pos, pick, True), p.W.mul(Ws, o.share("lam", x, t)[0])), o.share("a", x, t)[0]), p.n)
        return e, o.share("lb", x, t)[first(p.W.trace(Ws))] ^ o.share("a2", x, t)[0]

    def ring_terms(o, pos, es): return cut(add(*(add(o.p.W.by(e, o.share("beta", *x[2:])), o.share("ba", *x[2:])) for x, e in zip(pos, es))), o.p.n)
    def k_terms(o, x, e, b): return np.array([o.p.W.kmul(e, y) for y in o.share("b" + b, *x[2:])]) ^ o.share("b%sa" % b, *x[2:])


class Node(Party):
    """A holder or an outside signer. The store holds ek, profiles, runs, admissions and keys. All else lies in memory."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.ek, s.profs, s.runs, s.ahead, s.keys, s.seen, s.sent, s.odd, s.disk = net.rng.bytes(32), {}, {}, set(), {}, set(), 0, False, Box(salt=None, stock={})
        s.live, s.stock, s.salt, s.mine, s.pools, s.lists, s.ok, s.cut = {}, {}, None, set(), {}, {}, set(), False

    def has(s, rule): return has(s.net, rule)

    def restart(s):
        s.live, s.mine, s.lists, s.ok = {}, set(), {}, set()
        s.salt = None if s.keeps("salts go") else s.disk.salt
        s.stock = {} if s.keeps("stock goes") else {d: Box(**{**vars(b), "items": list(b.items), "handed": set()}) for d, b in s.disk.stock.items()}
        s.pools = {} if s.keeps("pools go") else s.pools
        for o in s.pools.values():      # a spent item stays spent, and the other marks go
            o.mark = {x: m if m == "spent" else "free" for x, m in o.mark.items()}
        for K in s.keys.values():
            K.count *= s.keeps("count lasts")
        s.seen = s.seen if s.keeps("names stay") else {(K.kid, K.p.hash) for K in s.keys.values()}

    # ---- Table A
    @step("fields")
    def profile(s, fields):
        p = prof(fields)
        keys = p.holders + (p.signers or ())
        hard(s.ek in keys, 1 <= p.T <= len(p.signers or p.holders), all(M >= 2 * (p.f + k) - 1 and k >= 1 and T1 <= T2 <= M for (M, k), (T1, T2, _) in p.panels.items()))
        s.need(inside_T=not p.inside or p.T > p.f, keys_apart=len(set(keys)) == len(keys), width=p.w * (p.more + 1) >= 325, panels=all(T1 >= p.f + k for (M, k), (T1, T2, _) in p.panels.items()))
        s.profs[p.hash] = p
        return p.hash

    def admit(s, run, name): s.keys[name].admitted.add(run) if name in s.keys else s.ahead.add((run, name))      # a word of the caller, for a key or ahead for a profile
    def approve(s, *fields): s.ok.add(fields)      # the same: name of the key, S, message, hid and coin
    def early(s, p): return {r for r, x in s.ahead if x == p.hash or not s.keeps("ahead profile")}

    def erase(s, name):
        K = s.keys.pop(name)
        s.salt = s.disk.salt = None
        s.pools, s.lists = {h: o for h, o in s.pools.items() if o.K is not K}, {h: x for h, x in s.lists.items() if x.o.K is not K}

    def pair(s, K, runs, me, peer):
        """The layer key of a pair, from the first run of the list that serves."""
        hard(len(set(runs)) == len(runs) <= 4)
        if me == peer:
            return K.own
        fits = lambda x: x[1] == peer[1] and (x[0] == peer[0] or not s.has("roles")) and (x[2] == K.p.key(peer) or not s.has("line keys"))
        for name in runs:
            R = s.runs.get(name)
            if R and (name in K.admitted or not s.keeps("admitted")):
                at = [next((i for i, x in sorted(enumerate(R.lines), key=lambda y: y[1][0] != peer[0]) if t(x)), None) for t in (lambda x: x == me + (s.ek,), fits)]
                if tuple(at) in R.k:
                    return layer(name, me, peer, K.kid, R.k[tuple(at)])
        raise Refused("no run")

    def store(s, name, kid, p, runs, rho, t, me, point=None):
        s.need(stored_once=(kid, p.hash) not in s.seen)
        hard(name not in s.keys, p.key(me) == s.ek)
        s.keys[name] = Box(name=name, kid=kid, p=p, rho=rho, t=t, pub=public(rho, t), me=me, point=point, own=s.fresh(), admitted=s.early(p) & set(runs), count=0)
        s.seen.add((kid, p.hash))
        s.ahead -= {x for x in s.ahead if x[1] == p.hash and s.keeps("ahead lapses")}
        return name

    @step("kid", "signer", "runs", "rho?", "t?")
    def vouch(s, kid, signer, runs, rho=None, t=None):
        K = s.keys.get(kid)
        hard(K and not K.p.inside)
        rho, t = (K.rho, K.t) if s.keeps("holder forms") or rho is None else (rho, t)
        return key_mac(s.net, s.pair(K, runs, K.me, ("signer", signer)), rho, t, K.p, K.me[1], signer)

    @step("profile", "kid", "rho", "t", "runs", "mac", "senders?")
    def record(s, profile, kid, rho, t, runs, mac, senders=None):
        p = s.profs.get(profile)
        hard(p and not p.inside and s.ek in p.signers, len(rho) == 32, t.shape == (1536,))
        me, name = ("signer", p.signers.index(s.ek)), H("record", kid, rho, t, repr(runs), p.hash)
        who = range(p.N) if s.keeps("all holders") or senders is None else senders
        K = Box(p=p, kid=kid, admitted=s.early(p))
        if (xor([key_mac(s.net, s.pair(K, runs, me, ("holder", a)), rho, t, p, a, me[1]) for a in who]) != mac).any() and not s.corrupt:
            raise Refused("all holders")      # with the rule dropped the test stays, on the holders that are told
        return s.store(name, kid, p, runs, rho, t, me)

    def tag(s, K): return K.name if s.has("record name") else K.kid      # what an approval names

    # ---- Table B
    @step("kid", "runs", "L", "k", "kind", "count", "rid")
    def join(s, kid, runs, L, k, kind, count, rid):
        K = s.keys.get(kid)
        hard(K and K.point is not None)
        hard(K.p.part(L, k) or s.corrupt, K.me[1] in L, kind in ("attempts", "kits"), 1 <= count <= 64)
        [s.pair(K, runs, K.me, ("holder", a)) for a in L]
        new = count * k * (kind == "attempts")
        s.need(cap=K.count + new <= K.p.cap)
        K.count += new
        s.live[rid] = Box(kid=kid, L=L, k=k, kind=kind)
        return True

    def passed(s, rid, dig, items, G, fits):
        """The end of an ideal batch: the points, and whether the check has passed."""
        b = s.live.pop(rid)
        if fits or not s.keeps("own pass"):
            s.stock[dig] = Box(**vars(b), items=items, G=G, handed=set())
            s.disk.stock[dig] = Box(**vars(b), items=list(items), G=G, handed=set())

    @step("key", "coins")
    def salts(s, key, coins):
        K = s.keys.get(key)
        hard(K, 1 <= coins <= 99)
        s.salt = s.disk.salt = Box(salt=s.fresh(64), K=K, coins=coins)
        s.sent += 64
        return s.salt.salt, [commit(K.kid, K.me[1], s.salt.salt, i, s.seed(K, s.salt.salt, i)) for i in range(coins)]

    def seed(s, K, salt, i): return H(K.own, "coin", K.kid, salt, i, K.name if K.p.form == "R" else 0, size=32)

    def point(s, K, req, A, B, kind, wire):
        p, W = K.p, K.p.W
        if kind in ("s1", "G", "U"): return K.point if kind == "s1" else B.G if kind == "G" else A.items[req["groups"][wire]]["U"]
        x = B.items[req["wires"][wire[1] if kind == "lU" else wire]]
        if kind in x: return x[kind]
        if kind in ("lU", "lrho", "lG"): return cut(W.by(x["lam"][0], A.items[req["groups"][wire[0]]]["U"] if kind == "lU" else x["rho"] if kind == "lrho" else B.G), p.n1 if kind == "lU" else p.n)
        if kind == "ba": return cut(W.by(x["a"][0], x["beta"]), p.n)
        if kind == "lb": return W.tab[x["b"][:, None], x["l2"]]
        return np.array([W.kmul(y, x["a2"][0] ^ x["l2"][0] * B8(kind == "b1a")) for y in x[kind[:2]]])

    def sized(s, p, req, hid, senders=None, makers=None):
        """The tests on the sets in use, which are the told ones once the rule that forms them is dropped."""
        senders = {k: (senders or {}).get(k) or p.senders(req, hid, k) for k in DEG}
        makers = [makers or p.makers(req, g, t) for g in range(len(req["groups"])) for t in range(req["k"])]
        hard(all(set(x) <= set(req["L"]) for x in senders.values()), all(set(a) <= set(b) <= set(req["L"]) for a, b in makers))
        s.need(sender_count=all(len(set(x)) == p.wanted(req, k) for k, x in senders.items()), maker_count=all((len(set(a)), len(set(b))) == p.panel(req)[:2] for a, b in makers))

    @step("req", "hid?", "makers?")
    def hand(s, req, hid=None, makers=None):
        hard(sorted(req) == sorted(FIELDS))
        K, A, B, S, G, X = s.keys.get(req["kid"]), s.stock.get(req["att"]), s.stock.get(req["kit"]), req["S"], req["groups"], req["wires"]
        hard(K, A, B)
        p, a = K.p, K.me[1]
        hard(A.kind == "attempts", B.kind == "kits", len(req["salts"]) == len(S), all(len(x) == 64 for x in req["salts"]), len(G) <= 64, len(X) <= 64)
        hard(all(0 <= g < len(A.items) for g in G), all(0 <= x < len(B.items) for x in X), all(0 <= g < len(G) and 0 <= x < len(X) for g, x in req["pairs"]))
        s.need(batch_kid=A.kid == B.kid == K.kid, batch_part=(A.L, A.k) == (B.L, B.k) == (req["L"], req["k"]), size_of_S=p.set(S), distinct_items=rising(G) and rising(X),
               some_items=G and X, distinct_pairs=rising(req["pairs"]), once=not (set(G) & A.handed or set(X) & B.handed))
        hard(all(A.items[g] for g in G), all(B.items[x] for x in X))      # still held
        hid, makers = name_of(req) if s.keeps("hid") or hid is None else hid, None if s.keeps("helper makers") else makers
        s.sized(p, req, hid, makers=makers)
        to, by = ({n: s.pair(K, req["runs"], K.me, p.line(role, n)) for n in who} for role, who in (("signer", S), ("helper", req["L"])))
        A.handed |= set(G); B.handed |= set(X)
        s.mine.add(hid)
        r = lambda j, kind, wire: p.r(s.net, to[j], K.kid, hid, a, j, kind, wire)
        rows = {(k, x): p.total(p.shape(k)[0], [s.point(K, req, A, B, k, x)] + [r(j, k, x) for j in S], [1] + [-1] * len(S)) for k, x in p.rows(req) if a in p.senders(req, hid, k)}
        digits, ys, cols, V, rw = {}, {}, -(-1280 // p.lanes), p.widths(req), p.panel(req)[2]
        for g in range(len(G)):
            for slot in range(req["k"]):
                (R1, R2), y = makers or p.makers(req, g, slot), [np.zeros(1280, I), 0]
                if a not in R2: continue
                for part, (R, k, n) in enumerate(((R1, CON.k1, 1280), (R2, CON.k2, 1536))):
                    if a in R:
                        px = A.items[G[g]]["px"][cols * part:cols * part + cols + 999 * part]
                        c = scale(np.tile(p.wt(R, req["k"])[slot, R.index(a), :, 0] * U(k), (len(px), 1)), px, p.R.taps) @ p.R.OUT & U(2 ** 17 - 1)
                        y[part] = np.rint(q * c.ravel()[:n].astype(I) / 2 ** 17 + s.net.rng.normal(0, V[part] ** .5, n)).astype(I)
                pad = sum((1 if a < l else -1) * qstream(by[l], ("commit", hid, g, slot), 1536) for l in R2 if l != a) * s.has("pads R2")
                digits[g, slot] = ((y[1] + (K.pub.A.times(y[0]) if a in R1 else 0) + pad) % q << rw) // q
                s.net.noise[hid, g, slot, a] = y      # for the judge of a play, and for cheaters on their own noise
                if a in R1: ys[g, slot] = (y[0] - sum(r(j, "y", (g, slot)) for j in S)) % q
        if s.cut:      # the process ends after the send and before the erasure
            s.cut = False
            s.restart()
        elif s.keeps("erasure"):      # it reaches the kept copy too
            for b, named in ((A, G), (B, X), (s.disk.stock[req["att"]], G), (s.disk.stock[req["kit"]], X)):
                b.items = [None if i in named else x for i, x in enumerate(b.items)]
        return dict(rows=rows, digits=digits, ys=ys, macs={j: hand_mac(s.net, to[j], hid, a, j) for j in S if p.line("signer", j) != K.me})

    @step("req", "w", "mac", "hid?", "senders?", "makers?")
    def take(s, req, w, mac, hid=None, senders=None, makers=None):
        s.need(salt_once=s.salt)
        hard(sorted(req) == sorted(FIELDS), s.salt, len(req["salts"]) == len(req["S"]))
        K, S, L, salt = s.salt.K, req["S"], req["L"], s.salt
        s.need(salt_key=K.kid == req["kid"])
        K = K if K.kid == req["kid"] else s.keys[req["kid"]]
        p, j = K.p, K.me[1]
        hard(j in S)
        s.need(newest_salt=salt.salt in req["salts"], salt_place=req["salts"][S.index(j)] == salt.salt or salt.salt not in req["salts"], take_S=p.set(S), take_part=p.part(L, req["k"]))
        hid, senders, makers = name_of(req) if s.keeps("hid") or hid is None else hid, None if s.keeps("senders") else senders, None if s.keeps("makers") else makers
        s.sized(p, req, hid, senders, makers)
        items = [(g, t) for g in range(len(req["groups"])) for t in range(req["k"])]
        hard(sorted(w) == items)
        s.need(own_hand=not p.inside or j not in L or hid in s.mine, form_of_w=all(x.shape == (1536,) and 0 <= x.min() and x.max() < 2 ** 14 for x in w.values()))
        lines = {p.line("helper", a) for a in L} | {p.line("signer", l) for l in S}
        keys, kept = {x: s.pair(K, req["runs"], K.me, x) for x in lines}, s.keeps("choice kept") or s.corrupt
        s.salt = s.disk.salt = None if s.keeps("salt once") else salt      # it reaches the kept copy too
        s.need(macs=lambda: (xor([hand_mac(s.net, keys[p.line("helper", a)], hid, a, j) for a in L if p.line("helper", a) != K.me]) == mac).all())
        key = keys.get if kept else lambda x: s.pair(K, req["runs"], K.me, x)
        o = Pool(p, req, hid, lambda a, kind, wire: p.r(s.net, key(p.line("helper", a)), K.kid, hid, a, j, kind, wire), senders, makers, kept)
        o.K, o.key, o.w, o.d = K, key, w, {x: H(hid, x, w[x]) for x in items}
        o.mark = dict.fromkeys([("a",) + x for x in items] + [("k", x, t) for x in range(len(req["wires"])) for t in range(req["k"])] + [("c", i) for i in range(salt.coins)], "free")
        s.pools[hid] = o
        return True

    # ---- Table C
    def pad(s, st, d, step_, use, i, ring, n):
        p = st.o.p
        out = [p.pad(s.net, st.o.key(p.line("signer", l)), st.o.K.kid, l, st.j, d, step_, use, i, ring, n) for l in st.S if l != st.j]
        if not out: return np.zeros((n, p.w, 2), U) if ring == "n" else np.zeros((n, p.nK if ring == "K" else 32), B8)
        return p.total("n" if ring == "n" else "K", out, [1 if st.j < l else -1 for l in st.S if l != st.j])

    def key(s, st, use, d, i):
        K, p = st.o.K, st.o.p
        label = K.own, "key", use, K.kid, d, i * (use == "xi" or s.has("key position")), st.j, K.name if p.form == "R" else 0
        return cut(raw(16 * p.w, *label).view(U).reshape(p.w, 2), p.more + 1) if use == "xi" else raw(p.nK, *label) & B8(2 ** p.w - 1)

    @step("hid", "msg", "coin", "root", "pos", "mu?", "bare?")
    def start(s, hid, msg, coin, root, pos, mu=None, bare=False):
        """List. Under (R) the field root holds all commitments."""
        o = s.pools.get(hid)
        hard(o)
        K, p, S = o.K, o.p, o.req["S"]
        j, ok = K.me[1], [x for x in s.ok if x[2] == msg]
        s.need(approval=ok)
        for rule, at, mine in (("approved key", slice(0, 1), (s.tag(K),)), ("approved S", slice(1, 2), (S,)), ("approved list", slice(3, 5), (hid, coin))):
            ok = [x for x in ok if x[at] == mine or not s.keeps(rule)]
            s.need(**{rule: ok or not s.keeps("approval")})
        items = [("a",) + x[:2] for x in pos] + [("k",) + x[2:] for x in pos] + [("c", coin)]
        free, seed = lambda kind: all(o.mark[x] == "free" for x in items if x[0] == kind), s.seed(K, o.req["salts"][S.index(j)], coin)
        hard(1 <= len(pos) <= 16, all(x in o.mark for x in items), len(root) == p.T and all(len(x) == 64 for x in root) if p.form == "R" else len(root) == 64)
        s.need(length=p.chain or len(pos) == 1, distinct_positions=len(set(items)) == len(items), attempt_free=free("a"), kit_free=free("k"), coin_free=free("c"),
               slot=all(x[1] == x[3] and (x[0], x[2]) in o.req["pairs"] for x in pos))
        hard(s.corrupt or all(o.mark[x] != "spent" or x[0] == "c" and (hid, coin) in s.lists for x in items))      # a spent item is erased, but an open list keeps its coin
        if p.form == "R":
            s.need(own_commitment=root[S.index(j)] == commit(K.kid, j, o.req["salts"][S.index(j)], coin, seed))
        o.mark.update({x: "spent" if x[0] == "c" else "listed" for x in items})
        mu = message_representative(K.pub.pk, msg) if s.keeps("mu") or mu is None else mu
        d1 = first_digest(s.net, K.kid, hid, mu, coin, root, [(o.d[x[:2]], x[2:]) for x in pos])
        st = s.lists[hid, coin] = Box(o=o, j=j, S=S, pos=pos, mu=mu, i=coin, root=root, d1=d1, seed=seed, gone=False, told=False, masked=[], open=[], at=0, picks={}, body={}, d=None)
        s.sent += 64 + 32 * (1 if p.form == "plain" else p.T)
        if p.form == "plain":
            return seed
        x = np.array([np.frombuffer(seed if l == j else bytes(32), B8) for l in S])
        return x ^ s.pad(st, d1, 1, "seed", 0, "b", p.T) if s.has("seed pads") and (s.keeps("named form") or not bare) else x

    def on(s, name, work):
        """A later step. A refusal closes the list."""
        st = s.lists.get(name)
        hard(st)
        try:
            return work(st)
        except Refused:
            s.end(st)
            raise

    def held(s, st, at): hard(s.corrupt or all(st.o.mark[y] != "spent" for i in at for y in (("a",) + st.pos[i][:2], ("k",) + st.pos[i][2:])))

    def end(s, st, free=()):
        if not st.gone:
            st.gone = True
            for x in st.pos:
                for y in (("a",) + x[:2], ("k",) + x[2:]):
                    st.o.mark[y] = "free" if x in free and st.o.mark[y] == "listed" else "spent"
        if s.keeps("closed ends"):
            s.lists.pop((st.o.hid, st.i), None)

    @later("name", "seeds", "root?")
    def seeds(s, name, seeds, root=None):
        def work(st):
            o, at, x = st.o, st.S.index(st.j), list(seeds)
            s.need(coin_once=not st.told, seed_count=len(x) == o.p.T)
            hard(len(x) >= o.p.T, all(len(e) == 32 for e in x))
            st.told = True
            own = x[:at] + [st.seed] + x[at + 1:] if s.keeps("own seed") else x
            if o.p.form != "plain": s.need(own_string=x[at] == st.seed)      # d and y+ read the strings that came
            else: x = own
            cms = [commit(o.K.kid, l, salt, st.i, e) for l, salt, e in zip(st.S, o.req["salts"], own)]
            if o.p.form == "R": s.need(each_commitment=all(a == b for l, a, b in zip(st.S, cms, st.root) if l != st.j))
            else: s.need(root=root_of(o.hid, st.i, cms) == (st.root if s.keeps("root first") or root is None else root))
            st.seeds, st.d = x, H("coin", st.d1, x)
            st.ch = H("chain", st.d, st.j)
            return True
        return s.on(name, work)

    @later("name", "W", "e", "n", "early", "order?", "back?")
    def go(s, name, W, e, n, early, order=None, back=None):
        """One message: Answer, with responses if they are asked for early, Open and Mask."""
        def work(st):
            o, p, j, out = st.o, st.o.p, st.j, dict(ring=None, bodies={}, z={}, e={}, W={})
            s.need(root_passed=st.d)
            if not st.d:
                st.seeds, st.d = [], H("coin", st.d1, [])
                st.ch = H("chain", st.d, j)
            s.need(in_order=back is None, whole=order is None and sorted(e) == st.open, something=W or e or n)
            st.masked = st.masked if back is None else back
            now = st.open if order is None else order
            hard(sorted(W) == st.masked, set(now) <= set(st.open) & set(e), 0 <= n <= len(st.pos) - st.at)
            s.need(form_of_replies=all(p.whole(x, "n") for x in W.values()) and all(p.whole(x, "n") and p.whole(y, "K") for x, y in e.values()))
            new = list(range(st.at, st.at + n))
            s.held(st, new + st.masked + now)
            st.picks.update({i: picked(o.K.pub, st.mu, o.w[st.pos[i][:2]], shift(p, o.K.kid, o.req, st.i, st.seeds, st.d1, i, s.odd)) for i in new})
            hard(all(st.picks[i] for i in new))
            st.d = later_digest(s.net, st.d, W, e, now, n, [st.picks[i] for i in new])
            if now:
                t, xi = o.ring_terms([st.pos[i] for i in now], [e[i][0] for i in now]), s.key(st, "xi", st.d, now[0])
                t[st.S.index(j)] = add(t[st.S.index(j)], limbs(ints(xi) << 63))
                top = limbs((ints(s.pad(st, st.d, 4, "xi", now[0], "n", p.T)) << 63 - p.g) % 2 ** p.n)      # the pad lies on the digits that are sent
                s.full = cut(add(t, top), p.n)
                out["ring"] = limbs(p.tops(s.full))
                st.ch = moved(s.net, st.ch, st.d, xi, bool(st.body))
                s.sent += -(-p.T * p.w * (p.more + 1 + p.g) // 8)
            for i in now:
                part, ks = [], {b: s.key(st, "sigma" + b, st.d, i) for b in "01"}
                for b in "01"[not p.chain:]:
                    t = o.k_terms(st.pos[i], e[i][1], b) ^ s.pad(st, st.d, 4, "sigma" + b, i, "K", p.T)
                    t[st.S.index(j)] ^= ks[b]
                    part.append(t.ravel())
                body = np.r_[np.concatenate(part), raw(16, "tell", st.d, i, j, ks["1"])]
                out["bodies"][i], st.body[i] = body ^ raw(len(body), "body", st.d, i, j, st.ch), (st.d, ks["1"])
                st.ch = H("next", st.ch, ks["0"]) if p.chain and s.has("reject key") else st.ch
                s.sent += 16 - (-(len(body) - 16) * p.w // 8)
            out["z"] = {i: s.locked(st, i) for i in now if early}
            for i in st.masked:
                x, y = o.opened(st.pos[i], st.picks[i], W[i])
                out["e"][i] = cut(add(x, s.pad(st, st.d, 3, "e", i, "n", 1)[0]), p.n), y ^ s.pad(st, st.d, 3, "e2", i, "K", 1)[0]
                s.sent += (p.n + p.nK) * p.w // 8
            for i in new:
                if s.keeps("masked"): o.mark[("k",) + st.pos[i][2:]] = "masked"
                out["W"][i] = cut(add(o.number(st.pos[i], st.picks[i], False), s.pad(st, st.d, 2, "W", i, "n", 1)[0]), p.n)
                s.sent += p.n * p.w // 8
            st.open, st.masked, st.at = sorted(set(st.open) - set(now) | set(st.masked)), new, st.at + n
            return out
        return s.on(name, work)

    @later("name", "i")
    def respond(s, name, i):
        def work(st):
            s.need(after_body=i in st.body)
            hard(i in st.picks)
            s.held(st, [i])
            return s.locked(st, i)
        return s.on(name, work)

    def locked(s, st, i):
        (d, k), o = st.body.get(i) or (st.d, s.key(st, "sigma1", st.d, i)), st.o
        z = times_q(st.picks[i][3], o.share("s1", 0, 0)) + sum(o.source(a, "y", st.pos[i][:2]) for a in o.makers(*st.pos[i][:2])[0])
        s.sent += 3680
        return (z + qstream(k.tobytes(), ("lock", d, i, st.j), 1280) * s.has("lock")) % q

    @later("name", "i", "key")
    def show(s, name, i, key):
        def work(st):
            hard(st.o.p.chain)
            s.need(showing=i in st.body and (st.body[i][1] == key).all())
            s.end(st, st.pos[i + 1:] + st.pos[:i] * (not s.keeps("later only")))
        return s.on(name, work)

    @later("name")
    def close(s, name): return s.on(name, s.end)


layer = lambda run, u, v, kid, k: H("layer", "few signers", run, sorted((u, v)), kid, k, size=32)
key_mac = lambda net, k, rho, t, p, a, j: raw(32, k, "key", rho, t, p.hash if has(net, "record profile") else 0, ("holder", a), ("signer", j))
hand_mac = lambda net, k, hid, a, j: raw(32, k, "handed", hid, *((("helper", a), ("signer", j)) if has(net, "mac ends") else sorted((a, j))))
first_digest = lambda net, kid, hid, mu, i, root, named: H("list", kid, hid, mu, i, repr(root) if has(net, "root in d1") else 0, len(named), named)
later_digest = lambda net, d, W, e, now, n, picks: H(d, [(i, W[i].tobytes()) for i in sorted(W)], [(i, e[i][0].tobytes(), e[i][1].tobytes()) for i in now], n, [x[2] + x[0].tobytes() for x in picks] if has(net, "challenge") else [])
shift = lambda p, kid, req, coin, seeds, d1, i, odd=False: H("shift", list(seeds), d1, i, (kid, req["S"], req["salts"], coin) if p.form == "R" else 0, odd)
moved = lambda net, ch, d, xi, again: H("step", ch, d, xi) if has(net, "ring key") and (has(net, "each step") or not again) else ch


class Stop(Exception):
    """An honest party has refused, and the play cannot go on."""


def must(x):
    if x is None or x is False:
        raise Stop
    return x


class Stage(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.seed, n.noise = seed, {}


class World:
    """Parties, ideal runs, key generation and batches on values, and a coordinator with hooks for its moves."""

    def __init__(s, net, N, f, T, w, panels, outside=0, cheats=(), bad=(), signers=None, twins=False, key=0, **more):
        s.net, s.rng, s.batches, s.secret, s.pairs = net, net.rng, {}, {}, {}
        s.hold = [Node(net, ("holder", a), a in cheats) for a in range(N)]
        s.sign = s.hold if twins or not outside else signers or [Node(net, ("signer", j), j in bad) for j in range(outside)]
        s.fields = dict(dict(more={5: 64, 8: 40}[w], chain=True, form="plain", cap=2 ** 60, turns=False, short=None), **more, f=f, T=T, w=w, panels=panels,
                        holders=tuple(x.ek for x in s.hold), signers=tuple(x.ek for x in s.sign) if outside else None)
        s.p, s.all = prof(s.fields), list({id(x): x for x in s.hold + s.sign}.values())
        [must(x.profile(fields=s.fields)) for x in s.all]
        s.lines = [("holder", a, x.ek) for a, x in enumerate(s.hold)] + [("signer", j, x.ek) for j, x in enumerate(s.sign)] * bool(outside)
        s.runs, s.lasting = (s.run(s.lines),), s.rand((), s.p.n)
        s.kid = s.keygen(key or 1 + net.seed % 3)

    def rand(s, shape, n): return cut(s.rng.integers(0, 2 ** 64 - 1, shape + (s.p.w, 2), dtype=U, endpoint=True), n)
    def krand(s, shape): return s.rng.integers(0, 2 ** s.p.w, shape + (s.p.nK,)).astype(B8)

    def run(s, lines, admit=True):
        """An ideal run. Each party on a line stores the keys of its pairs."""
        name, root = s.rng.bytes(32), s.rng.bytes(32)
        s.pairs[name] = lambda i, l: H(root, min(i, l), max(i, l), size=32)
        for x in s.all:
            x.runs[name] = Box(lines=lines, k={(i, l): s.pairs[name](i, l) for i, y in enumerate(lines) if y[2] == x.ek for l in range(len(lines)) if l != i})
            if admit:
                [x.admit(name, K.name) for K in x.keys.values() if K.p is s.p]
        return name

    def ahead(s, runs=None, who=None, profile=None): [x.admit(r, profile or s.p.hash) for x in who or s.all for r in runs or s.runs]

    def keygen(s, seed, kid=None, records=True):
        K, f, kid = keys(seed), s.p.f, kid or s.rng.bytes(64)
        s.secret[kid] = K
        s.ahead()
        pts = qweights([0] + list(range(1, f + 1)), range(1, s.p.N + 1)) @ np.r_[K.s[None, :1280] % q, s.rng.integers(0, q, (f, 1280))] % q
        [x.store(kid, kid, s.p, s.runs, K.pk[:32], K.t, ("holder", a), pts[a]) for a, x in enumerate(s.hold)]
        s.names = getattr(s, "names", {})
        for j, x in enumerate(s.sign):
            s.names[kid, j] = kid if s.p.inside or x in s.hold else must(s.record(j, kid)) if records else None
        return kid

    def record(s, j, kid, K=None, who=None, profile=None, **told):
        K, who = K or s.secret[kid], range(s.p.N) if who is None else who
        macs = [must(s.hold[a].vouch(kid=kid, signer=j, runs=s.runs, rho=K.pk[:32], t=K.t)) for a in who]
        return s.sign[j].record(profile=profile or s.p.hash, kid=kid, rho=K.pk[:32], t=K.t, runs=s.runs, mac=xor(macs), **told)

    # ---- batches on values
    def dealer(s, L, k):
        p = s.p
        return memo(("deal", p.w, p.top, tuple(L), k, p.f), lambda: wweights(p.W.at(list(range(k)) + [p.top + a for a in L[:p.f]]), p.W.at([p.top + a for a in L]), p.W.taps))

    def deal(s, b, v, n): return cut(wapply(s.dealer(b.L, b.k), np.r_[v, s.rand((s.p.f, v.shape[1]), n)], s.p.W.taps), n)
    def kdeal(s, b, v): return kapply(s.p.W.byte(s.dealer(b.L, b.k)), np.r_[v.reshape(b.k, -1), s.rng.integers(0, 2 ** s.p.w, (s.p.f, v[0].size)).astype(B8)], s.p.W.tab).reshape((len(b.L),) + v.shape[1:])
    def lane(s, x): return np.pad(x, (0, -len(x) % s.p.lanes)).reshape(-1, s.p.lanes).astype(U) @ s.p.R.IN
    def wide(s, v, m, n): return cut(s.p.W.embed((np.pad(v, (0, -len(v) % s.p.w)).astype(object) % 2 ** m + (ints(s.rand((-(-len(v) // s.p.w),), n - m)).ravel() << m)).reshape(-1, s.p.w)), n)

    def batch(s, kid, L, k, kind, n):
        b = Box(kid=kid or s.kid, L=list(L), k=k, rid=s.rng.bytes(64), dig=s.rng.bytes(64), items=[Box() for _ in range(n)], G=None)
        [must(s.hold[a].join(kid=b.kid, runs=s.runs, L=b.L, k=k, kind=kind, count=n, rid=b.rid)) for a in L]
        s.batches[b.dig] = b
        return b

    def give(s, b, fits=True):
        for i, a in enumerate(b.L):
            s.hold[a].passed(b.rid, b.dig, [{n: v[i].copy() for n, v in x.p.items()} for x in b.items], None if b.G is None else b.G[i].copy(), fits)
        return b

    def attempts(s, L, k, n, kid=None):
        b, p = s.batch(kid, L, k, "attempts", n), s.p
        for g in b.items:
            g.x = [CON.nonce(s.rng) for _ in range(k)]
            x = np.r_[np.array([np.r_[s.lane(x[:1280] % 2 ** 17), s.lane(2 * x[1280:] % 2 ** 17)] for x in g.x]), s.rng.integers(0, 2 ** 17, (p.f, -(-1280 // p.lanes) - (-1536 // p.lanes), p.w), dtype=U)]
            g.u = [s.secret[b.kid].u(x) for x in g.x]
            g.p = dict(px=apply(np.ascontiguousarray(s.dealer(b.L, k)[..., 0]), x, p.R.taps) & U(2 ** 17 - 1), U=s.deal(b, np.array([s.wide(u, 17, p.n1) for u in g.u]), p.n1))
        return s.give(b)

    def kits(s, L, k, kinds, kid=None, bend=None):
        """kinds[i][slot]: 'p' or 'r' for a coin that makes a pass or a refusal all but sure, or '.'. bend moves points before the test of form."""
        b, p, net = s.batch(kid, L, k, "kits", len(kinds)), s.p, s.net
        b.Gv = s.wide(s.secret[b.kid].gam, 64, p.n)
        b.G = s.deal(b, np.array([b.Gv] * k), p.n)
        for x, row in zip(b.items, kinds):
            E = [next(e for e in map(int, coins(s.rng, 4000)) if c == "." or (e >> 15 >= 75 if c == "p" else 16 <= e >> 15 <= 28)) for c in row]
            o = [int.from_bytes(s.rng.bytes(8), "little") for _ in row]
            x.rho = [(a - (int(s.rng.integers(2 ** 20)) << 22) - (e % 2 ** 15 << 42)) % 2 ** 64 for a, e in zip(o, E)]
            x.b = np.array([verdicts(a, e >> 15) for a, e in zip(o, E)], B8)
            x.rv = np.array([s.wide(np.array([r] + list(ints(s.rand((), 64))[1:]), object), 64, p.n) for r in x.rho])
            x.lv = s.rand((k, 1), p.n) if has(net, "fresh key") else np.array([s.lasting[None]] * k)
            x.av, x.bv = s.rand((k, 1), p.n) * U(has(net, "screen")), s.rand((k, p.T), p.n)
            x.bv = x.bv if has(net, "ring factors") else x.bv[:, [0] * p.T]
            x.l2, x.a2, x.f0, x.f1 = s.krand((k, 1)), s.krand((k, 1)) * B8(has(net, "field screen")), s.krand((k, p.T)), s.krand((k, p.T))
            x.f1 = x.f1 if has(net, "field factors") else x.f1[:, [0] * p.T]
            x.f1 = x.f1 if has(net, "two factors") else x.f0
            x.p = {n: s.deal(b, v, p.n) for n, v in (("rho", x.rv), ("lam", x.lv), ("a", x.av), ("beta", x.bv))}
            x.p.update({n: s.kdeal(b, v) for n, v in (("l2", x.l2), ("a2", x.a2), ("b0", x.f0), ("b1", x.f1), ("b", x.b))})
        return s.give(b, bend(s, b) if bend else True)

    def fits(s, b, wires):
        """The test of form on wide wires, by twelve random sums under blinds."""
        p, d = s.p, s.p.f + b.k - 1
        wt = wweights(p.W.at([p.top + a for a in b.L[:d + 1]]), p.W.at([p.top + a for a in b.L[d + 1:]]), p.W.taps)
        for _ in range(12):
            y = add(s.deal(b, s.rand((b.k, 1), p.n), p.n), *(p.W.by(s.rand((), p.n), x[:, i:i + 1]) for x in wires for i in range(x.shape[1])))
            if cut(sub(wapply(wt, y[:d + 1], p.W.taps), y[d + 1:]), p.n if has(s.net, "wide form") else 64).any(): return False
        return True

    # ---- the hand-off at the coordinator
    def request(s, S, A, B, groups, wires, pairs=None, kid=None, coins=8, runs=None, salted=None, **more):
        kid = kid or s.kid
        got = [must(s.sign[j].salts(key=(salted or s.names)[kid, j], coins=coins)) if (kid, j) in s.names else (bytes(64), []) for j in S]
        req = dict(kid=kid, runs=runs or s.runs, S=tuple(S), salts=[x[0] for x in got], L=A.L, k=A.k, att=A.dig, kit=B.dig, groups=list(groups), wires=list(wires),
                   pairs=[(g, x) for g in range(len(groups)) for x in range(len(wires))] if pairs is None else pairs)
        req.update(more)
        return Box(req=req, hid=name_of(req), cms=[x[1] for x in got], coin=0, told={}, S=tuple(S), kid=kid, out={}, rows={}, w={}, e={})

    def turned(s, turn, *a, **more): return next(D for D in iter(lambda: s.request(*a, **more), 0) if D.hid[0] % len(D.req["L"]) == turn)

    def hand(s, D, who=None, **told):
        """Rows, digits and MACs from these helpers. Gives False at a refusal."""
        p = s.p
        D.out = {a: s.hold[a].hand(req=D.req, **told) for a in (D.req["L"] if who is None else who)}
        if None in D.out.values(): return False
        for a, m in D.out.items():
            for key, x in m["rows"].items(): D.rows.setdefault(key, {})[a] = x
        D.o, (_, T2, rw) = Pool(p, D.req, D.hid, lambda a, kind, wire: D.rows[kind, wire][a]), p.panel(D.req)
        for key in [(g, t) for g in range(len(D.req["groups"])) for t in range(D.req["k"])]:
            J = sum(m["digits"][key] for m in D.out.values() if key in m["digits"]) + np.zeros(1536, I)
            D.w[key], D.e[key] = rd((q * (2 * (J % 2 ** rw) + T2) + 2 ** rw >> rw + 1) % q), sum(m["ys"][key] for m in D.out.values() if key in m["ys"]) % q
        D.mac = lambda j: xor([m["macs"][j] for m in D.out.values() if j in m["macs"]])
        return True

    def take(s, D, who=None): return all([s.sign[j].take(req=D.req, w=D.w, mac=D.mac(j), **D.told) for j in (D.S if who is None else who)])

    def pool(s, *a, **more):
        D = s.request(*a, **more)
        must(s.hand(D) and s.take(D))
        return D

    # ---- the judge of a play
    def truth(s, D, pos, c): return centre(sum(y[0] for key, y in s.net.noise.items() if key[:3] == (D.hid,) + pos[:2]) + times(c, s.secret[D.kid].s[:1280]), q)

    def exact(s, log, i):
        """T'(c) on the key of the list, the mask and the true verdict at a position."""
        (g, t, x, t2), c, K, req = log.pos[i], log.picks[i], s.secret[log.D.kid], log.D.req
        kit, T_ = s.batches[req["kit"]].items[req["wires"][x]], (2 ** 47 * int(c[3] @ K.u(s.batches[req["att"]].items[req["groups"][g]].x[t])) + G64 * int(c[4] @ K.gam)) % 2 ** 64
        return T_, kit.b[t2][first((T_ + kit.rho[t2]) % 2 ** 64)], kit.rho[t2]


class Play:
    """One list, as the coordinator runs it. adv holds hooks that change what it tells."""

    def __init__(y, s, D, msg, pos, adv=None, approve=True, **told):
        y.s, y.D, y.msg, y.pos, y.adv, y.i, y.pub = s, D, msg, pos, adv or {}, D.coin, s.secret[D.kid]      # only the public part of this key is read here
        y.sig, y.z, y.raw, y.W, y.Ws, y.e, y.es, y.b, y.picks, y.rounds, y.at, y.claim, y.keys = None, {}, {}, {}, {}, {}, {}, {}, {}, 1, 0, None, {}
        D.coin += 1
        p, y.name, y.who = s.p, (D.hid, y.i), {j: s.sign[j] for j in D.S}
        y.mu = told.get("mu") or message_representative(y.pub.pk, msg)
        cms = [x[y.i] for x in D.cms]
        y.root = y.do("root", cms if p.form == "R" else root_of(D.hid, y.i, cms))
        y.d1 = y.first(y.root)
        for j, x in y.who.items():
            if approve and D.hid in x.pools:
                x.approve(x.tag(x.pools[D.hid].K), D.S, msg, D.hid, y.i)      # the caller reads the name of its own key
        y.sent = {j: x.start(hid=D.hid, msg=msg, coin=y.i, root=y.root, pos=pos, **told) for j, x in y.who.items()}
        y.live = all(x is not None for x in y.sent.values())

    def do(y, name, v, *more): return y.adv[name](v, y, *more) if name in y.adv else v
    def first(y, root): return first_digest(y.s.net, y.D.kid, y.D.hid, y.mu, y.i, root, [(H(y.D.hid, x[:2], y.D.w[x[:2]]), x[2:]) for x in y.pos])
    def pick(y, seeds, d1, i): return picked(y.pub, y.mu, y.D.w[y.pos[i][:2]], shift(y.s.p, y.D.kid, y.D.req, y.i, seeds, d1, i))
    def own(y, l, use, i): return y.who[l].key(y.who[l].lists[y.name], use, y.d, i)      # a key of a cheater

    def coin(y):
        must(y.live)
        shown = list(y.sent.values()) if y.s.p.form == "plain" else [x.tobytes() for x in xor(list(y.sent.values()))]
        y.seeds, more = y.do("seeds", (shown, {}))
        y.live = y.seeds == [] or all([x.seeds(name=y.name, seeds=y.seeds, **more) for x in y.who.values()])
        y.d = H("coin", y.d1, y.seeds)
        y.ch = {j: H("chain", y.d, j) for j in y.who}

    def round(y, Ws, es, n, early=True, **more):
        """One message from each signer. Gives the replies for the next one, or None at a refusal."""
        s, p, D, S = y.s, y.s.p, y.D, y.D.S
        out, y.rounds = {j: x.go(name=y.name, W=Ws, e=es, n=n, early=early, **more) for j, x in y.who.items()}, y.rounds + 1
        if None in out.values(): return None
        now, new = list(out[S[0]]["bodies"]), list(out[S[0]]["W"])
        y.picks.update({i: y.pick(y.seeds, y.d1, i) for i in new})
        y.d, y.out = later_digest(s.net, y.d, Ws, es, now, n, [y.picks[i] for i in new]), out
        if now:
            y.part = D.o.ring_terms([y.pos[i] for i in now], [es[i][0] for i in now])
            x = sum(ints(m["ring"]) for m in out.values()) + p.tops(y.part)
            y.now, y.before = now, dict(y.ch)
            xi = y.do("xi", dict(zip(S, limbs(-(-(x % 2 ** (p.more + 1 + p.g)) >> p.g) % 2 ** (p.more + 1)))))
            y.ch = {j: moved(s.net, y.ch[j], y.d, xi[j], bool(y.b)) for j in S}
        for i in now:
            body = {j: out[j]["bodies"][i] ^ raw(len(out[j]["bodies"][i]), "body", y.d, i, j, y.ch[j]) for j in S}
            sums = xor([x[:-16] for x in body.values()]).reshape(-1, p.T, p.nK) ^ np.array([D.o.k_terms(y.pos[i], es[i][1], b) for b in "01"[not p.chain:]])
            sums = y.do("sums", sums & B8(2 ** p.w - 1), i)
            y.b[i] = all((raw(16, "tell", y.d, i, j, sums[-1][r]) == body[j][-16:]).all() for r, j in enumerate(S))
            if early or y.b[i]:
                y.rounds += not early
                z = [(out[j]["z"][i] if early else y.who[j].respond(name=y.name, i=i)) - qstream(sums[-1][r].tobytes(), ("lock", y.d, i, j), 1280) * has(s.net, "lock") for r, j in enumerate(S)]
                y.raw[i] = z = centre((sum(z) + times_q(y.picks[i][3], D.o.share("s1", 0, 0)) + D.e[y.pos[i][:2]]) % q, q)
                if (z == s.truth(D, y.pos[i], y.picks[i][3])).all():
                    y.z[i] = z, y.picks[i][3]
                    y.sig = y.sig or y.pub.finish(y.adv.get("on", y.msg), z + y.picks[i][0], y.picks[i][1].ravel(), *y.picks[i][2:4])
            if y.b[i] and not y.claim: y.claim = y.do("claim", i), sums[-1]
            y.ch = {j: H("next", y.ch[j], sums[0][r]) if p.chain and has(s.net, "reject key") else y.ch[j] for r, j in enumerate(S)}
            if y.claim and "go on" not in y.adv: break
        es = {i: x for i, x in es.items() if i not in now}
        for i in out[S[0]]["e"]:
            part = D.o.opened(y.pos[i], y.picks[i], Ws[i])
            y.e[i] = p.total("n", [m["e"][i][0] for m in out.values()] + [part[0]]), xor([m["e"][i][1] for m in out.values()] + [part[1]])
            y.es[i] = es[i] = y.do("e", y.e[i], i)
        Ws = {}
        for i in new:
            y.W[i] = p.total("n", [m["W"][i] for m in out.values()] + [D.o.number(y.pos[i], y.picks[i], False)])
            y.Ws[i] = Ws[i] = y.do("W", y.W[i], i)
        y.at += n
        return Ws, es

    def run(y, per=1, pipe=False, early=True, end=True):
        if y.live and not hasattr(y, "d"): y.coin()
        Ws, es = {}, {}
        while y.live and (not y.claim or "go on" in y.adv):
            if "recoin" in y.adv and y.claim and not (Ws or es) and y.at == 1:      # the reply to List comes again after a pass
                y.coin()
            n, order = min(per, len(y.pos) - y.at) * (pipe or not (Ws or es)), y.do("order", None, es)
            if not (Ws or es or n): break
            got = y.round(Ws, es, n, early, **({} if order is None else dict(order=order)))
            if got is None: break
            Ws, es = got
        for r, x in enumerate(y.who.values() if end else ()):
            if y.claim and y.s.p.chain: x.show(name=y.name, i=y.claim[0], key=y.claim[1][r])
            else: x.close(name=y.name)
        return y


def play(s, D, msg, pos, adv=None, approve=True, mu=None, **how): return Play(s, D, msg, pos, adv, approve, **(dict(mu=mu) if mu else {})).run(**how)
