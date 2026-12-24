"""Values and parties for four_release_inputs.py (proofs/stateless-four.md, Tables A to C). Each request to a party carries the whole session."""
from _stateless_helpers import *

CTX, PAIRS = b"beacon", tuple(combinations(FOUR, 2))
OPTIONS = {1: ("narrow", "values"), 2: ("narrow", "values"), 3: ("wide", "values"), 4: ("narrow", "seeds")}      # what a version names
NAMED = {("part", "mu"): "part mu", ("part", "item"): "part item", ("sigma", "mu"): "seed mu", ("sigma", "kd"): "seed kd", ("mseed", "a"): "mask seed attempt",
         ("vote", "kind"): "vote kind", ("vote", "ver"): "vote version", ("vote", "kd"): "vote kd", ("vote", "mu"): "vote mu", ("cert", "kind"): "cert kind", ("cert", "chain"): "cert chain", ("cert", "r"): "cert round"}


class Place(World):
    def lab(n, name, **f): return ("signed" if name in ("vote", "cert") else name, [(k, v) for k, v in f.items() if (name, k) not in NAMED or n.has(NAMED[name, k])])


def formed(ctx, body, first=0): return bytes([first, len(ctx)]) + ctx + body
def round_of(r, ctx=CTX): return formed(ctx, r.to_bytes(8, "little"))
def hashed(r): return formed(CTX, bytes.fromhex("0609608648016503040201") + hashlib.sha256(r.to_bytes(8, "little")).digest(), 1)      # the prehashed form of FIPS 204, with SHA-256
def context(M): return M[2:2 + M[1]]
def text(x): return repr(x).encode()
def whole_numbers(*xs): return all(type(x) is int for x in xs)


def fields(msg, *names):
    if not isinstance(msg, dict) or not {f for f in names if f[-1] != "?"} <= msg.keys() <= {f.rstrip("?") for f in names}:
        raise Refused("fields")
    return msg


class Public:
    """What anyone forms from the public key."""

    def __init__(c, z, rho, t):
        c.z, c.A, c.t = z, matrix(z, rho), t
        c.t1, c.t0 = FI.power2round(t)
        c.pk = FI.pk_encode(rho, c.t1)
        c.tr, c.slots = hashlib.shake_256(c.pk).digest(64), 55 if z is FULL else 4
        c.size = 48 + z.hi * 20 // 8 + c.slots + z.k

    def mu(c, M): return hashlib.shake_256(c.tr + M).digest(64)
    def low_part(c, ct, z): return (c.A @ (z % Q) - times(ball(c.z, ct), (c.t1 << 13) % Q)) % Q

    def encode(c, ct, z, w1, cut=False):
        """cut keeps the first hints that fit, as a program does that tests nothing. The move on Verify at a reader needs it."""
        h, y, n = FI.high_bits(c.low_part(ct, z)) != w1, bytearray(c.slots + c.z.k), 0
        h = (h & (np.cumsum(h) <= c.slots) if cut else h).reshape(c.z.k, -1)
        if h.sum() > c.slots or np.abs(z).max() >= G1:
            return None
        for i in range(c.z.k):
            for j in np.flatnonzero(h[i]):
                y[n], n = j, n + 1
            y[c.slots + i] = n
        return ct + FI.pack(G1 - z, 20) + bytes(y)

    def verify(c, mu, sig, strict=True, exact=True):
        if sig is None or len(sig) < c.size or exact and len(sig) != c.size:
            return False
        ct, y, h, n = sig[:48], sig[c.size - c.slots - c.z.k:c.size], np.zeros((c.z.k, c.z.n), np.int64), 0
        z = G1 - np.unpackbits(np.frombuffer(sig[48:48 + c.z.hi * 20 // 8], np.uint8), bitorder="little").reshape(-1, 20).astype(np.int64) @ (1 << np.arange(20))
        for i in range(c.z.k):
            at = list(y[n:y[c.slots + i]])
            if not n <= y[c.slots + i] <= c.slots or max(at, default=0) >= c.z.n or strict and not rising(at):
                return False
            h[i, at], n = 1, y[c.slots + i]
        if strict and any(y[n:c.slots]):
            return False
        r = c.low_part(ct, z)
        r1 = FI.high_bits(r)
        r0 = FI.centre(r - r1 * 2 * G2)
        return bool(np.abs(z).max() < G1 - c.z.beta and n <= c.z.omega and FI.challenge(mu, (r1 + h.reshape(-1) * np.where(r0 > 0, 1, -1)) % 16) == ct)

    def join(c, mu, g, w1, psi, e, cut=False):
        """The signature from the values shown ahead and the sum of all e_j."""
        return c.encode(FI.challenge(mu, w1), FI.centre((inv(8) * (psi + g) - G - e) % Q), w1, cut)


class Key(Public):
    """What a party forms under kd, a version and the options."""

    def __init__(c, n, d, ver, options):
        super().__init__(n.z, d["rho"], d["t"])
        c.n, c.kd, c.ver, (c.width, c.opens), c.memo = n, d["kd"], ver, options, {}
        wide, z = c.width == "wide", n.z
        c.span, c.off = (27, (832, 892)) if wide else (18, (576, 572))
        c.low_ends = (z.low, z.low) if not wide else (893 + 16 * z.beta, 848 + 16 * z.beta) if z is FULL else (z.low * 6 // 5,) * 2

    def useed(c, k, mu, nu): return flow(32, k, "useed", c.kd, c.ver, mu, nu)
    def mseed(c, k, mu, it): return flow(32, k, c.n.lab("mseed", kd=c.kd, ver=c.ver, mu=mu, nu=it[0], a=it[1]))
    def dither(c, seed): return draw(seed, c.z.hi, 8, "u")
    def short(c, seed, a): return draw(seed, c.z.hi, 252, ("m", a)) - 126

    def nonce(c, k, mu, nu):
        X = draw(k, c.z.hi, 8 * Q, ("nonce", c.kd, c.ver, mu, nu))
        if c.opens == "values":
            return X
        s = c.useed(k, mu, nu)
        return 8 * (X // 8 if c.n.has("nonce apart") else draw(s, c.z.hi, Q, "Y")) + c.dither(s)

    def words(c, k, kind, count, **f): return draw(k, 2 * c.z.w, Q, c.n.lab(kind, kd=c.kd, ver=c.ver, **f))[:count]

    def masks(c, k, mu, it):
        """In this toy a mask is a residue of one word of the stream."""
        v = c.words(k, "attempt", c.z.w, mu=mu, item=it)
        m = v[:c.z.hi] % 252 - 126
        if c.opens == "seeds":
            s = c.mseed(k, mu, it)
            m, v = c.short(s, it[1]), v if c.n.has("low masks apart") else draw(s, c.z.w, Q, "low")
        return m, v[c.z.hi:] % c.span - c.span // 2, v[c.z.hi:] // c.span % 16

    def commit(c, k, mu, it):
        if (k, mu, it) not in c.memo:
            m, m2, u2 = c.masks(k, mu, it)
            c.memo[k, mu, it] = 16 * ((c.A @ ((c.nonce(k, mu, it[0]) // 8 - m) % Q) + m2) % Q) + u2
        return c.memo[k, mu, it]

    def shift(c, g): return (16 * (c.A @ (-(2 * G * g + G) % Q) % Q) + 8 * G) % (16 * Q)
    def xi(c, k, mu, it): return np.concatenate([c.nonce(k, mu, it[0]), c.commit(k, mu, it)]) % Q
    def scaled(c, s): return np.concatenate([8 * s[:c.z.hi], -16 * s[c.z.hi:]]) % Q
    def chi(c, k, W): return draw(k, c.z.trows * c.z.w, Q, ("chi", c.kd, W)).reshape(-1, c.z.trows, c.z.n)
    def lasting(c, k, W): return draw(k, c.z.trows * c.z.w, Q, ("K", c.kd, W)).reshape(-1, c.z.n, c.z.trows)
    def pad(c, k, mu, it, p, W): return draw(k, c.z.trows, Q, ("pad", c.kd, c.ver, mu, it[0] if p in c.z.top else it, p, W))
    def code(c, fact): return ("low",) + fact[1:] if fact[0] == "final" and not c.n.has("fact kind") else fact
    def fact(c, key, mu, fact, *names): return flow(32, key, c.n.lab("fact", kd=c.kd, ver=c.ver, mu=mu if fact[0] != "final" or c.n.has("fact mu") else None, fact=c.code(fact), names=names))
    def e(c, k, mu, it): return (inv(8) * (c.nonce(k, mu, it[0]) % 8) + c.masks(k, mu, it)[0]) % Q

    def part(c, k, j, pair, mu, it):
        pairs = [p for p in PAIRS if j not in p]
        v = c.words(k, "part" if c.n.has("part kind") else "attempt", 2 * c.z.hi, mu=mu, item=it)
        a, b = v[:c.z.hi], v[c.z.hi:] if c.n.has("part place") else v[:c.z.hi]
        return (a, b, (c.e(k, mu, it) - a - b) % Q)[pairs.index(pair)]

    def sigma(c, key, mu): return flow(32, key, c.n.lab("sigma", kd=c.kd, ver=c.ver, mu=mu))
    def vote(c, mu, i, seeds): return c.n.lab("vote", kind="vote", ver=c.ver, kd=c.kd, mu=mu, i=i, seeds=seeds)

    def low(c, ps, w1, ct):
        for p, v in zip(c.z.bottom, ps.reshape(-1, c.z.n)):
            if c.out(v):
                return p
        return "hints" if c.counted(ps + w1 - 8 * G, FI.centre(times(ball(c.z, ct), c.t0 % Q))).sum() > c.z.omega else None

    def counted(c, Y, u): return ((Y + c.off[0]) // 16 + u > G2) | (-((c.off[1] - Y) // 16) + u <= -G2)      # the places that (T2) counts
    def out(c, v): return v.min() < c.low_ends[0] or v.max() >= Q - c.low_ends[1]
    def high(c, ps, among=None): return next((p for p, v in zip(among or c.z.top, ps.reshape(-1, c.z.n)) if v.min() < c.z.high[0] or v.max() >= Q - c.z.high[1]), None)

    def clear(c, sd, s, mu):
        """sig(mu) and the final attempt, from all four seeds and the key."""
        for nu in range(1024):
            g = (sum(index(c.nonce(k, mu, nu), 17) for k in sd) + 1 >> 17) % 8
            for a in range(1024):
                w1 = (index(c.shift(g), 15) + sum(index(c.commit(k, mu, (nu, a)), 15) for k in sd) + 2 >> 15) % 16
                ct = FI.challenge(mu, w1)
                ps = (sum(c.xi(k, mu, (nu, a)) for k in sd) + times(ball(c.z, ct), c.scaled(s))) % Q
                if c.low((ps[c.z.hi:] + c.shift(g)) % Q, w1, ct) is None:
                    break
            if c.high(ps[:c.z.hi]) is None:
                return c.join(mu, g, w1, ps[:c.z.hi], sum(c.e(k, mu, (nu, a)) for k in sd)), (nu, a)


def lock_hash(c, seed): return H("lock hash", c.kd, c.ver, seed)
def lock(c, seed): return draw(H("lock stream", c.kd, c.ver, seed) if c.n.has("hash kind") else lock_hash(c, seed), c.z.hi, Q, "lock")
def stated(n, chain, r, kind="final"): return n.lab("cert", kind=kind, chain=chain, r=r)
def signed(n, sk, *a): return n.sign(sk, stated(n, *a))


class Node(Party):
    def __init__(s, net, j, disk, sk, corrupt=False):
        super().__init__(net, j, corrupt)
        disk["sk"] = sk
        s.j, s.disk, s.ver, s.clock, s.ok, s.word = j, (disk, H("rest", disk)), disk["terms"]["version"], 0, set(), set()
        s.lie, s.seen, s.keys, s.checked, s.follows = lambda what, v, **e: v, {}, {}, None, False      # a cheater that follows takes the options of the version

    def load(s, options=None):
        d, digest = s.disk
        if s.checked is not s.disk:
            s.need(at_rest=lambda: H("rest", d) == digest, terms_held="terms" in d)
            s.checked = s.disk
        options = OPTIONS[s.ver] if s.keeps("options") or s.follows or options is None else options
        if (s.ver, options) not in s.keys:
            s.keys[s.ver, options] = Key(s.net, d, s.ver, options)
        return d, s.keys[s.ver, options]

    def take(s, d, M, form=None):
        """The rows on M', the form and the round. Gives the round, or None for a message of the base."""
        T = d.get("terms", dict(ctx=None))
        if len(M) < 2 or M[0] > 1 or len(M) < 2 + M[1] or M not in s.ok and not s.corrupt:
            raise Refused("base: approved")
        inside = context(M) == T["ctx"] and (M[0] == 0 or s.net.has("prehashed"))
        if not (inside if s.keeps("form") or form is None else form == "beacon"):
            return None
        body = M[2 + M[1]:]
        r = int.from_bytes(body, "little")
        s.need(one_form=M[0] == 0 and len(body) == 8, first_round=r >= T["first"], last_round=r <= T["last"], terms_version=s.ver == T["version"])
        return r

    def second(s, d, c, mu, r, a):
        T, n = d["terms"], s.net
        fields(a, "source?", "time?", "sigs?", "keys?", "count?")
        source = T["source"] if s.keeps("source") else a.get("source", T["source"])
        if source == "clock":
            return s.need(clock=(s.clock if s.keeps("own clock") else a.get("time", s.clock)) >= T["start"] + 10 * r)
        votes, sigs = source == "votes", a.get("sigs", ())
        tally(s, "votes" if votes else "cert", T, a, lambda i, x: c.vote(mu, i, x["seeds"]) if votes else stated(n, T["chain"], r, T["kind"]))

    def held(s, d, x): return d["pair"][x] if x not in d["lack"] else None

    def ask(s, start, rounds):
        try:
            start, rounds = wire(start), wire(rounds)
            run = s.session(start, len(rounds))
            out = next(run)
            for d in rounds:
                out = run.send(d)
            return wire(out)
        except (Refused, StopIteration) as e:
            why = e.args[0] if e.args else "order"
            s.net.refused.append((s.name, "ask", why))
            return dict(stop=why)

    @step("M", "item", "proof")
    def publish(s, M, item, proof):
        d, c = s.load()
        if s.take(d, M) is None:
            raise Refused("form")
        s.need(source_votes=d["terms"]["source"] == "votes")
        mu, fact = c.mu(M), ("final",) + tuple(item)
        if len(item) != 2 or not whole_numbers(*item) or not all(0 <= x < 1024 for x in item):
            raise Refused("form")
        if s.keeps("final fact") and proof != c.fact(d["ck"], mu, fact):
            keys = d["pair"]      # read at an index that wraps
            if not isinstance(proof, list) or not all(whole_numbers(x) and x % 4 in keys and len(m) == 32 for x, m in proof):
                raise Refused("final fact")
            s.need(two_macs=len(proof) == 2, macs_distinct=rising([x for x, _ in proof]), macs_range=all(x in FOUR for x, _ in proof), macs_held=not {x % 4 for x, _ in proof} & d["lack"],
                   macs_valid=all(m == c.fact(keys[x % 4], mu, fact, x, s.j) for x, m in proof), final_fact=len(proof) > 0)
        out = {}
        for x, seed in s.seeds(d, c, mu).items():
            pair = (min(x, s.j), max(x, s.j))
            out[pair] = seed and ((sum(c.part(k, j, pair, mu, tuple(item)) for j, k in d["seed"].items() if j != x) + lock(c, seed)) % Q, lock_hash(c, seed))
        return s.lie("copies", out)

    def seeds(s, d, c, mu): return {x: None if x in d["lack"] and s.keeps("seed held") else c.sigma(k, mu) for x, k in d["pair"].items()}

    @step("M")
    def vote(s, M):
        d, c = s.load()
        if s.take(d, M) is None:
            raise Refused("form")
        s.need(source_votes=d["terms"]["source"] == "votes", vote_word=M in s.word)
        seeds = s.lie("seeds", s.seeds(d, c, c.mu(M)))
        return s.lie("vote", dict(i=s.j, seeds=seeds, sig=s.net.sign(d["sk"], c.vote(c.mu(M), s.j, seeds))))


def tally(s, name, T, a, string):
    """The test of certificates and votes, at an evaluator and at the coordinator."""
    keys = T["keys"] if s.keeps(name + " keys") else a.get("keys", T["keys"])
    sigs = [fields(x, "i", "sig", *["seeds"][:name == "votes"]) for x in a.get("sigs", ())]
    who, count = [x["i"] for x in sigs], T["count"] if s.keeps(name + " bar") else a.get("count", T["count"])
    if not whole_numbers(*who):
        raise Refused("form")
    s.need(**{name + "_count": len(sigs) == count, name + "_distinct": len(set(who)) == len(who), name + "_range": all(0 <= i < len(keys) for i in who)})
    if not sigs or name == "votes" and not all(set(x["seeds"]) == set(FOUR) - {x["i"] % 4} and all(k is None or len(k) == 32 for k in x["seeds"].values()) for x in sigs):
        raise Refused("form")
    s.need(**{name + "_valid": lambda: all(s.net.valid(keys[x["i"] % len(keys)], x["sig"], string(x["i"], x)) for x in sigs)})


class Signer(Node):
    def session(s, st, total):
        fields(st, "M", "kind", "roles", "items", "facts", "form?", "options?")
        d, c = s.load(st.get("options"))
        n, z, me, sd, M, kind, items, roles = s.net, s.net.z, s.j, d["seed"], st["M"], st["kind"], st["items"], st["roles"]
        r, mu = s.take(d, M, st.get("form")), c.mu(M)
        if not whole_numbers(*roles) or len(set(roles)) != 3 or not set(roles) <= set(FOUR) or me not in roles or kind not in ("nonces", "attempts") or set(roles) & d["lack"]:
            raise Refused("base: session")
        D, E1, E2 = roles
        role, other, V, done = roles.index(me), E1 + E2 - me, H("V0", c.kd, c.ver, mu, kind, roles, items), 0

        def talk(out, pub=None, *extra):
            nonlocal V, done
            sent = {}
            for to, x in out.items():
                ct = xor(x, flow(len(x), "pad", d["pair"][to], V, me, to))
                sent[to] = (ct, flow(32, "link", d["pair"][to], V, me, to, ct))
                if not s.corrupt and to != n.J:
                    n.pads.setdefault((V, me, to), set()).add(ct)
            m = fields((yield dict(out=sent, pub=pub)), "inbox", "slots", *extra)
            mine = {(me, to): H(x) for to, x in sent.items()} | {(f, me): H(x) for f, x in m["inbox"].items()}
            if {k: v for k, v in m["slots"].items() if me in k} != mine or not all(set(k) <= set(roles) for k in m["slots"]):
                raise Refused("base: slots")
            got = {}
            for f, (ct, mac) in m["inbox"].items():
                if mac != flow(32, "link", d["pair"][f], V, f, me, ct):
                    raise Refused("base: link")
                got[f] = xor(ct, flow(len(ct), "pad", d["pair"][f], V, f, me))
            V, done = H("V", V, m["slots"]), done + 1
            return got, m

        def base(ok):
            if not ok and not s.corrupt:
                raise Refused("base: claim")

        def read(got, f):
            if f not in got:
                raise Refused("base: link")
            return ast.literal_eval(got[f].decode())

        def holds(fact):
            x, y = (v for v in roles if v != me)
            g = st["facts"].get(fact[:2] if fact[0] == "g" else fact)
            if not s.corrupt and g != c.fact(d["ck"], mu, fact) and g != (c.fact(d["pair"][x], mu, fact, x, me), c.fact(d["pair"][y], mu, fact, y, me)):
                raise Refused("base: fact")

        def told(f): return f, c.fact(d["ck"], mu, f), {x: c.fact(k, mu, f, me, x) for x, k in d["pair"].items() if x not in d["lack"]}
        def report(*facts, last=True): return s.lie("facts", [told(f) for f in facts], told=told, last=last, kind=kind)

        nus = sorted({it[0] for it in items}) if kind == "attempts" else list(items)
        if not (items and whole_numbers(*(x for it in items for x in (it if kind == "attempts" else (it,)))) and rising(items) and nus[0] >= 0 and nus[-1] < 1024 and (len(items) <= 8 if kind == "nonces" else nus[-1] < nus[0] + 4 and all(
                0 <= a[0] and a[-1] < 1024 and len(a) <= 16 and a[-1] - a[0] == len(a) - 1 for nu in nus for a in [[y for x, y in items if x == nu]]))):
            raise Refused("base: list")
        g, sh, polys = {}, {}, z.top + z.bottom
        if kind == "attempts" and role:
            for nu in nus:
                g[nu] = st["facts"].get(("value", nu))
                if not ranged(g[nu], z.hi):
                    raise Refused("base: fact")
                holds(("g", nu, pack(g[nu])))
                sh[nu] = c.shift(g[nu])
                [holds(("low", nu, a)) for a in range(min(y for x, y in items if x == nu))]
            [holds(("high", nu)) for nu in range(nus[-1]) if nu not in nus]
        b, top = (17, 8) if kind == "nonces" else (15, 16)
        I = {j: np.stack([index(c.nonce(k, mu, it) if kind == "nonces" else c.commit(k, mu, it), b) for it in items]) for j, k in sd.items()}
        parts = {x: I[j] for x, j in (("A", E2), ("B", E1)) if j != me}
        if role:
            parts["r"] = I[D] + I[6 - sum(roles)] + (1 if kind == "nonces" else np.stack([index(sh[it[0]], b) for it in items]) + 2)
        n.put(V, me, parts)
        V0 = V
        if role == 0:
            tags = lambda P, W: pack(*((c.chi(sd[P], W)[p] @ c.xi(sd[W], mu, it)[z.at([p])] + c.pad(sd[P], mu, it, p, W)) % Q for it in items for p in polys))
            yield from talk({E1: tags(E1, E2), E2: tags(E2, E1)} if kind == "attempts" else {}, dict(done=True))
            return
        got, _ = yield from talk({})
        out = (sum(n.joined(V0, me, parts, roles).values()) >> b) % top      # steps 1 to 5 are ideal
        if kind == "nonces":
            yield dict(out={}, pub=dict(done=True, facts=report(*(("g", nu, pack(v)) for nu, v in zip(items, out)))))
            return
        if D not in got:
            raise Refused("base: link")
        tag = dict(zip(items, unpack(got[D], len(items) * len(polys) * z.trows).reshape(len(items), len(polys), -1)))
        w1, ct = dict(zip(items, out)), {it: FI.challenge(mu, w) for it, w in zip(items, out)}
        piece = lambda j, it: (c.xi(sd[j], mu, it) + times(ball(z, ct[it]), c.scaled(d["piece"][j]))) % Q
        s.seen.update({("w1", mu, it): (g[it[0]], w1[it], ct[it]) for it in items})

        def show(it, ps):
            t = sum(tag[it][p] + ball(z, ct[it]) % Q @ d["U"][other][p] for p in ps) % Q
            return pack(*s.lie("show", (piece(other, it)[z.at(ps)], t), it=it, ps=ps))

        def take(it, ps, box, rule=None):
            v = unpack(box, len(ps) * z.n + z.trows)
            val, want = v[:-z.trows], 0
            for p, x in zip(ps, val.reshape(-1, z.n)):
                want = want + c.chi(sd[other], me)[p] @ x % Q + c.pad(sd[other], mu, it, p, me) + ball(z, ct[it]) % Q @ c.lasting(sd[other], me)[p]
            ok = (v[-z.trows:] == want % Q).all()
            s.need(**{rule: ok}) if rule else base(ok)
            full = (val + (sum(piece(j, it) for j in sd) + np.concatenate([np.zeros(z.hi, np.int64), sh[it[0]]]))[z.at(ps)]) % Q
            s.seen.update({("value", mu, it, p): x for p, x in zip(ps, full.reshape(-1, z.n))})
            return full

        def flag(m, wait):
            """The slots of step 7 have come. Gives True under hold."""
            nonlocal V
            if r is None:
                s.corrupt or fields(m, "inbox", "slots")
                return False
            if m.get("flag") not in ("hold", "open") or m["flag"] == "hold" and "approval" in m:
                raise Refused("form")
            V = H("flag", V, m["flag"]) if n.has("view flag") else V
            if m["flag"] == "open" and s.keeps(wait) and (s.keeps("at a replay") or done == total):
                s.second(d, c, mu, r, m.get("approval", {}))
            return m["flag"] == "hold"

        def ahead(it, psi): return dict(item=it, g=g[it[0]], w1=w1[it], psi=psi) if d["terms"]["source"] == "votes" else None
        def masks(j, it): return c.useed(sd[j], mu, it[0]) + c.mseed(sd[j], mu, it) if c.opens == "seeds" else pack(c.nonce(sd[j], mu, it[0]) % 8, c.masks(sd[j], mu, it)[0] + 126)

        facts, shown = [], None
        if role == 2:
            yield from talk({E1: text([show(it, z.bottom) for it in items])})      # step 6
            got, m = yield from talk({}, None, "flag?", "approval?")
            hold, entries, o, free, used = flag(m, "wait at E2"), read(got, E1), {}, True, 0
            for nu in nus:      # step 8
                failed = False
                for it in (x for x in items if x[0] == nu):
                    base(it in entries)
                    if it not in entries:
                        continue
                    (ps, box), used = entries[it], used + 1
                    v = take(it, ps, box)
                    if ps != z.bottom + z.top:
                        base(c.low(v, w1[it], ct[it]) is not None if ps == z.bottom else len(ps) == 1 and ps[0] in z.bottom and c.out(v))
                        facts.append(("low",) + it)
                        continue
                    base(c.low(v[:-z.hi], w1[it], ct[it]) is None)
                    p = c.high(v[-z.hi:])
                    if p is not None and not (hold and not s.corrupt and not n.has("T3 at E2")):
                        o[nu], failed = (it, (p,), show(it, (p,)), None), True
                        facts.append(("high", nu))
                    elif free or hold and not s.corrupt and not n.has("lower at E2"):
                        o[nu] = (it, z.top, show(it, z.top), masks(E1, it) if not hold or not s.corrupt and not n.has("no masks") else None)
                        if hold:
                            facts.append(("final",) + it)
                            shown = ahead(it, v[-z.hi:])
                    break
                free = free and failed
            base(used == len(entries))
            o = s.lie("eight", o, show=show, masks=masks, hold=hold)
            yield from talk({E1: text(o)}, dict(done=True, facts=report(*facts), ahead=s.lie("ahead", shown)))
            return
        got, _ = yield from talk({})
        boxes, o, passed = read(got, E2), {}, {}
        base(len(boxes) == len(items))
        vs = {it: take(it, z.bottom, box) for it, box in zip(items, boxes)}
        for it in items:      # step 7
            if it[0] not in passed:
                p = c.low(vs[it], w1[it], ct[it])
                ps = z.bottom + z.top if p is None else z.bottom if p == "hints" else (p,)
                o[it] = (ps, show(it, ps))
                passed.update({it[0]: it}) if p is None else facts.append(("low",) + it)
        _, m = yield from talk({E2: text(o)}, dict(facts=report(*facts, last=False)), "flag?", "approval?")
        hold = flag(m, "wait at E1")
        got, _ = yield from talk({})
        o, free, facts, sig = read(got, E2), True, [], None
        for nu in nus:      # step 9
            if nu not in o:
                base(not free or nu not in passed)
                free = False
                continue
            it, ps, box, rest = o[nu]
            base(it in items and it[0] == nu and set(ps) <= set(z.top))
            if len(ps) == 1:
                base(passed.get(nu) == it and rest is None and c.high(take(it, ps, box), ps) is not None)
                facts.append(("high", nu))
                continue
            if hold and (rest is None or s.keeps("no release")):
                s.need(no_release=rest is None, final_attempt=passed.get(nu) == it, final_lower=free)
                base(ps == z.top)
                v = take(it, ps, box, "final_tag")
                s.need(final_T3=c.high(v) is None)
                facts.append(("final",) + it)
                shown, free = ahead(it, v), False
                continue
            base(passed.get(nu) == it and free and ps == z.top and rest is not None)
            v = take(it, ps, box)
            s.seen["rest", mu, it] = rest
            if c.opens == "seeds":
                base(len(rest) == 64)
                u, mk = c.dither(rest[:32]), c.short(rest[32:], it[1])
            else:
                u, mk = unpack(rest, 2 * z.hi).reshape(2, -1) - np.array([[0], [126]])
            base(c.high(v) is None and u.max() < 8 and mk.max() < 126 and not ((v + g[nu] - u - sum(c.nonce(k, mu, nu) for k in sd.values())) % 8).any())
            sig, free = c.join(mu, g[nu], w1[it], v, inv(8) * u + mk + sum(c.e(k, mu, it) for k in sd.values())), False
            base(c.verify(mu, sig))
        yield dict(out={}, pub=dict(done=True, facts=report(*facts), ahead=s.lie("ahead", shown), sig=s.lie("sig", sig)))
