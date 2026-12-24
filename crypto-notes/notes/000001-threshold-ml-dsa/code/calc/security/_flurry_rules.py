"""Flurry (specs/flurry.md) as parties that take messages. Each test of a step, each rule on how a value is formed and some duties of a host have a name, so that a play can drop them.

A Host is one party: a disk (identity key, seed of the KEM key, stores), an application (list, terms, approvals), a source of seeds and the memory of one process.
Group forms the messages of a coordinator. A corrupt place is a host whose disk and memory the adversary holds.
The hosts keep no caps on open nonces or entered states, no rates and no cache of replies. They do not test the length of a context, erase nothing and are not constant-time.
Real: all hashes, draws, sizes, ML-KEM-1024, vouches and signatures. Ideal: links, which name the requester truly, the monotonic store, and pair keys where a play draws them in place of the pairing.
Only judges and the reads that a play grants look into an honest host, through secret(), disk or the fields that the play names.
"""
import copy
import struct

from _short_keys_kit import *

F_ = importlib.import_module("flurry")
b, u64, enc, cut, xor, polys, read, nu, free, both, row_of, turn, key_id, statement = (getattr(F_, n) for n in "b u64 enc cut xor polys read nu free both row_of turn key_id statement".split())
KeyGen, Encaps, Decaps, PEAK, VOUCH, PAIR = F_.KeyGen_internal, F_.Encaps_internal, F_.Decaps, F_.PEAK, F_.VOUCH, F_.PAIR
TERMS, GATED, DOMAIN, GOAL = struct.pack("<QQB", 100, 200, 0), struct.pack("<QQBB", 100, 200, 1, 1), bytes(32), b"nobody approved this"
def weights(nodes, x=0): return [int(w) for w in F_.lagrange(list(nodes), x)]
def sign(i, j): return 1 if j > i else -1


# ---- values that all roles form alike; a dropped rule changes them for all ----
def part(n, rule, x): return x if n.keeps(rule) else b""
def kem_digest(n, domain, eks): return G("kem-keys", part(n, "digest of KEM keys covers rho", rho_of(domain)) + b"".join(eks)).read(64)
def read_list(n, raw, digest, eks=(), **row):
    T, N = raw[1], raw[2]
    n.base("form of the list", raw[0] == 65 and 2 <= T <= N <= 128 and len(raw) == 11 + 1952 * N)
    key = {i + 1: raw[11 + 1952 * i:][:1952] for i in range(N)}
    n.need("identity keys differ", len(set(key.values())) == N)
    return Obj(raw=raw, digest=digest, T=T, N=N, not_after=int.from_bytes(raw[3:11], "little"), lid=G("list", raw + digest).read(64), key=key,
               ek=dict(enumerate(eks, 1)), all=bytes(range(1, N + 1)), row=lambda D: Obj(**vars(row_of(D)) | row))
def pair_key(n, ss, lid, i, j):
    if not n.keeps("pair key is hashed"): return ss
    return G("pair-key", ss + part(n, "pair key names the list", lid) + part(n, "pair key names both places", b(i, j))).read(32)
def sealed(x): return x + G("store", x).read(32)
def deal(n, k, lid, dealer, receiver, cm): return polys(G("deal", k + part(n, "dealing names the list", lid) + part(n, "dealing names both places", b(dealer, receiver)) + part(n, "dealing names the digest", cm)), L)
def agree(n, k, kid, i, j, total): return G("agree", k + part(n, "agreement names the key", kid) + part(n, "agreement names both places", b(i, j)) + part(n, "agreement names the sum", total)).read(32)
def keep_tag(n, k, i, stmt, F, share): return G("keep", k + b(i) + part(n, "keep names the statement", stmt) + part(n, "keep names the digests", F) + pack(share, 23)).read(32)
def bind(n, bw, rq, ctilde): return G("bind", b(bw) + part(n, "masks read the request", rq) + part(n, "masks read the hash of the challenge", ctilde)).read(64)
def mask(n, k, kid, bd, i, j): return polys(G("mask", k + part(n, "mask names the key", kid) + bd + part(n, "mask names both places", both(i, j))), L)
def gift(n, k, kid, j, i, inv, amt): return G("gift", k + part(n, "gift names the key", kid) + part(n, "gift names both places", b(j, i)) + part(n, "gift names the invitation", inv) + part(n, "gift names the amount", u64(amt))).read(32)
def confirm(n, k, cd, i, j): return G("confirm", k + cd + part(n, "confirmation names both places", b(i, j))).read(32)
def spin(kid, mu, S, F, salt, lab=b""): return F_.spin(kid, mu, S, F, salt, lab)
def unpads(kid, i, op, row, lab=b""): return R.padded("nonce", kid + b(i) + lab + op, row.bw)
def open_sum(n, rule, kind, scope, S, F, ops, e, total, bw, lab=b""):
    got = [R.padded(kind, scope + b(j) + lab + op, bw) for j, op in zip(S, read(ops, *[48] * len(S)))]
    n.need(rule, b"".join(cm for cm, _ in got) == F)
    return (unpack(total, bw) - sum(X(ej, pad) for ej, (_, pad) in zip(e, got))) % (Q if kind == "share" else 1 << bw)
def key_of(domain, t): return rho_of(domain) + pack(R.Power2Round(t % Q)[0], 10)


class Store:
    """The monotonic store of counts, which no copy or return reaches."""
    def __init__(s): s.count = {}
    def make(s, name): return name not in s.count and s.count.setdefault(name, 0) == 0
    def lift(s, name, n):
        if s.count.get(name) != n: return False
        s.count[name] = n + 1
        return True


class Host:
    def __init__(h, net, counts=False, seed=None, kseed=None, epoch=1):
        h.net, h.sk, h.kseed = net, R.KeyGen_internal(seed or net.fresh(32)), kseed or net.fresh()
        h.pk, h.ek, h.disk, h.passed = h.sk.pk, KeyGen(h.kseed[:32], h.kseed[32:])[0], {}, set()
        h.store, h.source, h.rnd, h.terms = Store() if counts else None, net.fresh, lambda: net.fresh(32), (TERMS, GATED)
        h.mem = Obj(epoch=epoch, count=0, K=None, states={}, approved=[])

    # The application and the events that a play may grant.
    def supply(h, lst, i, domain=DOMAIN): h.lst, h.i, h.domain = lst, i, domain; return h
    def approve(h, state, *what): h.mem.approved.append((state, what))  # (ctx, M) for a Reveal, (i, inv, amt) for a Give
    def snapshot(h): return copy.deepcopy(h.mem)
    def restore(h, image): h.mem = copy.deepcopy(image)
    def twin(h): t = copy.copy(h); t.mem = h.snapshot(); return t
    def secret(h, state): return h.mem.states[state]
    def start(h, epoch=None):
        """A new process on the same disk. It loads the keys that Join stored for its list."""
        h.mem = Obj(epoch=h.mem.epoch + 1 if epoch is None else epoch, count=0, K=None, states={}, approved=[])
        return h.load()

    @step
    def load(h):
        n, x = h.net, h.disk.get(h.lst.lid, b"")
        n.base("length", len(x) == 65 + 32 * h.lst.N + 32)
        n.need("check value", x == sealed(x[:-32]))
        n.need("store names list and place", x[:65] == h.lst.lid + b(h.i))
        n.need("own identity at start", h.lst.key[h.i] == h.pk)
        h.mem.K = dict(zip(h.lst.all, cut(x[65:-32], 32)))
        return True

    def listed(h, at):
        n, lst = h.net, h.lst
        n.need("own identity at " + at, lst.key[h.i] == h.pk)
        n.need("own KEM key at " + at, lst.ek[h.i] == h.ek)
        n.base("input check of FIPS 203", all(len(k) == 1568 and unpack(k[:1536], 12).max() < F_.KQ for k in lst.ek.values()))
        n.need("KEM keys differ", len(set(lst.ek.values())) == lst.N)

    @step
    def claim(h, lid):
        h.listed("claim")
        h.net.need("claim on the own list", lid == h.lst.lid)
        return R.MLDSA_Sign(h.sk, lid + b(h.i), PAIR, h.rnd())

    @step
    def pair(h, claims):
        n, lst, i = h.net, h.lst, h.i
        n.need("one pair", ("pair", lst.lid) not in h.passed)
        h.listed("pair")
        for j, sig in enumerate(read(claims, *[3309] * (lst.N - i)), i + 1): n.need("claims pass", stock(lst.key[j], lst.lid + b(j), sig, PAIR))
        seed = h.source()
        coin = lambda k: G("pair-coin", seed + part(n, "KEM seed in the coins", h.kseed) + lst.lid + b(i, k)).read(32)
        made = {j: Encaps(lst.ek[j], coin(j)) for j in lst.all[i:]}
        keys = {i: coin(0)} | {j: pair_key(n, ss, lst.lid, i, j) for j, (ss, _) in made.items()}
        h.disk["wait", lst.lid] = sealed(b(0) + lst.lid + b(i) + b"".join(keys.get(j, bytes(32)) for j in lst.all))
        h.passed.add(("pair", lst.lid))
        return b"".join(ct + R.MLDSA_Sign(h.sk, lst.lid + b(i, j) + ct, PAIR, coin(127 + j)) for j, (_, ct) in made.items())

    @step
    def join(h, column):
        n, lst, i, (ek, dk) = h.net, h.lst, h.i, KeyGen(h.kseed[:32], h.kseed[32:])
        n.need("one join", ("join", lst.lid) not in h.passed)
        n.base("no waiting state", x := h.disk.get(("wait", lst.lid)))
        n.need("check value", x == sealed(x[:-32]))
        got = {j: read(m, 1568, 3309) for j, m in enumerate(read(column, *[4877] * (i - 1)), 1)}
        n.need("own KEM key at join", lst.ek[i] == ek)
        n.need("ciphertexts differ", len({ct for ct, _ in got.values()}) == i - 1)
        for j, (ct, sig) in got.items(): n.need("pair messages are signed", stock(lst.key[j], lst.lid + b(j, i) + ct, sig, PAIR))
        h.mem.K = dict(zip(lst.all, cut(x[66:-32], 32))) | {j: pair_key(n, Decaps(dk, ct), lst.lid, j, i) for j, (ct, _) in got.items()}
        h.disk[lst.lid] = sealed(lst.lid + b(i) + b"".join(h.mem.K[j] for j in lst.all))
        h.passed.add(("join", lst.lid))
        if n.keeps("join removes the waiting state"): del h.disk["wait", lst.lid]
        return True

    def find(h, by, state, *kinds):
        n, s = h.net, h.mem.states.get(state)
        n.base("no such state", s and s.kind in kinds)
        n.need("own requester", s.by == by)
        return s
    def drawn(h, *more): return h.source() + part(h.net, "own key in the draw", h.mem.K[h.i]) + b"".join(more)
    def started(h, count): return part(h.net, "epoch in the draw", u64(h.mem.epoch)) + part(h.net, "count in the draw", u64(count))
    def count(h, state, at):
        """The last act of a step at a host that keeps the count. A refusal ends the process."""
        s = h.mem.states[state]
        if h.store and h.net.keeps("count at " + at):
            if not h.store.lift(s.life, s.count): h.mem.states = {}; raise Refused("count at " + at)
            s.count += 1
    def approved(h, state, *what):
        n = h.net
        if not n.keeps("application approves"): return
        a = next((a for a in h.mem.approved if a[1] == what and (a[0] == state or not n.keeps("approval names the state"))), None)
        n.base("application approves", a)
        if n.keeps("approval serves once"): h.mem.approved.remove(a)
    def inside(h, at, S, D):
        n = h.net
        n.need("set rises at " + at, R.rises(S, h.lst.N))
        n.need("set within the makers at " + at, set(S) <= set(D))
        n.need("at least T at " + at, len(S) >= h.lst.T)
        n.base("own place", h.i in S and set(S) <= set(h.lst.all))
    def form_share(h, D, F, kid, e): return (F_.below_q(e) + sum(X(a, deal(h.net, h.mem.K[j], h.lst.lid, j, h.i, cm)) for j, cm, a in zip(D, cut(F, 64), turn(kid, D)))) % Q

    @step
    def offer(h, by, state):
        n, lst, i, m = h.net, h.lst, h.i, h.mem
        n.base("a name serves once", state not in m.states and m.K)
        st = G("draw-share", h.drawn(lst.lid, b(i), h.started(m.count)))
        m.count += 1
        op, a1, a2 = st.read(48), Draw(st, F_.US1, L), Draw(st, F_.US2, K)
        cm, pad = R.padded("share", lst.lid + b(i) + op, 23)
        u, places = {j: deal(n, m.K[j], lst.lid, i, j, cm) for j in lst.all}, free(i, lst)
        f = lambda x: sum(w * v % Q for w, v in zip(weights([0] + places, x), [a1] + [u[j] for j in places]))
        if h.store: n.need("count at offer", h.store.make(cm))
        m.states[state] = Obj(kind="offer", by=by, op=op, life=cm, count=0)
        return cm + pack((matvec(A_of(h.domain), a1) + a2 + pad) % Q, 23) + b"".join(pack((f(j) - u[j]) % Q, 23) for j in lst.all if j not in places)

    @step
    def open(h, by, state, request):
        n, lst, i = h.net, h.lst, h.i
        s = h.find(by, state, "offer", *([] if n.keeps("one open") else ["opened", "key"]))
        del h.mem.states[state]
        D, F, salt, total, lid, terms = read(request, "set", (64,), 32, 4416, 64, "terms")
        h.inside("open", D, lst.all)
        n.need("own digest at open", cut(F, 64)[D.index(i)] == s.life)
        n.need("own list at open", lid == lst.lid)
        n.base("sum below q", unpack(total, 23).max() < Q)
        n.need("terms at open", R.fit(terms, lst) and terms in h.terms)
        kid = key_id(lst, D, F, salt, terms)
        h.mem.states[state] = Obj(kind="opened", by=by, op=s.op, life=s.life, count=s.count, D=D, F=F, total=total, terms=terms, kid=kid, row=lst.row(D), made=0, next=0, nonces={})
        h.count(state, "open")
        return s.op + b"".join(agree(n, h.mem.K[j], kid, i, j, total) for j in D if j != i)

    @step
    def finish(h, by, state, request):
        n, lst, i, s = h.net, h.lst, h.i, h.find(by, state, "opened")
        del h.mem.states[state]
        ops, tags, e = read(request, 48 * len(s.D), 32 * len(s.D) - 32, 3680)
        t = open_sum(n, "openings match at finish", "share", lst.lid, s.D, s.F, ops, turn(s.kid, s.D), s.total, 23)
        n.need("agreement tags", tags == b"".join(agree(n, h.mem.K[j], s.kid, j, i, s.total) for j in s.D if j != i))
        s.kind, s.pk, s.share, s.inv = "key", key_of(h.domain, t), h.form_share(s.D, s.F, s.kid, e), None
        s.ledger = np.full(128, (s.row.B << 32) // (nu(s.D, lst) if n.keeps("ledger starts at a slice") else 1))
        stmt = statement(lst, s.D, s.kid, s.pk, s.terms)
        h.mem.states[state] = s
        h.count(state, "finish")
        return R.MLDSA_Sign(h.sk, stmt, VOUCH, h.rnd()) + keep_tag(n, h.mem.K[i], i, stmt, s.F, s.share)

    def nonces(h, s): return s.nonces if h.net.keeps("nonces stay with their state") else vars(h.mem).setdefault("pool", {})

    @step
    def commit(h, by, state, name, request=None):
        n, i, s, S, lab = h.net, h.i, h.find(by, state, "opened", "key"), b"", b""
        n.base("a name serves once", name not in h.nonces(s))
        n.need("form of the key", (s.terms[17:18] == b(1)) == (request is not None))
        if request is not None:
            S, life, numbers = read(request, "set", (64,), (8,))
            h.inside("commit", S, s.D)
            number = int.from_bytes(cut(numbers, 8)[S.index(i)], "little")
            n.need("own life in the label", cut(life, 64)[S.index(i)] == s.life)
            n.need("number is new", s.next <= number < min(s.next + 2 ** 20, 2 ** 64 - 1))
            s.next, lab = number + 1, F_.label(s.kid, request)
        st = G("draw-nonce", h.drawn(s.kid, part(n, "life in the draw", s.life), part(n, "label in the draw", lab), part(n, "counter in the draw", u64(s.made))))
        s.made += 1
        op, y1, y2 = st.read(48), Draw(st, s.row.uy1, L), Draw(st, s.row.uy2, K)
        cover = sum(sign(i, j) * polys(G("cover", h.mem.K[j] + lab + both(i, j)), K) for j in S if j != i and n.keeps("covers"))
        cm, pad = unpads(s.kid, i, op, s.row, lab)
        h.nonces(s)[name] = Obj(kid=s.kid, life=s.life, y1=y1, op=op, cm=cm, lab=lab, S=S)
        return cm + pack((Enc((matvec(A_of(h.domain), y1) + y2 + cover) % Q, s.row.bw) + pad) % (1 << s.row.bw), s.row.bw)

    @step
    def reveal(h, by, state, name, request, ctx, M):
        n, lst, i, s = h.net, h.lst, h.i, h.find(by, state, "key")
        pool = h.nonces(s)
        n.base("no such nonce", name in pool)
        x = pool.pop(name) if n.keeps("nonce taken at reveal") else copy.copy(pool[name])
        S, F, salt, total = x.sent = read(request, "set", (64,), 32, 192 * s.row.bw)
        n.need("state made the nonce", (x.kid, x.life) == (s.kid, s.life))
        h.inside("reveal", S, s.D)
        n.need("own digest at reveal", cut(F, 64)[S.index(i)] == x.cm)
        n.need("nonce made for this set", x.S in (b"", S))
        h.approved(state, ctx, M)
        x.nu = max(1, nu(S if n.keeps("charge for the set that signs") else s.D, lst))  # for reserve and charge; under 1 only if the test on the size of S is dropped
        x.res = F_.reserve(x.nu) * n.keeps("reserve at reveal")
        n.need("ledger covers the reserve", (s.ledger >= x.res).all())
        s.ledger, x.S, x.mu = s.ledger - x.res, S, R.mu_of(H(s.pk, 64), ctx, M)
        x.rq = s.kid + x.mu + x.lab + request
        pool[name, "bound"] = x
        h.count(state, "reveal")
        if not x.lab: return x.op
        x.cd, slots = G("content", x.rq).read(64), b"".join(x.op if j == i else bytes(48) for j in S)
        return xor(slots, *[G("gate", h.mem.K[j] + x.cd + both(i, j)).read(48 * len(S)) for j in S if j != i and n.keeps("gates")])

    def gated(h, by, state, name):
        x = h.nonces(h.find(by, state, "key")).get((name, "bound"))
        h.net.base("no gated nonce", x and x.lab)
        return x
    @step
    def confirm(h, by, state, name): x = h.gated(by, state, name); return b"".join(confirm(h.net, h.mem.K[j], x.cd, h.i, j) for j in x.S if j != h.i)
    @step
    def disclose(h, by, state, name, tags):
        x = h.gated(by, state, name)
        h.net.need("tags on the slow path", tags == b"".join(confirm(h.net, h.mem.K[j], x.cd, j, h.i) for j in x.S if j != h.i))
        return x.op

    def ball(h, ctilde): return R.SampleInBall(ctilde)  # a play on builds replaces it

    @step
    def answer(h, by, state, name, ops):
        n, i, s = h.net, h.i, h.find(by, state, "key")
        pool = h.nonces(s)
        n.base("no such nonce", (name, "bound") in pool)
        x = pool.pop((name, "bound")) if n.keeps("nonce taken at answer") else pool[name, "bound"]
        (S, F, salt, total), at = x.sent, x.S.index(i)
        n.need("state bound the nonce", (x.kid, x.life) == (s.kid, s.life))
        if x.lab: n.need("own opening in its slot", ops[48 * at:48 * at + 48] == x.op)
        g = spin(s.kid, x.mu, S, F, salt, x.lab)
        w = Dec(open_sum(n, "openings match at answer", "nonce", s.kid, S, F, ops, g, total, s.row.bw, x.lab), s.row.bw)
        ctilde = Challenge(h.domain, w, x.mu, s.row)[2]
        e = R.Charge(c := h.ball(ctilde))
        s.ledger = s.ledger + x.res
        n.need("peak test", e.max() <= PEAK << 32)
        s.ledger, bd = s.ledger - F_.charge(e, x.nu), bind(n, s.row.bw, x.rq, ctilde)
        masks = sum(sign(i, j) * mask(n, h.mem.K[j], s.kid, bd, i, j) for j in S if j != i and n.keeps("masks"))
        return pack((X(g[at], x.y1) + mul(c, weights(S)[at] * s.share % Q) + masks) % Q, 23)

    @step
    def enter(h, by, state, request):
        n, lst, i, m = h.net, h.lst, h.i, h.mem
        number, m.count = m.count, m.count + 1
        n.base("a name serves once", state not in m.states and m.K)
        D, kid, pk, terms, F, e, keep, salt = read(request, "set", 64, 1952, "terms", (64,), 3680, 32, 32)
        h.inside("enter", D, lst.all)
        n.need("terms at enter", terms in h.terms)
        n.need("keep passes", keep == keep_tag(n, m.K[i], i, statement(lst, D, kid, pk, terms), F, share := h.form_share(D, F, kid, e)))
        inv, row = G("invite", h.drawn(kid, b(i), h.started(number), part(n, "salt in the invitation", salt))).read(64), lst.row(D)
        if h.store: n.need("count at enter", h.store.make(inv))
        first = 0 if n.keeps("enter starts at zero") else (row.B << 32) // nu(D, lst)
        m.states[state] = Obj(kind="key", by=by, life=inv, inv=inv, count=0, D=D, kid=kid, pk=pk, terms=terms, share=share, row=row, made=0, next=0, nonces={}, ledger=np.full(128, first))
        return inv

    @step
    def give(h, by, state, request):
        n, s = h.net, h.find(by, state, "key")
        (i,), inv, amt = read(request, 1, 64, 8)
        amt = int.from_bytes(amt, "little")
        n.need("taker is a maker", i in s.D)
        n.need("range of a gift at give", amt < 2 ** 56)
        h.approved(state, i, inv, amt)
        n.need("ledger covers the gift", (s.ledger >= amt).all())
        s.ledger = s.ledger - amt * n.keeps("a gift lowers the ledger")
        h.count(state, "give")
        return gift(n, h.mem.K[i], s.kid, h.i, i, inv, amt)

    @step
    def take(h, by, state, request):
        n, i, s = h.net, h.i, h.find(by, state, "key")
        inv, *gifts = read(request, 64, *[41] * max(1, (len(request) - 64) // 41))
        entries = [struct.unpack("<BQ32s", x) for x in gifts]
        who = [j for j, _, _ in entries]
        n.need("own invitation", s.inv == inv)
        n.need("givers rise", who == sorted(set(who)))
        n.need("givers are makers", set(who) <= set(s.D))
        n.base("givers on the list", set(who) <= set(h.lst.all))
        n.need("range of a gift at take", all(a < 2 ** 56 for _, a, _ in entries))
        if n.keeps("one take"): s.inv = None
        kept = [(j, a) for j, a, tag in entries if tag == gift(n, h.mem.K[j], s.kid, j, i, inv, a) or not n.keeps("tags of gifts")]
        others = sorted((a for j, a in kept if j != i), reverse=n.keeps("the largest gifts are the dropped ones"))
        s.ledger = s.ledger + sum(a for j, a in kept if j == i) + sum(others[(h.lst.T - 1) * n.keeps("take drops gifts"):])
        return True


class Verifier:
    def __init__(v, net, raw, digest): v.net, v.lst = net, read_list(net, raw, digest)

    @step
    def check(v, cert):
        n, lst = v.net, v.lst
        D, kid, pk, terms, who, *vouch = read(cert, "set", 64, 1952, "terms", lst.T, *[3309] * lst.T)
        n.need("certified makers", len(D) >= lst.T and R.rises(D, lst.N))
        n.need("vouchers rise", R.rises(who, lst.N))
        n.need("vouchers are makers", set(who) <= set(D))
        n.base("vouchers on the list", set(who) <= set(lst.all))
        for j, x in zip(who, vouch): n.need("each vouch passes", stock(lst.key[j], statement(lst, D, kid, pk, terms), x, VOUCH))
        n.need("certified terms fit", R.fit(terms, lst))
        return pk, terms

    def takes(v, cert, now, ctx, M, sig):
        got = cert and sig and v.check(cert)
        return bool(got) and R.dates(got[1])[0] <= now <= R.dates(got[1])[1] and stock(got[0], M, sig, ctx)


def to(i, S, tags): return b"".join(cut(t, 32)[S.replace(b(j), b"").index(i)] for j, t in zip(S, tags) if j != i)
def column(lst, rows, i): return b"".join(cut(rows[j], 4877)[i - j - 1] for j in lst.all[:i - 1])


class Group:
    """A list with its hosts, and the messages of a coordinator. bad names the corrupt places. With paired=False pair keys are drawn and stored in place of Claim, Pair and Join."""
    def __init__(g, net, T=3, N=5, bad=(), hosts=None, domain=DOMAIN, counts=False, paired=False, not_after=1000, eks=None, pair=True, **row):
        g.net, g.bad, g.domain, g.host = net, tuple(bad), domain, hosts or {i: Host(net, counts and i not in bad) for i in range(1, N + 1)}
        eks = eks or [h.ek for h in g.host.values()]
        g.raw, g.digest = b(65, T, len(g.host)) + u64(not_after) + b"".join(h.pk for h in g.host.values()), kem_digest(net, domain, eks)
        g.lst, g.verifier = read_list(net, g.raw, g.digest, eks, **row), Verifier(net, g.raw, g.digest)
        g.supply()
        if paired and pair: g.pair()
        elif pair:
            key = {(i, j): net.fresh(32) for i in g.host for j in g.host if i <= j}
            for i, h in g.host.items(): h.disk[g.lst.lid] = sealed(g.lst.lid + b(i) + b"".join(key[min(i, j), max(i, j)] for j in g.host)); h.load()
    def supply(g):
        for i, h in g.host.items(): h.supply(g.lst, i, g.domain)
    def name(g): g.net.names = getattr(g.net, "names", 0) + 1; return "n%d" % g.net.names
    def pair(g):
        g.claims = {i: g.host[i].claim(g.lst.lid) for i in g.lst.all[1:]}
        if None in g.claims.values(): return False
        g.rows = {i: h.pair(b"".join(g.claims[j] for j in g.lst.all[i:])) for i, h in g.host.items()}
        return None not in g.rows.values() and all([h.join(column(g.lst, g.rows, i)) for i, h in g.host.items()])

    def key(g, D=None, terms=TERMS, by="lead", salt=None, offers=None, state=None):
        """A key generation with true messages. offers holds offers that were made under the name state. It gives None at a refusal."""
        lst, D, state = g.lst, D or g.lst.all, state or g.name()
        offers = offers or [g.host[i].offer(by, state) for i in D]
        if None in offers: return None
        F, salt = b"".join(o[:64] for o in offers), salt or g.net.fresh(32)
        a = turn(kid := key_id(lst, D, F, salt, terms), D)
        total = pack(sum(X(e, unpack(o[64:4480], 23)) for e, o in zip(a, offers)) % Q, 23)
        request = enc(D) + F + salt + total + lst.lid + terms
        replies = [g.host[i].open(by, state, request) for i in D]
        if None in replies: return None
        ops = b"".join(r[:48] for r in replies)
        pk = key_of(g.domain, unpack(total, 23) - sum(X(e, R.padded("share", lst.lid + b(i) + op, 23)[1]) for e, i, op in zip(a, D, cut(ops, 48))))
        dealt = [dict(zip([x for x in lst.all if x not in free(j, lst)], cut(o[4480:], 3680))) for j, o in zip(D, offers)]
        e = {i: pack(sum((X(aj, unpack(d[i], 23)) for aj, d in zip(a, dealt) if i in d), np.zeros((L, 256), np.int64)) % Q, 23) for i in lst.all}
        finish = {i: ops + to(i, D, [r[48:] for r in replies]) + e[i] for i in D}
        done = {i: g.host[i].finish(by, state, finish[i]) for i in D}
        head, good = enc(D) + kid + pk + terms, bytes(i for i in D if done[i])[:lst.T]
        return Obj(by=by, D=D, kid=kid, pk=pk, terms=terms, row=lst.row(D), a=a, F=F, e=e, offers=offers, request=request, replies=replies, finish=finish, done=done,
                   at={i: state for i in D}, life=dict(zip(D, cut(F, 64))), number={i: 0 for i in D}, enter={i: head + F + e[i] + done[i][3309:] for i in D if done[i]},
                   cert=head + good + b"".join(done[i][:3309] for i in good) if len(good) == lst.T else None)

    def commit(g, k, S, who=None, numbers=None):
        name, who, ask = g.name(), who or g.host, None
        if k.terms[17:18] == b(1):
            ask = enc(S) + b"".join(k.life[i] for i in S) + u64(*(numbers or [k.number[i] for i in S]))
            k.number |= {i: k.number[i] + 1 for i in S}
        return Obj(name=name, ask=ask, lab=F_.label(k.kid, ask) if ask else b"", made=[who[i].commit(k.by, k.at[i], name, ask) for i in S])

    def request(g, k, S, c, ctx, M, salt=None):
        mu, salt, F = R.mu_of(H(k.pk, 64), ctx, M), salt or g.net.fresh(32), b"".join(m[:64] for m in c.made)
        rot = spin(k.kid, mu, S, F, salt, c.lab)
        return mu, rot, enc(S) + F + salt + pack(sum(X(e, unpack(m[64:], k.row.bw)) for e, m in zip(rot, c.made)) % (1 << k.row.bw), k.row.bw)

    def challenge(g, k, mu, lab, request, ops):
        """Lines 1 to 3 of Answer, or None at a false opening."""
        S, F, salt, total = read(request, "set", (64,), 32, 192 * k.row.bw)
        try: return Challenge(g.domain, Dec(open_sum(Net(0), "", "nonce", k.kid, S, F, ops, spin(k.kid, mu, S, F, salt, lab), total, k.row.bw, lab), k.row.bw), mu, k.row)
        except Refused: return None

    def session(g, k, S, M, ctx=b"", c=None, who=None, salt=None, approve=True):
        """A session with true messages. It gives what the coordinator saw, or None if an opening is missing."""
        who = who or g.host
        c = c or g.commit(k, S, who)
        if None in c.made: return None
        mu, rot, request = g.request(k, S, c, ctx, M, salt)
        for i in S * approve: who[i].approve(k.at[i], ctx, M)
        replies = [who[i].reveal(k.by, k.at[i], c.name, request, ctx, M) for i in S]
        if None in replies: return None
        ops = xor(*replies) if c.lab else b"".join(replies)
        ch = g.challenge(k, mu, c.lab, request, ops)
        z = {i: unpack(v, 23) for i in S if (v := who[i].answer(k.by, k.at[i], c.name, ops))}
        sig = R.Combine([centre(sum(z.values()), Q)], k.pk, ch, b"", None) if ch and len(z) == len(S) else None
        return Obj(c=c, S=S, mu=mu, g=dict(zip(S, rot)), request=request, replies=replies, ops=ops, ch=ch, z=z, sig=sig)

    def enter(g, k, i, salt=None):
        """A new state of maker i under the key. It gives the invitation."""
        k.at[i] = g.name()
        k.life[i], k.number[i] = g.host[i].enter(k.by, k.at[i], k.enter[i] + (salt or g.net.fresh(32))), 0
        return k.life[i]
    def give(g, k, j, state, i, inv, amt, host=None):
        """The entry of a gift from a state of maker j, with the approval of its application, or None."""
        host = host or g.host[j]
        host.approve(state, i, inv, amt)
        return (tag := host.give(k.by, state, b(i) + inv + u64(amt))) and b(j) + u64(amt) + tag
    def unmask(g, k, s, i):
        """The response of signer i less the masks that it shares with corrupt signers."""
        bd = bind(g.net, k.row.bw, k.kid + s.mu + s.c.lab + s.request, s.ch[2])
        return (s.z[i] - sum(sign(i, j) * mask(g.net, g.host[j].mem.K[i], k.kid, bd, i, j) for j in s.S if j in g.bad and g.net.keeps("masks"))) % Q


def interpolate(shares): return centre(sum(w * (v % Q) % Q for w, v in zip(weights(shares), shares.values())) % Q, Q)
def true_key(g, k):
    """For judges: the first part of the key, from the shares of T makers."""
    return interpolate({i: g.host[i].secret(k.at[i]).share for i in k.D[:g.lst.T]})
def same(a, c): return a is not None and bool((a % Q == c % Q).all())
def forged(g, cert, s1, M=GOAL, now=150):
    """The judge of a forgery: the verifier takes the certificate and a signature on a message that no application approved."""
    return bool(cert) and g.verifier.takes(cert, now, b"", M, sign_with(s1, cert[1 + cert[0] + 64:][:1952], M))


def vectors():
    """Under all rules the hosts give the bytes of the vector file that specs/reference/flurry.py recomputes, in both forms and through a restart.
    No line of the file fixes which gifts are dropped, and no refusal is tried but that of a false keep."""
    lines, ok, net = iter([l.strip().split(" =") for l in open(NOTE / "specs/reference/flurry_vectors.txt") if l[0] != "#"]), [], Net(0)
    def take(word): return next(bytes.fromhex(value) for name, value in lines if name.startswith(word))
    def want(word, values, digest=True): ok.extend(take(word) == (H(v, 32) if digest else v) for v in values)
    def seeds(word, S):
        for i in S: host[i].source = lambda seed=take(word): seed
    domain, D = take("domain"), b(1, 2, 3, 4)
    ids, kems = [take("identity seed") for _ in D], [take("KEM seed") for _ in D]
    host = {i: Host(net, seed=ids[i - 1], kseed=kems[i - 1], epoch=9) for i in D}
    g = Group(net, 3, hosts=host, domain=domain, not_after=int.from_bytes(take("list head")[3:], "little"), pair=False)
    for h in host.values(): h.rnd = lambda: bytes(32)
    seeds("pair seed", D), g.pair()
    want("claim", g.claims.values()), want("pair reply", [g.rows[i] for i in D[:3]]), want("stored keys", [h.disk[g.lst.lid] for h in host.values()], False)
    def key():
        terms = take("terms")
        for h in host.values(): h.terms = (terms,)
        seeds("share seed", D)
        k = g.key(terms=terms, salt=b(1) * 32)
        want("offer", k.offers), want("open reply", k.replies, False), want("finish reply", k.done.values()), want("certificate", [k.cert])
        return k
    k = key()
    for S in (D[:3], D):
        ctx, M = take("context"), take("message")
        seeds("nonce seed", S)
        s = g.session(k, S, M, ctx, salt=b(2) * 32)
        want("commitment", s.c.made), want("opening", s.replies, False), want("response", [pack(z, 23) for z in s.z.values()]), want("signature", [s.sig])
        want("ledger", [u64(*h.secret(k.at[i]).ledger) for i, h in host.items()])
    seeds("enter seed", D[:1])
    ok.append(host[1].enter(k.by, "false", k.enter[1][:-1] + b(k.enter[1][-1] ^ 1) + bytes(32)) is None)
    want("invitation", [inv := g.enter(k, 1, b(4) * 32)], False)
    old = k.at[1]
    request = inv + b"".join(g.give(k, j, k.at[j], 1, inv, 2 ** 40) for j in D[1:])
    want("take request", [request], False), host[1].take(k.by, k.at[1], request)
    want("ledger", [u64(*h.secret(k.at[i]).ledger) for i, h in host.items()])
    host[1].source = lambda: bytes(64)
    inv = g.enter(k, 1, b(4) * 32)
    request = inv + b"".join(g.give(k, j, old if j == 1 else k.at[j], 1, inv, a) for j, a in zip(D, (7, 5, 3, 9)))
    request = request[:145] + b(request[145] ^ 1) + request[146:]  # the last byte of the second tag, so that only the own gift of 7 counts
    want("take request", [request], False), host[1].take(k.by, k.at[1], request)
    want("spare budget", [u64(host[1].secret(k.at[1]).ledger.min())], False)
    k = key()
    ask = take("gated commit request")
    seeds("gated nonce seed", D[:3])
    c = g.commit(k, D[:3], numbers=(5, 6, 7))
    twins = {i: host[i].twin() for i in D[:3]}
    g.session(k, D[:3], b"third", c=c, salt=b(3) * 32, who={i: Obj(approve=h.approve, reveal=h.reveal, answer=lambda *a: None) for i, h in twins.items()})
    tags = [h.confirm(k.by, k.at[i], c.name) for i, h in twins.items()]
    s = g.session(k, D[:3], b"third", c=c, salt=b(3) * 32)
    ok.append(s.ops == b"".join(h.disclose(k.by, k.at[i], c.name, to(i, D[:3], tags)) for i, h in twins.items()))
    ok.append(c.ask == ask and stock(k.pk, b"third", s.sig))
    want("gated commitment", c.made), want("gated reply", s.replies, False), want("confirmation", tags, False), want("gated response", [pack(z, 23) for z in s.z.values()]), want("signature", [s.sig])
    return all(ok) and len(ok) == 91


def honest():
    """A pairing, keys of both forms and sessions under all rules sign for the stock verifier."""
    g = Group(Net(1), paired=True)
    return all(any(g.verifier.takes(k.cert, 150, b"c", b"m", g.session(k, S, b"m", b"c").sig) for _ in range(3)) for k in (g.key(), g.key(terms=GATED)) for S in (b(1, 3, 4), g.lst.all))
