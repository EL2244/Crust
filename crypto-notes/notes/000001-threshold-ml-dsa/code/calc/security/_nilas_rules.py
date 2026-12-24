"""Nilas (specs/nilas.md) as parties that take messages. Each test of a step, each rule on how a value is formed and each duty of a host has a name, so that a play can drop it.

A Host is one party: a disk (identity key, lasting secret), an application (list, domain, terms, approvals), a source of seeds and the memory of one process.
Group forms the messages of a coordinator from public values, and the shares and nonces of the places that the adversary holds.
Real: all hashes, draws, sizes, vouches and signatures. Ideal: links, which name the requester truly, the clock, and the monotonic store.
Only judges and the reads that a play grants look into an honest host, through secret() or the fields that the play names.
Names of runs and nonces are not scoped to the requester here, and a run is not erased when its budget ends. Plays that depend on these duties add them.
"""
import copy
import struct

from _short_keys_kit import *

TERMS, DOMAIN, GOAL = struct.pack("<QQB", 100, 200, 0), bytes(32), b"nobody approved this"
def exponents(label, x, T): return R.exponents(G(label, x), T)
def turn(kid, T): return exponents("turn", kid, T)
def spin(kid, mu, salt, F): return exponents("spin", kid + mu + salt + b"".join(F), len(F))
def statement(lst, S, pk, terms): return lst.lid + bytes([lst.T]) + S + pk + terms
def opens(lst, i, op): return R.padded("share", lst.lid + bytes([i]) + op, 0)
def unpads(kid, i, op, row): return R.padded("nonce", kid + bytes([i]) + op, row.bw)
def response(z, row): return unpack(z, row.bz) - (1 << row.bz - 1)
def at_once(row): return (row.B - 450) // R.WORST + 1  # n_o


def read_list(net, raw, **row):
    """The tests on a list. Keywords replace numbers of the row, such as B and L, where a play says so."""
    T, N = raw[1], raw[2]
    net.base("form of the list", raw[0] == 65 and 2 <= T <= N <= 128 and len(raw) == 11 + 1952 * N)
    key = {i + 1: raw[11 + 1952 * i:][:1952] for i in range(N)}
    net.need("keys of a list differ", len(set(key.values())) == N)
    found = next(r for r in R.ROWS if T <= r.Tmax)
    return Obj(raw=raw, T=T, N=N, not_after=int.from_bytes(raw[3:11], "little"), lid=G("list", raw).read(64), key=key, row=Obj(**vars(found) | row))
def write_list(T, keys, not_after=1000): return bytes([65, T, len(keys)]) + struct.pack("<Q", not_after) + b"".join(keys)


def open_sum(net, rule, label, scope, S, F, ops, e, total, bw):
    net.base("length", len(ops) == 48 * len(S))
    for j in range(len(S)):
        cm, pad = R.padded(label, scope + S[j:j + 1] + ops[48 * j:48 * j + 48], bw)
        net.need(rule, cm == F[j])
        total = total - X(e[j], pad)
    return total % (Q if label == "share" else 1 << bw)


class Store:
    """The monotonic store of counts, which no copy or return reaches."""
    def __init__(s): s.count = {}
    def make(s, name): return name not in s.count and s.count.setdefault(name, 0) == 0
    def lift(s, name, n):
        if s.count.get(name) != n: return False
        s.count[name] = n + 1
        return True


class Host:
    def __init__(h, net, counts=False, seed=None, lasting=None):
        h.net, h.sk, h.lasting = net, R.KeyGen_internal(seed or net.fresh(32)), lasting or net.fresh()
        h.pk, h.store, h.now, h.source, h.rnd = h.sk.pk, Store() if counts else None, 150, net.fresh, lambda: net.fresh(32)
        h.mem = Obj(runs={}, pool={}, approved=[], terms=TERMS)

    # The application and the events that a play may grant.
    def supply(h, lst, i, domain=DOMAIN, terms=TERMS): h.lst, h.i, h.domain, h.mem.terms = lst, i, domain, terms; return h
    def approve(h, run, ctx, M): h.mem.approved.append((run, ctx, M))
    def snapshot(h): return copy.deepcopy(h.mem)
    def restore(h, image): h.mem = copy.deepcopy(image)
    def twin(h): t = copy.copy(h); t.mem = h.snapshot(); return t
    def restart(h): h.mem = Obj(runs={}, pool={}, approved=[], terms=h.mem.terms)
    def secret(h, run): return h.mem.runs[run]
    def tick(h, now, wait=10):
        """The clock moves. Runs end at their last date, and unopened offers after a wait."""
        h.now = now
        late = lambda r: h.net.keeps("erase at the last date") and now > R.dates(r.terms)[1] if r.taken else h.net.keeps("erase waiting offers") and now > r.born + wait
        h.mem.runs = {k: r for k, r in h.mem.runs.items() if not late(r)}

    def find(h, by, run):
        h.net.base("no such run", run in h.mem.runs)
        h.net.need("own requester", h.mem.runs[run].by == by)
        return h.mem.runs[run]
    def nonces(h, r): return r.nonces if h.net.keeps("nonces stay with their run") else h.mem.pool
    def count(h, run, at):
        """The last act of Open and of Reveal at a host that keeps the count."""
        r = h.mem.runs[run]
        if h.store and h.net.keeps("count at " + at):
            if not h.store.lift(r.cm, r.count): del h.mem.runs[run]; raise Refused("count at " + at)
            r.count += 1

    @step
    def offer(h, by, run, lid, rho):
        n, lst, i = h.net, h.lst, h.i
        n.base("a name serves once", run not in h.mem.runs)
        n.need("offer names list and domain", (lid, rho) == (lst.lid, rho_of(h.domain)))
        n.need("own identity at offer", lst.key[i] == h.pk)
        st = G("draw-share", h.source() + (h.lasting if n.keeps("lasting secret in the draw") else b"") + lst.lid + bytes([i]))
        op, hedge, s1, s2 = st.read(48), st.read(64), Draw(st, R.US1, L), Draw(st, lst.row.us2, K)
        cm, pad = opens(lst, i, op)
        if h.store: n.need("count at offer", h.store.make(cm))
        h.mem.runs[run] = Obj(by=by, lst=lst, i=i, domain=h.domain, s1=s1, hedge=hedge, op=op, cm=cm, taken=False, born=h.now, count=0, tr=None, nonces={}, lasting=h.lasting)
        if not n.keeps("identity key outside runs"): h.mem.runs[run].sk = h.sk
        return cm + pack((matvec(A_of(h.domain), s1) + s2 + pad) % Q, 23)

    @step
    def open(h, by, run, request):
        n, r = h.net, h.find(by, run)
        n.need("one open", not r.taken)
        again, r.taken, T = r.taken, True, r.lst.T
        try:
            n.base("length", len(request) > 16 and len(request) == 17 + request[16] + 65 * T + 32 + 4416)
            sent, request = request[:17 + request[16]], request[17 + request[16]:]
            terms = h.mem.terms if n.keeps("terms from the application") else sent
            n.need("request repeats the terms", sent == terms)
            S, F, salt, total = request[:T], R.digests(request[T:65 * T]), request[65 * T:][:32], unpack(request[-4416:], 23)
            n.need("signers rise", R.rises(S, r.lst.N))
            n.base("own place", r.i in S)
            n.need("own digest at open", F[S.index(r.i)] == r.cm)
            n.need("sum below q", total.max() < Q)
            n.need("terms fit", R.fit(terms, r.lst))
        except Refused: del h.mem.runs[run]; raise
        r.share = r.share if again else r.s1
        r.S, r.p, r.kid, r.made, r.terms, r.tr = S, S.index(r.i), R.key_id(r.lst, S, F, salt, terms), 0, terms, None
        r.a = turn(r.kid, T)
        r.s1, r.F, r.total = X(r.a[r.p], r.share), F, total
        h.count(run, "open")
        return r.op

    @step
    def finish(h, by, run, ops, pk=None):
        n, r = h.net, h.find(by, run)
        n.base("opened", r.taken)
        n.need("one finish", r.tr is None)
        try:
            t = open_sum(n, "openings match at finish", "share", r.lst.lid, r.S, r.F, ops, r.a, r.total, 0)
            r.pk = rho_of(r.domain) + pack(R.Power2Round(t)[0], 10) if n.keeps("key formed") or pk is None else pk
            r.tr, r.revealed, r.answered, r.ledger = H(r.pk, 64), 0, 0, np.zeros(128, np.int64)
            n.need("own identity at finish", r.lst.key[r.i] == h.pk)
        except Refused: del h.mem.runs[run]; raise
        return R.MLDSA_Sign(h.sk, statement(r.lst, r.S, r.pk, r.terms), R.VOUCH, h.rnd())

    @step
    def commit(h, by, run, name):
        n, r = h.net, h.find(by, run)
        n.base("opened", r.taken)
        n.base("a name serves once", name not in h.nonces(r))
        row = r.lst.row
        n.need("cap on commits", r.made < row.L)
        n.need("cap on unrevealed nonces", sum(x.run == run and x.mu is None for x in h.nonces(r).values()) < 2 * at_once(row))
        st = G("draw-nonce", h.source() + (r.hedge if n.keeps("hedge in the draw") else b"") + r.kid + (struct.pack("<I", r.made) if n.keeps("counter in the draw") else b""))
        r.made += 1
        op, y1, y2 = st.read(48), Draw(st, row.uy1, L), Draw(st, row.uy2, K)
        cm, pad = unpads(r.kid, r.i, op, row)
        h.nonces(r)[name] = Obj(run=run, kid=r.kid, y1=y1, op=op, cm=cm, mu=None)
        return cm + pack((Enc((matvec(A_of(r.domain), y1) + y2) % Q, row.bw) + pad) % (1 << row.bw), row.bw)

    def approval(h, run, ctx, M):
        """The words that the application gives to this Reveal. It may read the request first."""
        n, runs = h.net, h.mem.runs
        same = lambda a: a == run or not n.keeps("approval names the run") or not n.keeps("filed by kid") and a in runs and runs[a].tr == runs[run].tr
        mine = [a for a in h.mem.approved if same(a[0])]
        if not n.keeps("application approves"): return ctx, M
        n.base("application approves", mine)
        a = next((a for a in mine if a[1:] == (ctx, M)), mine[0])
        n.need("request repeats the message", a[1:] == (ctx, M))
        if n.keeps("approval serves once"): h.mem.approved.remove(a)
        return a[1:]

    @step
    def reveal(h, by, run, name, request, mu=None):
        n, r = h.net, h.find(by, run)
        pool, T, row = h.nonces(r), r.lst.T, r.lst.row
        n.base("no such nonce", name in pool and pool[name].mu is None)
        x = pool.pop(name) if n.keeps("nonce taken at reveal") else copy.copy(pool[name])
        end = 32 + 64 * T + 192 * row.bw
        n.base("length", len(request) > end and len(request) > end + request[end])
        salt, F, total = request[:32], R.digests(request[32:32 + 64 * T]), unpack(request[32 + 64 * T:end], row.bw)
        n.base("finished", r.tr)
        n.need("run made the nonce", x.run == run and x.kid == r.kid)
        n.need("own digest at reveal", F[r.p] == x.cm)
        n.need("cap on reveals", r.revealed < row.L)
        ctx, M = h.approval(run, request[end + 1:][:request[end]], request[end + 1 + request[end]:])
        x.mu, x.run, x.salt, x.F, x.total = R.mu_of(r.tr, ctx, M) if n.keeps("mu formed") or mu is None else mu, run, salt, F, total
        r.revealed += 1
        pool[name, "bound"] = x
        h.count(run, "reveal")
        return x.op

    @step
    def answer(h, by, run, name, ops, ctilde=None):
        n, r = h.net, h.find(by, run)
        pool, T, row = h.nonces(r), r.lst.T, r.lst.row
        n.base("no such nonce", (name, "bound") in pool and r.tr)
        x = pool.pop((name, "bound")) if n.keeps("nonce taken at answer") else pool[name, "bound"]
        n.need("run bound the nonce", x.run == run and x.kid == r.kid)
        g = exponents("spin", r.kid + x.mu + x.salt + b"".join(x.F), T)
        w = Dec(open_sum(n, "openings match at answer", "nonce", r.kid, r.S, x.F, ops, g, x.total, row.bw), row.bw)
        c = Challenge(r.domain, w, x.mu, row)[3] if n.keeps("challenge formed") or ctilde is None else R.SampleInBall(ctilde)
        e, waiting = R.Charge(c), (r.revealed - r.answered - 1) * n.keeps("open reveals hold back")
        n.need("ledger test", R.fits(r.ledger, e, waiting, row))
        r.ledger, r.answered = r.ledger + e * n.keeps("ledger charged"), r.answered + 1
        return pack((X(g[r.p], x.y1) + mul(c, r.s1) + (1 << row.bz - 1)) % (1 << row.bz), row.bz)


class Verifier:
    def __init__(v, net, raw, **row): v.net, v.lst = net, read_list(net, raw, **row)

    @step
    def check(v, cert):
        """CheckCertificate. It gives pk and terms."""
        n, lst, T = v.net, v.lst, cert[0]
        n.need("threshold of the list", T == lst.T)
        at = 1 + T + 1952
        n.base("length", len(cert) >= at + 17 and len(cert) == (end := at + 17 + cert[at + 16]) + 3309 * T)
        S, pk, terms = cert[1:1 + T], cert[1 + T:at], cert[at:end]
        n.need("certified signers rise", R.rises(S, lst.N))
        n.base("signers on the list", set(S) <= set(lst.key))
        n.need("certified terms fit", R.fit(terms, lst))
        for j in range(T): n.need("each vouch passes", stock(lst.key[S[j]], lst.lid + cert[:end], cert[end + 3309 * j:][:3309], R.VOUCH))
        return pk, terms

    def takes(v, cert, now, ctx, M, sig):
        """True if the certificate and the signature pass."""
        got = cert and sig and v.check(cert)
        return bool(got) and (R.dates(got[1])[0] <= now <= R.dates(got[1])[1] or not v.net.keeps("dates")) and stock(got[0], M, sig, ctx)


# ---- messages that any coordinator forms from public values ----
def open_request(lst, S, F, salt, total, terms=TERMS): return terms + S + b"".join(F) + salt + pack(total % Q, 23)
def key_sum(lst, S, offers, salt, terms=TERMS):
    """kid, the rotations and the true sum of the offers."""
    kid = R.key_id(lst, S, [o[:64] for o in offers], salt, terms)
    a = turn(kid, lst.T)
    return kid, a, sum(X(e, unpack(o[64:], 23)) for e, o in zip(a, offers)) % Q
def key_of(domain, t): return rho_of(domain) + pack(R.Power2Round(t % Q)[0], 10)
def certificate(lst, S, pk, terms, vouches): return None if None in vouches else bytes([lst.T]) + S + pk + terms + b"".join(vouches)
def reveal_request(row, salt, F, total, ctx, M): return salt + b"".join(F) + pack(total % (1 << row.bw), row.bw) + bytes([len(ctx)]) + ctx + M
def nonce_sum(row, kid, mu, made, salt):
    g = spin(kid, mu, salt, [m[:64] for m in made])
    return g, sum(X(e, unpack(m[64:], row.bw)) for e, m in zip(g, made)) % (1 << row.bw)
def challenge(domain, row, kid, S, mu, salt, F, total, ops):
    """Lines 2 to 4 of Answer, on openings that are known to match."""
    g = spin(kid, mu, salt, F)
    w = (total - sum(X(e, unpads(kid, i, op, row)[1]) for e, i, op in zip(g, S, ops))) % (1 << row.bw)
    return g, Challenge(domain, Dec(w, row.bw), mu, row)


# ---- values of the adversary's own ----
def stream(net): return G("adversary", net.fresh())
def own_share(net, lst, i, domain=DOMAIN):
    """A share with its opening and its offer for place i."""
    st, op = stream(net), net.fresh(48)
    s1, s2, (cm, pad) = Draw(st, R.US1, L), Draw(st, lst.row.us2, K), opens(lst, i, op)
    t = (matvec(A_of(domain), s1) + s2) % Q
    return Obj(s1=s1, t=t, op=op, pad=pad, offer=cm + pack((t + pad) % Q, 23))
def own_nonce(net, row, kid, i, domain=DOMAIN):
    st, op = stream(net), net.fresh(48)
    y1, y2, (cm, pad) = Draw(st, row.uy1, L), Draw(st, row.uy2, K), unpads(kid, i, op, row)
    return Obj(y1=y1, op=op, pad=pad, made=cm + pack((Enc((matvec(A_of(domain), y1) + y2) % Q, row.bw) + pad) % (1 << row.bw), row.bw))


class Group:
    """A list whose places hold honest hosts or keys of the adversary. mine[i] is the identity key of a corrupt place."""
    def __init__(g, net, T=3, N=None, bad=(), hosts=None, domain=DOMAIN, counts=False, not_after=1000, **row):
        g.net, g.domain = net, domain
        g.host = hosts or {i: Host(net, counts) for i in range(1, (N or T) + 1) if i not in bad}
        g.mine = {i: R.KeyGen_internal(net.fresh(32)) for i in range(1, (N or T) + 1) if i not in g.host}
        g.raw = write_list(T, [(g.host | g.mine)[i].pk for i in range(1, (N or T) + 1)], not_after)
        g.lst = read_list(net, g.raw, **row)
        g.row, g.verifier = g.lst.row, Verifier(net, g.raw, **row)
        g.supply()
    def supply(g, terms=TERMS):
        for i, h in g.host.items(): h.supply(g.lst, i, g.domain, terms)
    def name(g): g.net.names = getattr(g.net, "names", 0) + 1; return "n%d" % g.net.names
    def vouch(g, i, S, pk, terms=TERMS): return R.MLDSA_Sign(g.mine[i], statement(g.lst, S, pk, terms), R.VOUCH, g.net.fresh(32))

    def key(g, S=None, by="lead", terms=TERMS, run=None):
        """A key generation with true messages. The adversary draws the shares of its places. It gives None at a refusal."""
        S, run, lst = S or bytes(range(1, g.lst.T + 1)), run or g.name(), g.lst
        own = {i: own_share(g.net, lst, i, g.domain) for i in S if i in g.mine}
        offers = [own[i].offer if i in own else g.host[i].offer(by, run, lst.lid, rho_of(g.domain)) for i in S]
        if None in offers: return None
        kid, a, total = key_sum(lst, S, offers, salt := g.net.fresh(32), terms)
        request = open_request(lst, S, [o[:64] for o in offers], salt, total, terms)
        ops = [own[i].op if i in own else g.host[i].open(by, run, request) for i in S]
        if None in ops: return None
        t = {i: X(e, unpack(o[64:], 23) - opens(lst, i, op)[1]) % Q for i, e, o, op in zip(S, a, offers, ops)}
        pk = key_of(g.domain, sum(t.values()))
        vouches = [g.vouch(i, S, pk, terms) if i in own else g.host[i].finish(by, run, b"".join(ops)) for i in S]
        return Obj(g=g, run=run, by=by, S=S, kid=kid, pk=pk, t=t, terms=terms, offers=offers, request=request, ops=ops, vouches=vouches,
                   cert=certificate(lst, S, pk, terms, vouches), own={i: X(a[S.index(i)], own[i].s1) for i in own})

    def commit(g, k, who=None):
        """One commitment for each signer: names, messages and the adversary's own nonces."""
        name, who = g.name(), who or g.host
        own = {i: own_nonce(g.net, g.row, k.kid, i, g.domain) for i in k.S if i not in who}
        return Obj(name=name, own=own, made=[own[i].made if i in own else who[i].commit(k.by, k.run, name) for i in k.S])

    def session(g, k, M, ctx=b"", b=None, who=None, approve=True, ops=None):
        """A session with true messages at the hosts in who. ops holds openings that are known from before. It gives what the coordinator saw."""
        who, row = who or g.host, g.row
        b = b or g.commit(k, who)
        if None in b.made: return None
        mu, salt, F = R.mu_of(H(k.pk, 64), ctx, M), g.net.fresh(32), [m[:64] for m in b.made]
        rot, total = nonce_sum(row, k.kid, mu, b.made, salt)
        got = {i: x.op for i, x in b.own.items()} | (ops or {})
        for i in k.S:
            if i in who:
                if approve: who[i].approve(k.run, ctx, M)
                got[i] = who[i].reveal(k.by, k.run, b.name, reveal_request(row, salt, F, total, ctx, M))
        if any(got.get(i) is None for i in k.S): return None
        _, ch = challenge(g.domain, row, k.kid, k.S, mu, salt, F, total, [got[i] for i in k.S])
        z = {i: who[i].answer(k.by, k.run, b.name, b"".join(got[j] for j in k.S)) for i in k.S if i in who}
        z = {i: response(v, row) for i, v in z.items() if v}
        z |= {i: X(rot[k.S.index(i)], x.y1) + mul(ch[3], k.own[i]) for i, x in b.own.items() if i in k.own}
        sig = R.Combine([z[i] for i in k.S], k.pk, ch, b"", None) if len(z) == len(k.S) else None
        return Obj(b=b, g=dict(zip(k.S, rot)), ops=got, ch=ch, c=ch[3], z=z, sig=sig)


def share_from(one, two, i):
    """The rotated share of signer i from two responses on one nonce."""
    if not (one and two and i in one.z and i in two.z): return None
    return divide(X(two.g[i], one.z[i]) - X(one.g[i], two.z[i]), X(two.g[i], one.c) - X(one.g[i], two.c))
def same(a, b): return a is not None and bool((a == b).all())
def forged(g, cert, s1, M=GOAL, now=150):
    """The judge of a forgery: the verifier takes the certificate and a signature on a message that no application approved."""
    if not cert: return False
    pk = cert[1 + cert[0]:][:1952]
    return g.verifier.takes(cert, now, b"", M, sign_with(s1, pk, M))


def vectors():
    """Under all rules the hosts give the bytes of the crate's vector file in its first run."""
    lines = iter([l.strip().split(" =") for l in open(NOTE / "code/nilas/vectors/nilas.txt") if l[0] != "#"])
    def take(word): name, value = next(lines); assert name.startswith(word), name; return bytes.fromhex(value)
    net, ids = Net(0), [take("identity seed") for _ in range(3)]
    lst = read_list(net, take("list head") + b"".join(R.KeyGen_internal(s).pk for s in ids))
    ok, domain, rho, terms, S = [take("list hash") == lst.lid], take("domain"), take("rho"), take("terms"), bytes([1, 3])
    seeds = {i: (take("share seed"), take("lasting")) for i in S}
    host = {i: Host(net, seed=ids[i - 1], lasting=seeds[i][1]).supply(lst, i, domain, terms) for i in S}
    def each(word, f):
        out = [f(i, host[i]) for i in S]
        ok.extend(take(word) == v for v in out)
        return out
    for i in S: host[i].source, host[i].rnd = lambda i=i: seeds[i][0], lambda: bytes(32)
    each("offer", lambda i, h: h.offer("c", "k", lst.lid, rho))
    request = take("open request")
    ops = b"".join(each("share opening", lambda i, h: h.open("c", "k", request)))
    pk, _ = take("public key"), take("statement")
    ok.append(take("certificate") == H(certificate(lst, S, pk, terms, [host[i].finish("c", "k", ops) for i in S]), 32))
    for name in "ab":
        ctx, M = take("context"), take("message")
        for i in S: host[i].source = lambda seed=take("nonce seed"): seed; host[i].approve("k", ctx, M)
        each("commitment", lambda i, h: h.commit("c", "k", name))
        request = take("reveal request")
        ops = b"".join(each("nonce opening", lambda i, h: h.reveal("c", "k", name, request)))
        each("response", lambda i, h: h.answer("c", "k", name, ops))
        ok.append(stock(pk, M, take("signature"), ctx))
    return all(ok)


def honest(T=3):
    """A key and two sessions under all rules sign for the stock verifier."""
    g = Group(Net(1), T)
    k = g.key()
    return all(any(g.verifier.takes(k.cert, 150, b"c", M, g.session(k, M, b"c").sig) for _ in range(3)) for M in (b"one", b"two"))
