"""Roles around the steps of Nilas (specs/nilas.md, sections 4 to 7, and specs/nilas-root.md, sections 1, 2 and 4), with named rules.

Site is a host with the duties that lie around its steps. Lead is an honest coordinator, which reaches each host over a link with a tag on each reply and a cache at the host.
Lead leaves out the caps on Commits, the rate of offers, the drops of old offers and keys, and the tests of length and range on replies, which no play meets.
Approver stands before a root, which is one stock signer here. Ideal: the keys of links, the clock, and the store of marks.
A name with a colon, such as lead:n1, belongs to the requester before the colon. The rule on scope tests this where a name is made and in a pool that runs share, and the rule on the own requester where a run is looked up. Plays with one requester use plain names.
"""
from _nilas_rules import *

ROOT, TRIES = b"nilas-root/certificate", 3
def fields(cert): T = cert[0]; at = 1 + T + 1952; return cert[1:1 + T], cert[1 + T:at], cert[at:at + 17 + cert[at + 16]]


def sign_on(sk, mu, rnd):
    """ML-DSA on a message representative that the caller hands in."""
    formed, R.mu_of = R.mu_of, lambda *_: mu
    try: return R.MLDSA_Sign(sk, b"", b"", rnd)
    finally: R.mu_of = formed


class Generator:
    """A source of seeds with a state."""
    def __init__(s, net, state): s.net, s.state, s.n = net, state, 0
    def __call__(s):
        if s.net.keeps("source forgets earlier seeds"): out, s.state = H(s.state + b"out", 64), H(s.state + b"next", 64)
        else: out, s.n = H(s.state + struct.pack("<Q", s.n), 64), s.n + 1
        return out


class Site(Host):
    rate = known = policy = None  # offers for one requester in 10 units of time; the requesters; the longest span and the largest skew of terms

    def read(h, run):
        """The read of one run that a play may grant: all that its memory holds, or None if it is gone."""
        return copy.copy(h.mem.runs.get(run))
    def read_vector(h, run, offer):
        """The read of the vector under the pad, A s1 + s2, which Offer forms on its way."""
        r = h.mem.runs[run]
        return (unpack(offer[64:], 23) - opens(r.lst, r.i, r.op)[1]) % Q

    def tick(h, now, wait=10):
        super().tick(now, wait)
        held = lambda r: any(x.mu and x.kid == r.kid for x in h.nonces(r).values())
        spent = lambda r: r.tr and not R.fits(r.ledger, 0, r.revealed - r.answered - held(r), r.lst.row)
        h.mem.runs = {k: r for k, r in h.mem.runs.items() if not (h.net.keeps("erase a spent run") and spent(r))}

    def new_name(h, by, name):
        h.net.need("names are scoped to the requester", ":" not in name or name.startswith(by + ":"))
        h.net.base("a name serves once", name not in (used := vars(h.mem).setdefault("used", set())))
        used.add(name)
    def nonces(h, r):
        pool = super().nonces(r)
        return pool if pool is r.nonces or not h.net.keeps("names are scoped to the requester") else vars(h.mem).setdefault("pools", {}).setdefault(r.by, {})

    @step
    def commit(h, by, run, name): h.find(by, run); h.new_name(by, name); return Host.commit(h, by, run, name)

    @step
    def offer(h, by, run, lid, rho):
        if h.known: h.net.need("known requesters", by in h.known)
        given = vars(h.mem).setdefault("given", [])
        if h.rate: h.net.need("rate of offers", sum(who == by and at > h.now - 10 for who, at in given) < h.rate)
        h.new_name(by, run)
        if out := Host.offer(h, by, run, lid, rho): given.append((by, h.now))
        if out and isinstance(h.source, Generator) and not h.net.keeps("source outside runs"): h.mem.runs[run].source = h.source
        return out

    @step
    def open(h, by, run, request):
        if h.policy:  # the application reads the request, and gives its terms back if they pass
            (first, last), h.mem.terms = R.dates(request), b""
            try:
                h.net.need("span of the dates", last - first <= h.policy[0])
                h.net.need("first date near the clock", abs(first - h.now) <= h.policy[1])
                h.mem.terms = request[:17 + request[16]]
            except Refused as e: h.net.refused.append(e.args[0])
        return Host.open(h, by, run, request)

    def approval(h, run, ctx, M):
        if h.net.keeps("request repeats the message"): return super().approval(run, ctx, M)
        h.net.base("application approves", mine := [a for a in h.mem.approved if a[0] == run])
        h.mem.approved.remove(mine[0])  # a request with no message gets the next words of the application
        return mine[0][1:]

    # Other uses of the identity key.
    @step
    def sign(h, ctx, M):
        h.net.need("context of vouches is reserved", ctx != b"nilas/vouch")
        h.net.need("context of the other set is reserved", ctx != b"nilas-87/vouch")
        return R.MLDSA_Sign(h.sk, M, ctx, h.rnd())
    @step
    def sign_mu(h, mu): h.net.need("no mu from outside", False); return sign_on(h.sk, mu, h.rnd())
    @step
    def sign_formatted(h, M): h.net.need("no formatted message from outside", False); return sign_on(h.sk, H(H(h.pk, 64) + M, 64), h.rnd())

    # The application names a key by its certificate or credential, and the host finds the run.
    @step
    def tie(h, by, run, cert):
        r = h.find(by, run)
        h.net.need("tie tests the vouches", Verifier(Net(0), r.lst.raw).check(cert))
        h.net.need("tie tests the statement", statement(r.lst, *fields(cert)) == statement(r.lst, r.S, r.pk, r.terms))
        vars(h.mem).setdefault("tied", {})[cert] = run
        return True
    @step
    def tie_root(h, by, run, rpk, cred):
        r, got = h.find(by, run), credential(rpk, cred)
        h.net.base("credential passes", got)
        h.net.need("tie tests the credential", got == (r.lst.lid, r.pk, r.terms))
        vars(h.mem).setdefault("tied", {})[cred] = run
        return True
    def approve_for(h, cert, ctx, M):
        if run := vars(h.mem).get("tied", {}).get(cert): h.approve(run, ctx, M)


class Signer(Verifier):
    """A verifier that is also the signer at place i."""
    def __init__(v, net, raw, i): super().__init__(net, raw); v.i = i
    @step
    def check(v, cert):
        if v.net.keeps("whole certificate"): return Verifier.check(v, cert)
        S, pk, terms = fields(cert)
        v.net.base("own vouch", stock(v.lst.key[v.i], statement(v.lst, S, pk, terms), cert[-3309 * len(S):][3309 * S.index(v.i):][:3309], R.VOUCH))
        return pk, terms


class Client:
    """A verifier of several lists, which checks each certificate once and keeps the key."""
    def __init__(v, net, raws, domain=DOMAIN): v.net, v.of, v.kept, v.rho = net, {x.lst.lid: x for x in (Verifier(net, raw) for raw in raws)}, {}, rho_of(domain)
    def place(v, lid, pk): return (lid, pk) if v.net.keeps("checked key kept with its list") else pk
    def learn(v, lid, cert):
        if got := v.of[lid].check(cert): v.kept[v.place(lid, got[0])] = got[1]
    @step
    def takes(v, lid, pk, now, ctx, M, sig):
        v.net.base("no such key", terms := v.kept.get(v.place(lid, pk)))
        v.net.need("rho of the deployment", pk[:32] == v.rho)
        v.net.base("dates", R.dates(terms)[0] <= now <= R.dates(terms)[1])
        return stock(pk, M, sig, ctx)


def credential(rpk, cred):
    """CheckCredential in the plain format."""
    end = 2016 + 17 + cred[2016 + 16]
    return cred[64:2016] != rpk and stock(rpk, cred[:end], cred[end:], ROOT) and (cred[:64], cred[64:2016], cred[2016:end])
def under_root(rpk, cred, lid, now, M, sig):
    got = cred and sig and credential(rpk, cred)
    return bool(got) and got[0] == lid and R.dates(got[2])[0] <= now <= R.dates(got[2])[1] and stock(got[1], M, sig)


class Approver:
    def __init__(a, net, longest=200, skew=60): a.net, a.sk, a.entry, a.marks, a.policy = net, R.KeyGen_internal(net.fresh(32)), {}, set(), (longest, skew); a.pk = a.sk.pk
    def hold(a, raw): v = Verifier(a.net, raw); a.entry[v.lst.lid] = v
    def retire(a, lid): a.marks.add(lid); del a.entry[lid]
    def backup(a): return dict(a.entry), set(a.marks)
    def restore(a, image): a.entry, a.marks = dict(image[0]), a.marks if a.net.keeps("marks outlive a restore") else set(image[1])
    @step
    def certify(a, lid, cert, now):
        a.net.base("list has a mark", lid not in a.marks)
        a.net.base("list is held", lid in a.entry)
        a.net.base("certificate passes", got := a.entry[lid].check(cert))
        first, last = R.dates(got[1])
        a.net.base("policy", last - first <= a.policy[0] and abs(first - now) <= a.policy[1] and len(got[1]) == 17)
        return (text := lid + got[0] + got[1]) + R.MLDSA_Sign(a.sk, text, ROOT, a.net.fresh(32))


class Wire:
    """The network. It sees all messages. up decides whether a request arrives, and down may change a reply with its tag."""
    def __init__(w, up=None, down=None): w.seen, w.up, w.down = [], up or (lambda *m: True), down or (lambda i, step, name, packet: packet)


class Link:
    def __init__(k, net, host, by): k.net, k.host, k.by, k.key, k.cache = net, host, by, net.fresh(32), {}
    def tag(k, head, reply): return H(k.key + (head if k.net.keeps("replies bound to requests") else b"") + reply, 32)
    def serve(k, head, step, *args):
        if head not in k.cache: k.cache[head] = getattr(k.host, step)(k.by, *args)
        return (reply := k.cache[head]) and (reply, k.tag(head, reply))


class Lead:
    def __init__(c, net, wire=None, by="lead"):
        c.net, c.wire, c.by, c.links, c.stock, c.named, c.aside, c.keys, c.now, c.once = net, wire or Wire(), by, {}, {}, [], set(), 0, None, net.fresh(32)

    def ask(c, g, i, step, *names, form=lambda: ()):
        """A request and its reply. A reply that is lost or fails its tag is asked for again, and then the party counts as silent."""
        link, body = c.links.setdefault(id(g.host[i]), Link(c.net, g.host[i], c.by)), form()
        for again in range(TRIES):
            if again and not c.net.keeps("a resend repeats the bytes"): body = form()
            head = repr((step, names, body)).encode()
            c.wire.seen.append((i, step, names, body))
            packet = c.wire.up(i, step, names) and link.serve(head, step, *names, *body)
            if packet := packet and c.wire.down(i, step, names, packet):
                c.wire.seen.append((i, step + " reply", names, packet[0]))
                if packet[1] == link.tag(head, packet[0]) or not c.net.keeps("authentic replies"): return packet[0]
                c.net.refused.append("tag of a reply")
        c.aside.add(i)
    def blame(c, i, why): c.named.append((i, why)); c.aside.add(i)
    def name(c, g): return c.by + ":" + g.name()
    def salt(c, kind): return c.net.fresh(32) if c.net.keeps("new salt for each " + kind) else c.once
    def shelf(c, g, i): return c.stock.setdefault((g.lst.lid, g.domain, i) if c.net.keeps("offers filed by list and domain") else i, [])
    def offer(c, g, i):
        if got := c.ask(g, i, "offer", run := c.name(g), form=lambda: (g.lst.lid, rho_of(g.domain))): c.shelf(g, i).append((run, got))
    def crash(c, taken):
        """A restart. The disk holds the offers that were in use."""
        c.stock = {} if c.net.keeps("new offers after a restart") else taken

    def key(c, g, S, terms=TERMS, upto=None):
        lst, c.keys = g.lst, c.keys + 1
        for i in S:
            if not c.shelf(g, i): c.offer(g, i)
        if not all(c.shelf(g, i) for i in S): return None
        run, offers = zip(*[c.shelf(g, i).pop(0) for i in S])
        def form():
            kid, a, total = key_sum(lst, S, offers, salt := c.salt("key"), terms)
            return kid, a, open_request(lst, S, [o[:64] for o in offers], salt, total, terms)
        kid, a, request = form()
        ops = [c.ask(g, i, "open", r, form=lambda sent=iter([request]): (next(sent, None) or form()[2],)) for i, r in list(zip(S, run))[:upto]]
        if upto or None in ops: return None
        for i, o, op in zip(S, offers, ops):
            if opens(lst, i, op)[0] != o[:64]: return c.blame(i, "opening")
        t = {i: X(e, unpack(o[64:], 23) - opens(lst, i, op)[1]) % Q for i, e, o, op in zip(S, a, offers, ops)}
        pk = key_of(g.domain, sum(t.values()))
        vouches = [c.ask(g, i, "finish", r, form=lambda: (b"".join(ops),)) for i, r in zip(S, run)]
        if None in vouches: return None
        for i, v in zip(S, vouches):
            if not stock(lst.key[i], statement(lst, S, pk, terms), v, R.VOUCH): return c.blame(i, "vouch")
        return Obj(g=g, S=S, run=dict(zip(S, run)), kid=kid, pk=pk, t=t, cert=certificate(lst, S, pk, terms, vouches), ledger=np.zeros(128, np.int64), open=[], dead=False)

    def adopt(c, k):
        """The record of a key from another coordinator."""
        return None if c.net.keeps("only the maker of a key serves it") else k

    def commit(c, k):
        early = None if c.net.keeps("salt hidden until the bodies are in") else c.salt("session")
        c.wire.seen.append((0, "salt", (), early))
        name = c.name(k.g)
        made = [c.ask(k.g, i, "commit", k.run[i], name) for i in k.S]
        return None if None in made else Obj(name=name, made=made, salt=early)

    def room(c, k):
        row, n = k.g.row, len(k.open)
        left = int(k.ledger.max()) + (R.WORST * n + 450 << 32) <= row.B << 32
        return left and (not c.net.keeps("test before a further reveal") or all(R.fits(k.ledger, s.e, n, row) for s in k.open if s.e is not None))

    def begin(c, k, M, ctx=b"", b=None):
        """Commit, Reveal and the tests on the openings. It gives the session, or None."""
        g, row, mu = k.g, k.g.row, R.mu_of(H(k.pk, 64), ctx, M)
        if not c.room(k): k.dead = not k.open; return None
        if not (b := b or c.commit(k)): return None
        F = [m[:64] for m in b.made]
        def form(salt): rot, total = nonce_sum(row, k.kid, mu, b.made, salt); return salt, rot, total, reveal_request(row, salt, F, total, ctx, M)
        salt, rot, total, request = form(b.salt or c.salt("session"))
        k.open.append(s := Obj(b=b, e=None, M=M, ctx=ctx))
        first = lambda i: iter([request] if c.net.keeps("equal requests") or i == k.S[0] else [])
        ops = [c.ask(g, i, "reveal", k.run[i], b.name, form=lambda sent=first(i): (next(sent, None) or form(c.salt("session"))[3],)) for i in k.S]
        if None in ops: return None
        for i, f, op in zip(k.S, F, ops):
            if unpads(k.kid, i, op, row)[0] != f: return c.blame(i, "opening")
        s.g, s.ops, s.ch = rot, ops, challenge(g.domain, row, k.kid, k.S, mu, salt, F, total, ops)[1]
        if not R.fits(k.ledger, e := R.Charge(s.ch[3]), len(k.open) - 1, row): k.dead = True; return None
        s.e = e
        return s

    def passes(c, k, s, j):
        row, i = k.g.row, k.S[j]
        R.CONFIG.domain = k.g.domain
        return R.TestResponse(s.z[j], s.g[j], unpack(s.b.made[j][64:], row.bw) - unpads(k.kid, i, s.ops[j], row)[1], s.ch[3], k.t[i], row)

    def end(c, k, s):
        """Answer and Combine. It gives the signature, or None."""
        replies = [c.ask(k.g, i, "answer", k.run[i], s.b.name, form=lambda: (b"".join(s.ops),)) for i in k.S]
        if None in replies: return None
        s.z, k.ledger = [response(z, k.g.row) for z in replies], k.ledger + s.e
        k.open.remove(s)
        out = R.Combine([z.copy() for z in s.z], k.pk, s.ch, k.S, lambda j: c.passes(k, s, j))
        return c.blame(out, "response") if isinstance(out, int) else out

    def session(c, k, M, ctx=b""):
        for i in k.S: k.g.host[i].approve(k.run[i], ctx, M)
        return (s := c.begin(k, M, ctx)) and c.end(k, s)

    def sign(c, g, M, tries=8):
        """Keys and sessions until a signature comes out. Parties that were set aside for silence return only if fewer than T are left."""
        for _ in range(tries):
            if not c.now or c.now.dead or c.aside & set(c.now.S):
                if len(set(g.host) - c.aside) < g.lst.T: c.aside, c.now = {i for i, _ in c.named}, None
                if len(free := sorted(set(g.host) - c.aside)) < g.lst.T: return None
                c.now = c.key(g, bytes(free[:g.lst.T]))
            if c.now and (sig := c.session(c.now, M)): return c.now.cert, sig


def sites(net, T=3, N=None, bad=(), kinds={}, **more):
    """A group of sites. kinds names the class of a corrupt host that an honest coordinator serves."""
    counts = more.pop("counts", False)
    return Group(net, T, N, hosts={i: kinds.get(i, Site)(net, counts) for i in range(1, (N or T) + 1) if i not in bad}, **more)
