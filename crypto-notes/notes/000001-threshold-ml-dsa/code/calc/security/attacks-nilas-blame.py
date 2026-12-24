"""Attacks on blame and progress in Nilas (specs/nilas.md, sections 4, 5 and 7): an honest coordinator names or sets aside an honest party, or sessions fail with no name.

Run: python3 attacks-nilas-blame.py   (about four minutes)

The parties and the coordinator are those of _nilas_rules.py and _nilas_lead.py, at the sizes of ML-DSA-65. Unless a play says otherwise T = 3, the coordinator and all signers are honest, and the adversary is the network, a second requester or a slip of an application.
Named means that the coordinator takes an honest party for a cheater. Silent means that it sets an honest party aside after three tries with no valid reply.
"""
from _nilas_lead import *

S3, OTHER = bytes([1, 2, 3]), bytes([7] * 32)
def named(c, i): return any(j == i for j, _ in c.named)
def silent(c, i): return i in c.aside and not named(c, i)
def begin(net, wire=None, **more): g, c = sites(net, **more), Lead(net, wire); return g, c, c.key(g, S3)
def approve(g, k, *messages):
    for i in k.S:
        for M in messages: g.host[i].approve(k.run[i], b"", M)


# ---- what the request carries ----
def other_order(net):
    """Two sessions overlap, and all approve both messages. The application of party 2 gives them in the other order."""
    g, c, k = begin(net)
    for i in S3:
        for M in (b"two", b"one") if i == 2 else (b"one", b"two"): g.host[i].approve(k.run[i], b"", M)
    for s, M in [(c.begin(k, M), M) for M in (b"one", b"two")]: c.end(k, s)
    return named(c, 2)
def other_message(net):
    """The application of party 2 approves another message than the coordinator's."""
    g, c, k = begin(net)
    for i in S3: g.host[i].approve(k.run[i], b"", b"other" if i == 2 else b"one")
    if s := c.begin(k, b"one"): c.end(k, s)
    return named(c, 2)
def other_terms(net):
    """The application of party 2 holds terms that end one unit later."""
    g, c = sites(net), Lead(net)
    g.host[2].mem.terms = struct.pack("<QQB", 100, 201, 0)
    c.key(g, S3)
    return named(c, 2)
def moved_list(net):
    """The application of party 2 has moved to a list with a later last date, and the coordinator asks on the first."""
    g, c = sites(net), Lead(net)
    g.host[2].supply(read_list(net, write_list(3, list(g.lst.key.values()), 1001)), 2)
    c.key(g, S3)
    return named(c, 2)
def mixed_stock(what):
    """The coordinator serves two lists, or two domains of one list, with the same parties. An offer of party 2 for the first is in stock when it makes a key on the second."""
    def play(net):
        g, c = sites(net), Lead(net)
        c.offer(g, 2)
        c.key(Group(net, 3, hosts=g.host, **({"not_after": 1001} if what == "list" else {"domain": OTHER})), S3)
        return named(c, 2)
    return play


# ---- the links ----
def flip(step, byte=0, bit=1):
    """The network changes one bit of the first reply of party 2 at this step."""
    def play(net):
        done = []
        def down(i, at, names, packet):
            if (i, at) != (2, step) or done: return packet
            done.append(1)
            return packet[0][:byte] + bytes([packet[0][byte] ^ bit]) + packet[0][byte + 1:], packet[1]
        g, c, k = begin(net, Wire(down=down))
        if k: c.session(k, b"one")
        return named(c, 2)
    return play
def swapped(net):
    """The network delivers the response of party 2 in a first session, with its true tag, once more as its response in a second one."""
    old = []
    def down(i, at, names, packet):
        if (i, at) != (2, "answer"): return packet
        old.append(packet)
        return old[0] if len(old) == 2 else packet
    g, c, k = begin(net, Wire(down=down))
    c.session(k, b"one"), c.session(k, b"two")
    return named(c, 2)
def resent(lost, gain):
    """The network drops the first request of Reveal to party 2, or its first reply."""
    def play(net):
        n = []
        once_ = lambda i, at: (i, at) == (2, "reveal") and not n and not n.append(1)
        wire = Wire(up=lambda i, at, names: not once_(i, at)) if lost == "request" else Wire(down=lambda i, at, names, packet: None if once_(i, at) else packet)
        g, c, k = begin(net, wire)
        c.session(k, b"one")
        return gain(c, 2)
    return play
def unequal(net): g, c, k = begin(net); c.session(k, b"one"); return named(c, 2)
def crashed(net):
    """The coordinator stops after its Open has reached party 1, and starts again."""
    g, c = sites(net), Lead(net)
    for i in S3: c.offer(g, i)
    disk = copy.deepcopy(c.stock)
    c.key(g, S3, upto=1)
    c.crash(disk)
    c.key(g, S3)
    return silent(c, 1)


# ---- other requesters and other runs ----
def stranger(step, own):
    """A second requester reads the names on the links. It sends party 1 a false request for a nonce of the coordinator's run, to that run or to a run of its own."""
    def play(net):
        g, c, k = begin(net)
        run = k.run[1]
        if own: run = Group(net, 3, hosts={1: g.host[1]}, not_after=1001).key(by="stranger").run
        approve(g, k, b"one")
        b = c.commit(k)
        by = "stranger"
        if step == "reveal": g.host[1].reveal(by, run, b.name, bytes(5000))
        if s := c.begin(k, b"one", b=b):
            if step == "answer": g.host[1].answer(by, run, b.name, bytes(144))
            c.end(k, s)
        r = g.host[1].secret(k.run[1])
        return silent(c, 1) and (step == "reveal" or r.revealed - r.answered == 1)
    return play


def squatted(net):
    """A second requester asks party 1 for an offer under the next name of the coordinator."""
    g, c = sites(net), Lead(net)
    g.host[1].offer("stranger", "lead:n1", g.lst.lid, rho_of(g.domain))
    c.key(g, S3)
    return silent(c, 1)


class Machine:
    """One machine serves several parties, and files each run at Finish. A request names list, place, kid and key."""
    def __init__(m, net): m.net, m.filed = net, {}
    def seat(m, h):
        m_finish, place = h.finish, lambda r: (r.lst.lid, r.i, r.kid) if m.net.keeps("filed by kid") else r.pk
        def finish(by, run, ops):
            out = m_finish(by, run, ops)
            m.filed[place(h.mem.runs[run])], h.named = (h, run), place(h.mem.runs[run])
            return out
        h.finish = finish
        for step_ in ("commit", "reveal", "answer"):
            setattr(h, step_, lambda by, run, *a, f=getattr(Site, step_): f(m.filed[h.named][0], by, m.filed[h.named][1], *a))
def replaced(net):
    """Parties 1 and 2 run on one machine and make one key."""
    g, c, m = sites(net), Lead(net), Machine(net)
    for i in (1, 2): m.seat(g.host[i])
    k = c.key(g, S3)
    return not c.session(k, b"one") and bool(c.aside)


def overtaken(net):
    """The budget is 2,900 units here, so two sessions may be open on a new key. The second Reveal reaches the parties before the first Answer. Up to 400 keys wait for a challenge that charges over 498 units at a root."""
    for _ in range(400):
        g, c, k = begin(net, B=2900)
        approve(g, k, b"one", b"two")
        one = c.begin(k, b"one")
        if one.e.max() > 498 << 32:
            c.begin(k, b"two")
            c.end(k, one)
            return silent(c, 1)


# ---- corrupt signers ----
class Liar(Site):
    """Its responses are false."""
    def answer(h, by, run, name, ops): z = Site.answer(h, by, run, name, ops); return bytes([z[0] ^ 1]) + z[1:]
def adopted(net):
    """Party 3 and the first coordinator are corrupt. An honest coordinator takes over the key, on a record with a false public share of party 1."""
    g = sites(net, kinds={3: Liar})
    k, c = Lead(net).key(g, S3), Lead(net, by="second")
    k.t[1] = (k.t[1] + 5000) % Q
    c.session(c.adopt(k) or c.key(g, S3), b"one")
    return named(c, 1)
def outsider(net, lies):
    """Replies are not signed. The public test is run again on the responses that the coordinator shows, one of which it has changed."""
    g, c, k = begin(net)
    approve(g, k, b"one")
    c.end(k, s := c.begin(k, b"one"))
    s.z[0][0, 0] += lies
    return not c.passes(k, s, 0)


class Quiet(Site):
    """It answers once under each key, and is then silent."""
    def commit(h, by, run, name): return None if h.mem.runs[run].made else Site.commit(h, by, run, name)
def keys_for(N, messages=6):
    net = Net(N)
    g, c = sites(net, 3, N, kinds={3: Quiet}), Lead(net)
    signs = lambda M: (got := c.sign(g, M)) and g.verifier.takes(got[0], 150, b"", M, got[1])
    return all(signs(b"m%d" % n) for n in range(messages)), c.keys
def lost(net, gone):
    """Party 3 restarts. No session passes, and the judge cannot sign with the two shares that are left."""
    g, c, k = begin(net)
    if gone: g.host[3].restart()
    return not any(c.session(k, b"one") for _ in range(3)) and not forged(g, k.cert, sum(h.secret(k.run[i]).s1 for i, h in g.host.items() if k.run[i] in h.mem.runs))


class Aligned(Site):
    """One of T - 1 cheaters. It reads the links, sends its offer and its commitments after those of party 1, and turns a common vector back by the rotation that it expects.
    The vector is the second part of its share (s2), or the first part of its nonce with steps of the grid of Enc (y1, grid). All other parts are zero.
    For nonces it knows the message when it commits. For shares it knows the signer set and the terms when it offers, which are those of the last key."""
    keys, first, salt = 0, bytes(32), bytes(32)  # first is the salt of the last Open, and salt that of the last Reveal
    def last(h, what): return next(m[3][:64] for m in reversed(h.wire.seen) if m[:2] == (1, what))
    def offer(h, by, run, lid, rho):
        T, h.keys = h.lst.T, h.keys + 1
        op = lambda i: H(h.common + bytes([h.keys, i]), 48)
        F = [h.last("offer reply")] + [opens(h.lst, i, op(i))[0] for i in range(2, T + 1)]
        back = -turn(R.key_id(h.lst, bytes(range(1, T + 1)), F, h.first, TERMS), T)[h.i - 1] % 512
        h.op = op(h.i)
        cm, pad = opens(h.lst, h.i, h.op)
        return cm + pack((X(back, h.s2) + pad) % Q, 23)
    def open(h, by, run, request): h.request, h.first = request[17:], request[17 + 65 * h.lst.T:][:32]; return h.op
    def finish(h, by, run, ops):
        T, r = h.lst.T, h.request
        S, F = r[:T], R.digests(r[T:65 * T])
        h.kid = R.key_id(h.lst, S, F, h.first, TERMS)
        h.t = open_sum(h.net, "", "share", h.lst.lid, S, F, ops, turn(h.kid, T), unpack(r[-4416:], 23), 0)
        h.key = key_of(h.domain, h.t)
        return R.MLDSA_Sign(h.sk, statement(h.lst, S, h.key, TERMS), R.VOUCH, h.rnd())
    def commit(h, by, run, name):
        row, T = h.lst.row, h.lst.T
        op = lambda i: H(h.common + name.encode() + bytes([i]), 48)
        F = [h.last("commit reply")] + [unpads(h.kid, i, op(i), row)[0] for i in range(2, T + 1)]
        salt = next(m[3] for m in reversed(h.wire.seen) if m[1] == "salt") or h.salt  # the salt that came with this request, or else the last one seen
        back = -spin(h.kid, R.mu_of(H(h.key, 64), b"", h.message), salt, F)[h.i - 1] % 512
        h.y, h.opening = X(back, h.y1), op(h.i)
        cm, pad = unpads(h.kid, h.i, h.opening, row)
        return cm + pack((Enc(matvec(A_of(h.domain), h.y), row.bw) + X(back, h.grid) + pad) % (1 << row.bw), row.bw)
    def reveal(h, by, run, name, request):
        sent = request[32 + 64 * h.lst.T + 192 * h.lst.row.bw + 1:]
        h.salt, h.g = request[:32], spin(h.kid, R.mu_of(H(h.key, 64), b"", sent), request[:32], R.digests(request[32:32 + 64 * h.lst.T]))[h.i - 1]
        return h.opening
    def answer(h, by, run, name, ops): return pack((X(h.g, h.y) + (1 << h.lst.row.bz - 1)) % (1 << h.lst.row.bz), h.lst.row.bz)


def steps(net, row, t):
    """A short common y1, so that the rounding errors of all cheaters agree, and steps of the grid up to the bound on the norm, chosen along t0 on its 15 strongest roots."""
    v = at_roots(R.Power2Round(t)[1].astype(float))
    power, keep = (abs(v) ** 2).sum(0), np.zeros(256)
    keep[np.argsort(-power)[:30]] = 1
    wave = from_roots(v * keep / np.sqrt(power))
    u = matvec(A_of(DOMAIN), y1 := Draw(stream(net), (1,), L))
    e = centre(Dec(Enc(u, row.bw), row.bw) - u, Q)
    flip_ = np.where(e > 0, -1, 1)
    far = e + flip_ * Q / (1 << row.bw)
    cost = (abs(far) + 2) ** 2 - e ** 2
    order = np.argsort(-(abs(far) - abs(e) + 2 * wave / np.sqrt((wave ** 2).mean()) * (far - e)) / (cost + 1e6), axis=None, kind="stable")
    take, grid = order[np.cumsum(cost.ravel()[order]) <= row.enorm ** 2 - ((abs(e) + 2) ** 2).sum()], np.zeros(K * 256, np.int64)
    grid[take] = flip_.ravel()[take]
    return y1, grid.reshape(K, 256)
def spoiled(net, T, kind, sessions):
    """The number of sessions that fail, or -10,000 if anyone is named or set aside. One key and one session go first, which show their salts.
    spikes: five values of the largest size in each polynomial of z. steps: as above. share: one value in each polynomial of s2, at 0.9 of the bound on the norm, with a new message in each session. blind: spikes, with a new message in each session."""
    g, c, S = sites(net, T, kinds={i: Aligned for i in range(2, T + 1)}), Lead(net), bytes(range(1, T + 1))
    zero, common, bad = lambda n: np.zeros((n, 256), np.int64), net.fresh(32), [g.host[i] for i in S[1:]]
    for h in bad: vars(h).update(wire=c.wire, common=common, message=b"m", s2=zero(K), y1=zero(L), grid=zero(K))
    k = c.key(g, S)
    c.session(k, b"m")
    shape = steps(net, g.row, bad[0].t) if kind == "steps" else None
    for h in bad:
        if kind in ("spikes", "blind"): h.y1[:, :5] = g.row.zsup
        if kind == "steps": h.y1, h.grid = shape
        if kind == "share": h.s2[:, 0] = int(0.9 * g.row.enorm / 294 ** 0.5)
    if kind == "share": k = c.key(g, S)
    failed = sum(not c.session(k, b"m%d" % n if kind in ("share", "blind") else b"m") for n in range(sessions))
    return -10000 if c.aside else failed
def always(T, kind="spikes"): return lambda net: spoiled(net, T, kind, 12) == 12
def rate(job): T, kind, drop, seed = job; return spoiled(Net(seed, drop), T, kind, 50)


def answered_after(job):
    """T = 17 on its row, with party 1 honest. The coordinator drops this many sessions after Reveal. It gives the sessions that party 1 answers afterwards, up to its first refusal."""
    dropped, seed = job
    g = sites(net := Net(seed), 17, bad=range(2, 18))
    k, n = g.key(), 0
    for _ in range(dropped):
        g.host[1].approve(k.run, b"", b"m")
        made = g.host[1].commit(k.by, k.run, name := g.name())
        g.host[1].reveal(k.by, k.run, name, reveal_request(g.row, net.fresh(32), [made[:64]] * 17, np.zeros((K, 256), np.int64), b"", b"m"))
    while 1 in g.session(k, b"m").z: n += 1
    return n


check("honest runs end with nobody named or set aside", all((c.session(k, b"a") or c.session(k, b"a")) and not c.aside and not c.named for _, c, k in [begin(Net(s)) for s in range(3)]))
table([
    ("two messages meet two requests in the other order: named", "request repeats the message", other_order),
    ("another message at one application: named", "request repeats the message", other_message),
    ("other terms at one application: named", "request repeats the terms", other_terms),
    ("an offer on another list than the coordinator asked for: named", "offer names list and domain", moved_list),
    ("an offer of another list from stock: named", "offers filed by list and domain", mixed_stock("list")),
    ("an offer of another domain from stock: named", "offers filed by list and domain", mixed_stock("domain")),
    ("one changed high bit in the body of an offer: named at the first response", "authentic replies", flip("offer", 66, 32)),
    ("one changed bit in an opening: named", "authentic replies", flip("open")),
    ("one changed bit in a vouch: named", "authentic replies", flip("finish")),
    ("one changed bit in a response: named", "authentic replies", flip("answer")),
    ("a true response of another session: named", "replies bound to requests", swapped),
    ("each request of a round has a salt of its own: named", "equal requests", unequal),
    ("a lost request is sent again on a new salt: named", "a resend repeats the bytes", resent("request", named)),
    ("a lost reply is asked for again on a new salt: silent", "a resend repeats the bytes", resent("reply", silent)),
    ("a coordinator goes on with old offers after a restart: silent", "new offers after a restart", crashed),
    ("a second requester burns a nonce before Reveal: silent", "own requester", stranger("reveal", False)),
    ("a second requester burns a bound nonce, which holds 2,402 units for good: silent", "own requester", stranger("answer", False)),
    ("the same through a run of its own: silent", "nonces stay with their run, names are scoped to the requester", stranger("answer", True)),
    ("a second requester takes the next name of the coordinator: silent", "names are scoped to the requester", squatted),
    ("the run of one party replaces that of another on one machine: no signature, and an honest party is set aside", "filed by kid", replaced),
    ("a Reveal overtakes an Answer on a budget of 2,900 units and a challenge over 498, and the parties refuse: silent", "test before a further reveal", overtaken),
    ("a coordinator that did not make the key: named", "only the maker of a key serves it, own requester", adopted),
    ("the public test fails on an honest response as the coordinator shows it", ("coordinator lies", "coordinator is true"), outsider),
    ("one signer is lost: the key signs no more", ("with the restart", "with no restart"), lost),
    ("T = 5, four cheaters know salt and message at Commit: 12 of 12 sessions fail with no name", "new salt for each session", always(5)),
    ("T = 5, the salt is shown before the bodies are in, and the message is known: the same", "salt hidden until the bodies are in", always(5)),
    ("T = 17, sixteen cheaters know salt and message at Commit: the same", "new salt for each session", always(17)),
    ("T = 17, sixteen cheaters know salt, signer set and terms of the key at Offer: the same", "new salt for each key", always(17, "share")),
])
CELLS = [(3, "steps", "session", 24), (4, "steps", "session", 24), (5, "share", "key", 4), (9, "share", "key", 4), (5, "spikes", "session", 2), (17, "spikes", "session", 2), (17, "share", "key", 2)]
with multiprocessing.get_context("fork").Pool(4) as pool:
    for T, kind, salt, keys in CELLS:
        bad, good = [pool.map(rate, [(T, kind, drop, s) for s in range(keys)], 1) for drop in (["new salt for each " + salt], [])]
        check("T = %d, %s, %s known: %d of %d sessions fail with no name without: new salt for each %s | under all rules: %d" % (T, kind, "message" if salt == "session" else "set and terms", sum(bad), 50 * keys, salt, sum(good)),
              min(bad + good) >= 0 and 3 * sum(good) < sum(bad))
    blind = pool.map(rate, [(T, "blind", ["new salt for each session"], s) for T in (5, 17) for s in range(2)], 1)
    check("control, spikes with the message not known at Commit: %d of 100 sessions fail at T = 5 and %d at T = 17 without: new salt for each session" % (sum(blind[:2]), sum(blind[2:])), 0 <= min(blind) and sum(blind) < 6)
    after = [pool.map(answered_after, [(n, s) for s in range(runs)], 1) for n, runs in ((46, 4), (47, 4), (48, 48), (49, 4))]
short = {T: R.GAMMA1 - R.BETA - (T - 1) * next(r for r in R.ROWS if T <= r.Tmax).zsup for T in range(2, 129)}
check("T - 1 aligned values of the largest size pass the bound on z for each T from 6 on, and stay under it by %d at T = 5 and %d at T = 4" % (short[5], short[4]), all((x < 0) == (T > 5) for T, x in short.items()))
check("T = 17: after 46, 47, 48 and 49 dropped sessions the honest signer answers %s more, in 4, 4, 48 and 4 runs" % ", ".join("%d to %d" % (min(x), max(x)) for x in after), min(after[1]) > 20 and max(after[2]) < 3 and max(after[3]) == 0)
for N in (3, 4): done, keys = keys_for(N); check("3 of %d, one cheater falls silent after each signature: %d keys for 6 messages" % (N, keys), done and keys == (6 if N == 3 else 2))
end()
