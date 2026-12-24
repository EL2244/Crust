"""Attacks on the sessions of Nilas (specs/nilas.md, sections 5 and 7), against the parties of _nilas_rules.py.

Run: python3 attacks-nilas-signing.py   (under a minute)

Three signers sign at threshold 3, and the coordinator is the adversary. "Beside two" means that signers 2 and 3 are corrupt too. Applications approve the messages that a play names, and never the message of a forgery.
A row either drops named rules, with the same move under all rules as its control, or grants an event outside the model, with the same move without it as its control.
A copy is a second process on the memory of the first. A return sets the memory of a process back. Neither is read. A forgery passes CheckCertificate and OpenSSL's verifier.
"""
from _nilas_rules import *


def start(net, bad=(2, 3), cls=Host, counts=False, **row):
    g = Group(net, 3, hosts={i: cls(net, counts) for i in (1, 2, 3) if i not in bad}, **row)
    return g, g.key()
def with_own(k, *shares): return None if any(s is None for s in shares) else sum(shares) + sum(k.own.values())
def bound(g, k, b, M, mu=None, total=None, F=None, **extra):
    """A request on the commitments b that all honest signers get, with their approval of M. It gives what the coordinator then holds."""
    x = Obj(mu=mu or R.mu_of(H(k.pk, 64), b"", M), salt=g.net.fresh(32), F=F or [m[:64] for m in b.made])
    x.g = spin(k.kid, x.mu, x.salt, x.F)
    x.total = total(x) if total else sum(X(e, unpack(m[64:], g.row.bw)) for e, m in zip(x.g, b.made))
    for h in g.host.values(): h.approve(k.run, b"", M)
    x.ops = [b.own[i].op if i in b.own else g.host[i].reveal(k.by, k.run, b.name, reveal_request(g.row, x.salt, x.F, x.total, b"", M), **extra) for i in k.S]
    return x
def answers(g, k, b, x, **extra): return {i: z and response(z, g.row) for i, h in g.host.items() for z in [h.answer(k.by, k.run, b.name, b"".join(x.ops), **extra)]}
def fits(g, k, b, x, z, c, op):
    """The public test of section 5: z answers the challenge c on the nonce of signer 1."""
    return z is not None and R.TestResponse(z, x.g[0], unpack(b.made[0][64:], g.row.bw) - unpads(k.kid, 1, op, g.row)[1], c, k.t[1], g.row)


# ---- the party forms mu, pk and c itself ----
def picks_message(net):
    """Nobody is corrupt. The request holds the approved message, and beside it mu of another one."""
    g, k = start(net, ())
    mu = R.mu_of(H(k.pk, 64), b"", GOAL)
    for _ in range(3):
        b, salt = g.commit(k), net.fresh(32)
        F, (_, total) = [m[:64] for m in b.made], nonce_sum(g.row, k.kid, mu, b.made, salt)
        for h in g.host.values(): h.approve(k.run, b"", b"approved")
        ops = [h.reveal(k.by, k.run, b.name, reveal_request(g.row, salt, F, total, b"", b"approved"), mu) for h in g.host.values()]
        z = [response(h.answer(k.by, k.run, b.name, b"".join(ops)), g.row) for h in g.host.values()]
        if g.verifier.takes(k.cert, 150, b"", GOAL, R.Combine(z, k.pk, challenge(DOMAIN, g.row, k.kid, k.S, mu, salt, F, total, ops)[1], b"", None)): return True


def picks_challenge(net):
    """Nobody is corrupt. With the openings the coordinator sends the hash of another message on the same high part."""
    g, k = start(net, ())
    for _ in range(3):
        x = bound(g, k, b := g.commit(k), b"approved")
        kappa, w1, _, _ = challenge(DOMAIN, g.row, k.kid, k.S, x.mu, x.salt, x.F, x.total, x.ops)[1]
        ctilde = H(R.mu_of(H(k.pk, 64), b"", GOAL) + pack(w1, 4), 48)
        z = list(answers(g, k, b, x, ctilde=ctilde).values())
        if g.verifier.takes(k.cert, 150, b"", GOAL, R.Combine(z, k.pk, (kappa, w1, ctilde, R.SampleInBall(ctilde)), b"", None)): return True


def picks_key(net):
    """Nobody is corrupt. With the openings of Finish the coordinator sends a key of its own."""
    g, S = Group(net, 3), bytes([1, 2, 3])
    offers = [h.offer("lead", "k", g.lst.lid, rho_of(DOMAIN)) for h in g.host.values()]
    _, _, total = key_sum(g.lst, S, offers, salt := net.fresh(32))
    ops = b"".join(h.open("lead", "k", open_request(g.lst, S, [o[:64] for o in offers], salt, total)) for h in g.host.values())
    pk = key_of(DOMAIN, (mine := own_share(net, g.lst, 1)).t)
    return forged(g, certificate(g.lst, S, pk, TERMS, [h.finish("lead", "k", ops, pk) for h in g.host.values()]), mine.s1)


# ---- a step takes its state before it replies ----
class Late(Host):
    """A host that keeps the bound nonce of each Reveal that passes, under the name of its request. With the rule dropped it takes the nonce only after the reply, so one more request finds it."""
    late = ()
    def reveal(h, by, run, name, request, slot):
        pool = h.nonces(h.mem.runs[run])
        unbound = copy.copy(pool.get(name))
        if op := super().reveal(by, run, name, request):
            pool[slot, "bound"] = pool.pop((name, "bound"))
            if not h.net.keeps("nonce taken before the reply") and name not in h.late: pool[name], h.late = unbound, (*h.late, name)
        return op


def two_reveals(net):
    """Beside two. A second request for one nonce comes right after the reply to the first, and both are answered later."""
    g, k = start(net, cls=Late)
    b, seen = g.commit(k), []
    for M in (b"one", b"two"): seen.append(x := bound(g, k, b, M, slot=M)); x.slot = M
    if None in seen[1].ops: return False
    for x in seen:
        x.c, x.z = challenge(DOMAIN, g.row, k.kid, k.S, x.mu, x.salt, x.F, x.total, x.ops)[1][3], {1: response(g.host[1].answer(k.by, k.run, x.slot, b"".join(x.ops)), g.row)}
        x.g = dict(zip(k.S, x.g))
    return forged(g, k.cert, with_own(k, share_from(*seen, 1)))


def two_opens(net):
    """Beside two. The first Open shows the pad of the offer, and the sum of the second cancels the honest share."""
    g, S = Group(net, 3, bad=(2, 3)), bytes([1, 2, 3])
    h, mine = g.host[1], [own_share(net, g.lst, i) for i in (2, 3)]
    F = [h.offer("lead", "k", g.lst.lid, rho_of(DOMAIN))[:64]] + [x.offer[:64] for x in mine]
    op = h.open("lead", "k", open_request(g.lst, S, F, net.fresh(32), np.zeros((K, 256), np.int64)))
    a = turn(R.key_id(g.lst, S, F, salt := net.fresh(32), TERMS), 3)
    total = mine[0].t + sum(X(e, pad) for e, pad in zip(a, [opens(g.lst, 1, op)[1]] + [x.pad for x in mine]))
    h.open("lead", "k", open_request(g.lst, S, F, salt, total))
    pk = key_of(DOMAIN, mine[0].t)
    return forged(g, certificate(g.lst, S, pk, TERMS, [h.finish("lead", "k", op + mine[0].op + mine[1].op)] + [g.vouch(i, S, pk) for i in (2, 3)]), mine[0].s1)


# ---- approvals ----
def spent_twice(net):
    """Nobody is corrupt. Each application approves the message once, and the coordinator holds two signatures on it."""
    g, k = start(net, ())
    sigs = {s.sig for n in range(4) if (s := g.session(k, b"pay once", approve=n == 0))}
    return sum(g.verifier.takes(k.cert, 150, b"", b"pay once", s) for s in sigs) > 1


def other_key(net):
    """Nobody is corrupt. Approvals that were given to the runs of one key are spent under a second key."""
    g, k = start(net, ())
    second = g.key()
    for _ in range(3):
        for h in g.host.values(): h.approve(k.run, b"", b"for the first key")
        if (s := g.session(second, b"for the first key", approve=False)) and g.verifier.takes(second.cert, 150, b"", b"for the first key", s.sig): return True


# ---- the challenge stays open until the honest opening leaves ----
def chosen(g, k, M):
    """A high part that is fixed ahead, its challenge, and a vector in the middle of its cells, where steering takes the first offset."""
    w1 = unpack(g.net.fresh(768), 4)
    return R.SampleInBall(H(R.mu_of(H(k.pk, 64), b"", M) + pack(w1, 4), 48)), Enc((w1 * 2 * R.GAMMA2 - A_of(DOMAIN)[:, 0]) % Q, g.row.bw)


def read_ahead(what):
    def play(net, event):
        """Beside two. One read before Reveal shows the opening, or the vector under the pad, and a false sum sets the challenge."""
        g, k = start(net)
        c, w = chosen(g, k, b"approved")
        b = g.commit(k)
        op = g.host[1].secret(k.run).nonces[b.name].op if event else net.fresh(48)
        read = op if what == "opening" else unpack(b.made[0][64:], g.row.bw) - unpads(k.kid, 1, op, g.row)[1]
        pad = unpads(k.kid, 1, read, g.row)[1] if what == "opening" else unpack(b.made[0][64:], g.row.bw) - read
        x = bound(g, k, b, b"approved", total=lambda x: w + sum(X(e, p) for e, p in zip(x.g, [pad, b.own[2].pad, b.own[3].pad])))
        return fits(g, k, b, x, answers(g, k, b, x)[1], c, x.ops[0])
    return play


def foreign_digest(net):
    """Beside two. The request lists a commitment of the adversary at the honest place, so the challenge is fixed before the party commits."""
    g, k = start(net)
    (c, w), mine = chosen(g, k, b"approved"), own_nonce(net, g.row, k.kid, 1)
    b = g.commit(k)
    x = bound(g, k, b, b"approved", F=[mine.made[:64]] + [m[:64] for m in b.made[1:]], total=lambda x: w + sum(X(e, p) for e, p in zip(x.g, [mine.pad, b.own[2].pad, b.own[3].pad])))
    op, x.ops[0] = x.ops[0], mine.op
    return op is not None and fits(g, k, b, x, answers(g, k, b, x)[1], c, op)


def late_opening(net):
    """Beside two. After the honest opening, signer 3 tries other openings until the hash of the challenge begins with a byte of zero."""
    g, k = start(net)
    x = bound(g, k, b := g.commit(k), b"approved")
    while (ch := challenge(DOMAIN, g.row, k.kid, k.S, x.mu, x.salt, x.F, x.total, x.ops)[1])[2][0] or x.ops[2] == b.own[3].op: x.ops[2] = net.fresh(48)
    return fits(g, k, b, x, answers(g, k, b, x)[1], ch[3], x.ops[0])


# ---- copies and returns ----
def again(g, k, who, n=b""):
    """All sign once. Then the processes in who(), which are taken after Commit, get a second request, beside the old openings of the others."""
    b = g.commit(k)
    second = who()
    one = g.session(k, b"one" + n, b=b)
    return one, g.session(k, b"two" + n, b=b, who=second, ops=one.ops)
def copies(g, places, event): return lambda: {i: g.host[i].twin() if event else g.host[i] for i in places}


def copy_beside_two(net, event):
    g, k = start(net)
    return forged(g, k.cert, with_own(k, share_from(*again(g, k, copies(g, [1], event)), 1)))
def all_copied(net, event):
    g, k = start(net, ())
    one, two = again(g, k, copies(g, [1, 2, 3] if event else [1, 2], True))
    return forged(g, k.cert, sum(s for i in k.S if (s := share_from(one, two, i)) is not None))
def one_copied(net, event):
    g, k = start(net, ())
    return same(share_from(*again(g, k, copies(g, [1], event)), 1), g.host[1].secret(k.run).s1)
def in_turn(net, event):
    g, k = start(net, ())
    return forged(g, k.cert, sum(s for i in k.S if (s := share_from(*again(g, k, copies(g, [i], event or i < 3), bytes([i])), i)) is not None))


def returned(g, k, back):
    b, h = g.commit(k), g.host[1]
    image = h.snapshot()
    one = g.session(k, b"one", b=b)
    back(h, image, k, b)
    return forged(g, k.cert, with_own(k, share_from(one, g.session(k, b"two", b=b), 1)))
def set_back(h, image, k, b): h.restore(image)
def started_again(h, image, k, b):
    """A new process on the same disk, with a fresh source, is sent all requests of the old run again."""
    h.restart(), h.offer(k.by, k.run, h.lst.lid, rho_of(DOMAIN)), h.open(k.by, k.run, k.request), h.finish(k.by, k.run, b"".join(k.ops)), h.commit(k.by, k.run, b.name)
def memory_returns(net, event): return returned(*start(net), set_back if event else started_again)
def counted(net): return returned(*start(net, counts=True), set_back)
def answered_again(net, event):
    """The count does not cover Answer. After a return to a state past Reveal the bound nonce answers again, with the same bytes."""
    g, k = start(net, counts=True)
    x = bound(g, k, b := g.commit(k), b"one")
    image, z = g.host[1].snapshot(), answers(g, k, b, x)[1]
    if event: g.host[1].restore(image)
    return same(answers(g, k, b, x)[1], z)


# ---- sources of seeds ----
def two_sessions(g, k, between=lambda: None):
    one = g.session(k, b"one")
    between()
    return forged(g, k.cert, with_own(k, share_from(one, g.session(k, b"two"), 1)))


def known_seed(net):
    """Beside two. The adversary knows each seed of Commit, forms the nonce and divides one response."""
    g, k = start(net)
    seed = net.fresh()
    g.host[1].source = lambda: seed
    s, st = g.session(k, b"one"), G("draw-nonce", seed + k.kid + struct.pack("<I", 0))
    st.read(48)
    return forged(g, k.cert, with_own(k, divide(s.z[1] - X(s.g[1], Draw(st, g.row.uy1, L)), s.c)))


def stuck_seed(net):
    """Beside two. The source gives the same unknown bytes at each Commit."""
    g, k = start(net)
    g.host[1].source = lambda seed=net.fresh(): seed
    return two_sessions(g, k)


def seed_returns(net, event):
    """Beside two. Memory returns to a state with no open nonce, and the source gives its bytes again or new ones."""
    g, k = start(net)
    h, image, seed = g.host[1], g.host[1].snapshot(), net.fresh()
    h.source = lambda: seed if event else net.fresh()
    return two_sessions(g, k, lambda: h.restore(image))


check("the hosts give the bytes of the vector file", vectors())
check("honest runs sign for the stock verifier", honest())
table([
    ("the coordinator alone picks the message: a forgery", "mu formed", picks_message),
    ("the coordinator alone picks the challenge: a forgery", "challenge formed", picks_challenge),
    ("the coordinator alone picks the key: a forgery", "key formed", picks_key),
    ("two Reveals pass on one nonce: a forgery beside two", "nonce taken before the reply", two_reveals),
    ("two Opens pass on one offer: a planted key and a forgery beside two", "one open", two_opens),
    ("one approval gives two signatures", "approval serves once", spent_twice),
    ("an approval for one key is spent under another", "approval names the run", other_key),
    ("a challenge chosen ahead is answered, beside two", ("the opening of a nonce is read", "no read"), read_ahead("opening")),
    ("a challenge chosen ahead is answered, beside two", ("the vector under its pad is read", "no read"), read_ahead("vector")),
    ("a challenge chosen ahead is answered, beside two", "own digest at reveal", foreign_digest),
    ("a challenge picked after the honest opening is answered, beside two", "openings match at answer", late_opening),
    ("two challenges on one nonce: a forgery beside two", ("a copy after Commit", "no copy"), copy_beside_two),
    ("a forgery from the messages, nobody corrupt", ("all three are copied after Commit", "two are copied, one is good"), all_copied),
    ("the coordinator alone reads a share by old openings", ("one copy after Commit", "no copy"), one_copied),
    ("a forgery from copies in three sessions, nobody corrupt", ("each signer is copied once", "signer 3 is never copied"), in_turn),
    ("two challenges on one nonce: a forgery beside two", ("memory returns after Commit", "a restart from the disk and a replay of the old requests"), memory_returns),
    ("the same return at a host with a store of counts", "count at reveal", counted),
    ("at such a host a revealed nonce answers again, with the same response", ("memory returns after Reveal", "no return"), answered_again),
    ("a known seed gives the nonce: a forgery from one response, beside two", "hedge in the draw", known_seed),
    ("a stuck source repeats the nonce: a forgery beside two", "counter in the draw", stuck_seed),
    ("the nonce comes back: a forgery beside two", ("memory and source return before Commit", "memory returns, the source is fresh"), seed_returns),
])
end()
