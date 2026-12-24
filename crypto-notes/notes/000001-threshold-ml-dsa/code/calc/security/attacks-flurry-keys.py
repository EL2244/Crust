"""Attacks on the key generation, the tags and Enter of Flurry (specs/flurry.md, sections 4, 6 and 8), against the hosts of _flurry_rules.py.

Run: python3 attacks-flurry-keys.py   (about three minutes)

Unless a play says otherwise the list has five places and T = 3, places 1 and 2 and the coordinator are corrupt, and pair keys are drawn in place of the pairing.
A forgery is a signature on a message that no application approved, which OpenSSL takes under a key whose certificate passes on the list.
The tags on links, the test of the list at a request for an offer and the late sum are small models, whose controls hold by their definition.
Plays on budgets take B = 4,000 in place of the row's, or the value that they print, so that a ledger ends after some dozens or hundreds of sessions. Where the responses hold the same piece with no new one beside it, the judge sums the squared size of each answered challenge at each root. Where new pieces stand beside it, the judge takes the error of an estimate.
"""
from _flurry_pieces import *

FEW, ALL, SMALL = b(1, 2, 3), b(1, 2, 3, 4, 5), 4000
def offers(g, D, state): return [g.host[i].offer("lead", state) for i in D]
def mine(g, D, state): return {i: g.host[i].secret(state).op for i in D if i in g.bad}
def first_open(g, D, state, sent, who):
    """An Open on true digests and any sum. It gives the openings of these hosts."""
    request = open_request(g.lst, D, b"".join(o[:64] for o in sent), g.net.fresh(32), bytes(4416))
    return {i: (h.open("lead", state, request) or b"")[:48] for i, h in who.items()}
def won(g, p): return bool(p) and forged(g, p.cert, p.s1)


# ---- a planted key ----
def second_open(net):
    g = group(net)
    sent = offers(g, FEW, "k")
    return won(g, plant(g, FEW, "k", sent, mine(g, FEW, "k") | first_open(g, FEW, "k", sent, {3: g.host[3]})))


def late_sum(net):
    g = group(net)
    return won(g, plant(g, FEW, "k", offers(g, FEW, "k"), mine(g, FEW, "k"), late=True))


def own_digests(net):
    """No place is corrupt. The coordinator lists digests of its own at all places."""
    g = group(net, bad=())
    offers(g, FEW, "k")
    ops, (s1, t), salt = {i: net.fresh(48) for i in FEW}, own_key(net), net.fresh(32)
    F = b"".join(R.padded("share", g.lst.lid + b(i) + ops[i], 23)[0] for i in FEW)
    a = turn(kid := key_id(g.lst, FEW, F, salt, TERMS), FEW)
    total = pack((t + sum(X(e, pad_of(g.lst, i, ops[i])) for e, i in zip(a, FEW))) % Q, 23)
    replies = [g.host[i].open("lead", "k", open_request(g.lst, FEW, F, salt, total)) for i in FEW]
    if None in replies: return False
    done = [g.host[i].finish("lead", "k", b"".join(ops.values()) + to(i, FEW, [r[48:] for r in replies]) + pack(ZERO, 23)) for i in FEW]
    return forged(g, enc(FEW) + kid + key_of(DOMAIN, t) + TERMS + FEW + b"".join(d[:3309] for d in done), s1)


def read_opening(net, read):
    """The 48 bytes of the opening of party 3 are read once before Open."""
    g = group(net)
    sent = offers(g, FEW, "k")
    return won(g, plant(g, FEW, "k", sent, mine(g, FEW, "k") | ({3: g.host[3].secret("k").op} if read else {})))


def copied(net, bad, hit, plain):
    """The makers in hit are copied after Offer. The copies open on one request, and the processes on a second one with a false sum."""
    g = group(net, bad=bad, counts=not plain)
    sent = offers(g, FEW, "k")
    return won(g, plant(g, FEW, "k", sent, mine(g, FEW, "k") | first_open(g, FEW, "k", sent, {i: g.host[i].twin() for i in hit})))


def good_maker(seed):
    """Party 1 is corrupt, party 2 is copied and party 3 is good. The planted part does not sign, and with the piece of party 3 it does."""
    g = group(net := Net(seed), bad=(1,))
    sent = offers(g, FEW, "k")
    p = plant(g, FEW, "k", sent, mine(g, FEW, "k") | first_open(g, FEW, "k", sent, {2: g.host[2].twin()}))
    return not won(g, p) and forged(g, p.cert, p.s1 + X(p.a[2], point(net, g.lst, 3, sent[2], everything(g))))


def repeated(net, bad, same_epoch):
    """The honest makers restart after Open, and their seeds repeat. With the same epoch the offers return."""
    g, seed = group(net, bad=bad), {i: net.fresh() for i in FEW}
    hit = {i: g.host[i] for i in FEW if i not in bad}
    for i, h in hit.items(): h.source = lambda i=i: seed[i]
    old = first_open(g, FEW, "a", offers(g, FEW, "a"), hit)
    for h in hit.values(): h.start(h.mem.epoch + (not same_epoch))
    sent = offers(g, FEW, "b")
    return won(g, plant(g, FEW, "b", sent, mine(g, FEW, "b") | old))


def two_keys(net, plain):
    """No place is corrupt, and the coordinator lies. Party 3 is copied after Offer, and each branch opens under another key. Both certificates pass, on one piece."""
    g = group(net, bad=(), counts=not plain)
    sent = offers(g, FEW, "k")
    other, first = with_hosts(g, {3: g.host[3].twin()}, ()), g.key(FEW, offers=sent, state="k")
    other.host[3].mem.states["l"] = other.host[3].mem.states.pop("k")  # Group.key asks all makers under one name
    second = other.key(FEW, offers=offers(g, FEW[:2], "l") + sent[2:], state="l")
    return bool(first and second) and all(k.cert and g.verifier.check(k.cert) for k in (first, second)) and first.pk != second.pk and first.replies[2][:48] == second.replies[2][:48]


def finish_twice(net, plain):
    """Party 3 is copied after Open. Both branches finish, each with a whole ledger, on shares that differ by a known value."""
    g = group(net, counts=not plain)
    opened, keep = [], g.host[3].finish
    g.host[3].finish = lambda *a: opened.append(g.host[3].twin()) or keep(*a)
    k, shift = g.key(FEW), unpack(net.fresh(3680), 23) % Q
    twin = opened[0]
    del twin.finish
    if not twin.finish(k.by, k.at[3], k.finish[3][:-3680] + pack((unpack(k.e[3], 23) + shift) % Q, 23)): return False
    one, two = g.host[3].secret(k.at[3]), twin.secret(k.at[3])
    return same(two.share - one.share, shift) and (one.ledger + two.ledger == 2 * k.row.B << 32).all()


# ---- known sources ----
def known_nonces(net):
    """No host is taken over. The seeds of Commit are known, and one session is read on the links."""
    g = group(net, bad=())
    k, seed = g.key(), {i: net.fresh() for i in FEW}
    for i in FEW: g.host[i].source = lambda i=i: seed[i]
    s, y = g.session(k, FEW, b"m"), 0
    for i in FEW:
        (st := G("draw-nonce", seed[i] + k.kid + k.life[i] + u64(0))).read(48)
        y = y + X(s.g[i], Draw(st, k.row.uy1, L))
    return forged(g, k.cert, divide(sum(s.z.values()) - y, s.ch[3]))


def known_pieces(net):
    """No host is taken over. The seeds of Offer are known, with the epoch and the count."""
    g, seed, s1 = group(net, bad=()), {i: net.fresh() for i in FEW}, 0
    for i in FEW: g.host[i].source = lambda i=i: seed[i]
    k = g.key(FEW)
    for a, i in zip(k.a, FEW):
        (st := G("draw-share", seed[i] + g.lst.lid + b(i) + u64(1, 0))).read(48)
        s1 = s1 + X(a, Draw(st, F_.US1, L))
    return forged(g, k.cert, s1)


# ---- false dealings ----
def signs(g, k, S, mend=None):
    for _ in range(3):
        s = g.session(k, S, b"m")
        z = sum(s.z.values()) - (mul(s.ch[3], mend) if mend is not None else 0)
        if len(s.z) == len(S) and g.verifier.takes(k.cert, 150, b"", b"m", R.Combine([centre(z, Q)], k.pk, s.ch, b"", None)): return True
    return False


def veto(net, how, lies):
    """Only maker 1 is corrupt. It moves its padded points to a polynomial with another value at 0, or to one of degree T. All openings, tags and vouches pass."""
    g, d = group(net, bad=(1,)), unpack(net.fresh(3680), 23) % Q
    sent, places = offers(g, g.lst.all, "k"), free(1, g.lst)
    h = (lambda x: weights([0] + places, x)[0]) if how == "shift" else lambda x: x * (x - places[0]) * (x - places[1]) % Q
    if lies: sent[0] = sent[0][:4480] + b"".join(pack((unpack(e, 23) + h(j) * d) % Q, 23) for j, e in padded_points(g.lst, 1, sent[0]).items())
    k = g.key(offers=sent, state="k")
    error = lambda S: X(k.a[0], sum(w * h(j) % Q for w, j in zip(weights(S), S)) % Q * d % Q) if lies else None
    helped = all(signs(g, k, S, error(S)) for S in (b(1, 3, 4), b(1, 2, 5)))
    many = signs(g, k, b(2, 3, 4, 5)) == (how == "degree")
    return all(k.done.values()) and helped and many and not any(signs(g, k, S) for S in (b(3, 4, 5), b(2, 3, 4), b(2, 4, 5)))


# ---- names ----
def flipped(net, at):
    """Nobody is corrupt. The network changes one bit of a reply of party 3."""
    lead = Lead(group(net, bad=()), lambda where, i, r: (b(r[0][0] ^ 1) + r[0][1:], r[1]) if (where, i) == (at, 3) else r)
    lead.key(FEW)
    return lead.named == {3}


def late_vouch(net):
    """Nobody is corrupt. The network puts the true reply of party 3 to the Finish of an earlier key in place of the new one."""
    seen = []
    lead = Lead(group(net, bad=()), lambda where, i, r: (seen.append(r) or seen[0]) if (where, i) == ("finish", 3) else r)
    lead.key(FEW), lead.key(FEW)
    return lead.named == {3}


def newer_list(net):
    """Nobody is corrupt. Party 3 already serves a newer list of the same parties."""
    g = group(net, bad=())
    new = group(net, bad=(), hosts=g.host, not_after=1001)
    for i, h in g.host.items():
        if i != 3: h.supply(g.lst, i).start()
    (lead := Lead(g)).key(FEW)
    return g.host[3].lst is new.lst and lead.named == {3}


def false_tag(net, lies):
    """Maker 1 sends party 3 a false tag. Party 3 refuses Finish, while all openings and vouches that arrive are true."""
    g = group(net, bad=(1,))
    true = g.host[1].open
    g.host[1].open = lambda *a: (r := true(*a))[:-1] + b(r[-1] ^ lies)
    done = (lead := Lead(g)).key(FEW)
    return done[2] and not done[3] and not lead.named


# ---- one piece in many keys ----
def var(u): return 12.8 ** 2 * sum(x * x for x in u)
def noise(row): return var(row.uy2) + (Q / 2 ** row.bw) ** 2 / 12  # a nonce and its rounding
def promise(prior, nonce, B): return (1 / prior + B / (nonce - 4)) ** -0.5  # the proof's bound, at the variance of a nonce less 4


def relisted(g, first, last, h, how):
    """A new key of all five places. Makers 1, 2 and h give new offers. Party 3 and the other honest party p are not asked: the key lists the offer of 3 from the first key and that of p from the last one.
    The salt is drawn until the piece of p stands against that of 3 with the other sign than in the last key. Tags to h from 3 and p are junk, the tags of h to them, or their old tags on the same sum."""
    net, lst, state, p = g.net, g.lst, g.name(), 9 - h
    old = {3: first, p: last}
    sent = [old[i].offers[i - 1] if i in old else g.host[i].offer("lead", state) for i in ALL]
    F = b"".join(o[:64] for o in sent)
    while ((a := turn(kid := key_id(lst, ALL, F, salt := net.fresh(32), TERMS), ALL))[2] - a[p - 1] - last.a[2] + last.a[p - 1]) % 512 != 256: pass
    total = read(first.request, "set", (64,), 32, 4416, 64, "terms")[3] if how == "old" else pack(sum(X(e, unpack(o[64:4480], 23)) for e, o in zip(a, sent)) % Q, 23)
    replies = {i: old[i].replies[i - 1] if i in old else g.host[i].open("lead", state, open_request(lst, ALL, F, salt, total)) for i in ALL}
    back = dict(zip(ALL.replace(b(h), b""), cut(replies[h][48:], 32)))
    tags = [r[48:] if how == "old" or i not in old else back[i] * 4 if how == "back" else bytes(128) for i, r in replies.items()]
    ops, points = b"".join(r[:48] for r in replies.values()), [padded_points(lst, j, o) for j, o in zip(ALL, sent)]
    for i in (1, 2, h): g.host[i].finish("lead", state, ops + to(i, ALL, tags) + pack(sum((X(x, unpack(d[i], 23)) for x, d in zip(a, points) if i in d), ZERO) % Q, 23))
    pk = key_of(g.domain, unpack(total, 23) - sum(X(e, pad_of(lst, i, op)) for e, i, op in zip(a, ALL, cut(ops, 48))))
    return Obj(by="lead", D=ALL, kid=kid, pk=pk, terms=TERMS, row=lst.row(ALL), a=a, offers=sent, replies=list(replies.values()), at={i: state for i in ALL})


def chain(net, how, count, B):
    """All five make a key and spend it. Then parties 5 and 4 in turn spend their slices of further keys that list the piece of party 3.
    After each key it gives the sessions so far, the error of the best linear estimate of the second part of this piece, and the deviation that the estimate predicts."""
    g, A, unit, out = group(net, B=B), A_of(DOMAIN), np.eye(256, dtype=np.int64)[0], []
    k = first = g.key()
    image = lambda k, j: (unpack(k.offers[j - 1][64:4480], 23) - pad_of(g.lst, j, k.replies[j - 1][:48])) % Q
    second = lambda k, j, known: centre(image(k, j) - matvec(A, point(net, g.lst, j, k.offers[j - 1], known)), Q)
    P, top, number, n = np.tile(np.eye(count + 3, dtype=complex) / var(F_.US2), (256, 1, 1)), np.zeros((256, count + 3, K), complex), {3: 0, 4: 1, 5: 2}, 0
    for turn_ in range(count + 1):
        if turn_: k, number[h] = relisted(g, first, k, h := 4 + turn_ % 2, how), turn_ + 2
        if sessions := sum((drain(g, k, i, cap=5000) for i in ((h,) if turn_ else (3, 4, 5))), []):
            t, own, seen = sum(X(a, image(k, j)) for a, j in zip(k.a, ALL)) % Q, sum(X(k.a[j - 1], second(k, j, held(g))) for j in g.bad), 0
            for s in sessions:
                i, c = s.S[2], s.ch[3]
                w = Dec((unpack(s.c.made[2][64:], k.row.bw) - unpads(k.kid, i, s.ops[96:], k.row)[1]) % (1 << k.row.bw), k.row.bw)
                z = g.unmask(k, s, i) + sum(mul(c, x * g.host[j].secret(k.at[j]).share % Q) for x, j in zip(weights(s.S), g.bad))
                seen = seen + np.conj(at_roots(c)) * at_roots(centre(X(s.g[i], w) + mul(c, t) - matvec(A, z) - mul(c, own), Q))
            r = np.zeros((256, count + 3), complex)  # the rotations of the hidden pieces of this key, at each root
            for place, at in number.items(): r[:, at] = at_roots(X(k.a[place - 1], unit))
            P, top = P + np.einsum("ra,rb,r->rab", r.conj(), r, leak(sessions) / noise(k.row)), top + np.einsum("ra,pr->rap", r.conj(), seen) / noise(k.row)
        error = from_roots(np.einsum("rb,rbp->pr", (C := np.linalg.inv(P))[:, 0], top)) - second(first, 3, everything(g))
        out.append((n := n + len(sessions), float(np.sqrt((error ** 2).mean())), float(np.sqrt(C[:, 0, 0].real.mean()))))
    return out
def budgets_add(net, how): return chain(net, how, 12, 8000)[-1][1] < promise(var(F_.US2), var(row_of(ALL).uy2), 8000)


def by_law(prior, nonce, B, count):
    """The deviation that this chain predicts at one root if each slice is spent whole."""
    P = np.eye(count + 3) / prior
    for n in range(count + 1):
        r = np.zeros(count + 3)
        r[[0, 1, 2] if n == 0 else [0, n + 2]] = 1
        if n: r[n + 1 if n > 1 else 1] = -1
        P = P + np.outer(r, r) * (B / 3 if n else B) / nonce
    return np.linalg.inv(P)[0, 0] ** 0.5


def gift_elsewhere(net):
    """Party 3 has spent its ledger. Its states under new keys give their ledgers to new states under the first key."""
    g = group(net, B=SMALL)
    k = g.key(FEW)
    share = g.host[3].secret(k.at[3]).share
    out = drain(g, k, 3, share)
    for _ in range(3):
        other = g.key(FEW)
        hand_over(g, k, 3, g.host[3], other.at[3], g.enter(k, 3))
        out += drain(g, k, 3, share)
    return leak(out).max() > SMALL


def confirm_back(net):
    """A gated key. Party 3 binds a request that party 4 never saw, and gets its own tag back as that of party 4. Its opening leaves in the clear."""
    g, S = group(net, bad=(1,)), b(1, 3, 4)
    k = g.key(terms=GATED)
    c = g.commit(k, S)
    mu, _, request = g.request(k, S, c, b"", b"m")
    (h := g.host[3]).approve(k.at[3], b"", b"m")
    h.reveal(k.by, k.at[3], c.name, request, b"", b"m")
    cd = G("content", k.kid + mu + c.lab + request).read(64)
    op = h.disclose(k.by, k.at[3], c.name, confirm(net, g.host[1].mem.K[3], cd, 1, 3) + h.confirm(k.by, k.at[3], c.name)[32:])
    return bool(op) and unpads(k.kid, 3, op, k.row, c.lab)[0] == c.made[1][:64]


# ---- Enter ----
def entered(g, k, request):
    """A new state of party 3 on this request, funded by the state that made the key k."""
    state, k.at = k.at[3], k.at | {3: g.name()}
    inv = g.host[3].enter(k.by, k.at[3], request + g.net.fresh(32))
    return inv and hand_over(g, k, 3, g.host[3], state, inv)


def false_key(net):
    """Enter takes a public key that no Finish formed. The party then helps to sign under it."""
    g = group(net)
    k, (d1, dt) = g.key(FEW), own_key(net)
    t = sum(X(a, unpack(o[64:4480], 23) - pad_of(g.lst, i, r[:48])) for a, i, o, r in zip(k.a, FEW, k.offers, k.replies))
    true, k.pk = k.pk, key_of(DOMAIN, t + dt)
    if not entered(g, k, k.enter[3].replace(true, k.pk)): return False
    for c in g.bad: g.host[c].secret(k.at[c]).pk = k.pk
    for _ in range(3):
        s = g.session(k, FEW, b"m")
        if (sig := R.Combine([centre(sum(s.z.values()) + mul(s.ch[3], d1), Q)], k.pk, s.ch, b"", None)) and stock(k.pk, b"m", sig): return True


def false_form(net):
    """Enter takes plain terms for a gated key. The party then opens a nonce in the clear."""
    g = group(net)
    k = g.key(FEW, GATED)
    if not entered(g, k, k.enter[3].replace(k.pk + GATED, k.pk + TERMS)): return False
    k.terms = TERMS
    s = g.session(k, FEW, b"m")
    return bool(s) and unpads(k.kid, 3, s.replies[2], k.row)[0] == s.c.made[2][:64]


def other_piece(net, how):
    """The first key is spent. New keys are made, and party 3 enters each on the dealings of the first, so that their budgets are spent on its piece."""
    g = group(net, B=SMALL)
    k = g.key(FEW)
    out = drain(g, k, 3, share := g.host[3].secret(k.at[3]).share)
    for _ in range(3):
        sent, salt = offers(g, FEW, state := g.name()), net.fresh(32)
        while how == "name" and turn(key_id(g.lst, FEW, b"".join(o[:64] for o in sent), salt, TERMS), FEW)[2] != k.a[2]: salt = net.fresh(32)
        new = g.key(FEW, salt=salt, offers=sent, state=state)
        if how == "name":  # the same share under the new name: the rotation of party 3 is equal, and e makes up for the others
            e = unpack(k.e[3], 23) + sum(X(k.a[j - 1], d := deal(net, g.host[j].mem.K[3], g.lst.lid, j, 3, k.offers[j - 1][:64])) - X(new.a[j - 1], d) for j in g.bad)
            keep, want = k.done[3][3309:], share
        else:  # the old dealings under the new rotations, with the tag of the new key
            e = sum((X(a, unpack(d[3], 23)) for a, j, o in zip(new.a, FEW, k.offers) if 3 in (d := padded_points(g.lst, j, o))), ZERO)
            keep, want = new.done[3][3309:], value_at(g, k, everything(g), 3, new.a)
        if entered(g, new, enc(FEW) + new.kid + new.pk + TERMS + k.F + pack(e % Q, 23) + keep): out += drain(g, new, 3, want)
    return leak(out).max() > SMALL


def of(f, *a): return lambda net, *more: f(net, *a, *more)
COPY = ("a copy", "the same at hosts that keep the count")
check("the hosts give the bytes of the vector file", vectors())
check("honest runs sign for the stock verifier", honest())
table([
    ("a second Open lets a late sum cancel the honest piece: forgery", "one open", second_open),
    ("a sum that comes after the openings does the same", "the sum is fixed at open", late_sum),
    ("a coordinator alone lists digests of its own, and forges", "own digest at open", own_digests),
    ("one read of an opening before Open lets a false sum cancel the honest piece: forgery", ("read", "not read"), read_opening),
    ("a copy after Offer beside two corrupt makers: a planted key", COPY, of(copied, (1, 2), (3,))),
    ("copies of all makers after Offer: a planted key, by the coordinator alone", COPY, of(copied, (), (1, 2, 3))),
    ("a repeated offer beside two corrupt makers: a planted key", ("seed and epoch repeat", "a new epoch"), of(repeated, (1, 2))),
    ("repeated offers of all makers: a planted key, by the coordinator alone", ("seed and epoch repeat", "a new epoch"), of(repeated, ())),
    ("a copy after Offer tags a second key, and both certificates pass on one piece", COPY, two_keys),
    ("a second Finish gives a second ledger, and a share that differs by a known value", COPY, finish_twice),
    ("known seeds of Commit give the key in one session, with no host taken over", "own key in the draw", known_nonces),
    ("known seeds of Offer give the key with no session", "own key in the draw", known_pieces),
    ("a dealing with another value at 0 signs only where its maker helps", ("false points", "true points"), of(veto, "shift")),
    ("a dealing of degree T signs where its maker helps or four sign, and fails for three others", ("false points", "true points"), of(veto, "degree")),
    ("one changed bit of an opening names an honest maker", "replies are authentic", of(flipped, "open")),
    ("one changed bit of a vouch names an honest maker", "replies are authentic", of(flipped, "finish")),
    ("a vouch for an earlier key names an honest maker", "replies are bound to their requests", late_vouch),
    ("a maker on another list is named", "a request for an offer names the list, own list at open", newer_list),
    ("a false tag makes an honest maker refuse, and no opening or vouch is false", ("a false tag", "a true tag"), false_tag),
    ("one piece enters 13 keys, and at B = 8,000 the error of an estimate of its second part falls under the promise of one budget", "agreement tags", of(budgets_add, "junk")),
    ("the same, by a tag that returns to its sender", "agreement names both places", of(budgets_add, "back")),
    ("the same, by a tag that counts under another key", "agreement names the key", of(budgets_add, "old")),
    ("a gift counts under another key, and the leak passes B", "gift names the key", gift_elsewhere),
    ("a tag of the slow path returns to its sender, and frees the opening", "confirmation names both places", confirm_back),
    ("Enter accepts a false public key", "keep names the statement", false_key),
    ("Enter accepts plain terms for a gated key", "keep names the statement", false_form),
    ("Enter accepts the share of another key under a new name, and the leak passes B", "keep names the statement", of(other_piece, "name")),
    ("Enter accepts dealings of another key, and the leak passes B", "keep names the digests, keep names the share", of(other_piece, "digests")),
])
check("beside a good maker the planted part does not sign, and with the piece of this maker it does", all(good_maker(s) for s in range(3)))
row, B, jobs = row_of(ALL), 30000, [(0, ()), (0, ("agreement tags",)), (1, ("agreement tags",))]
def run(job): return chain(Net(*job), "junk", 6, B)
with multiprocessing.get_context("fork").Pool(3) as pool: found = pool.map(run, jobs, 1)
for (seed, drop), got in zip(jobs, found):
    bound = promise(var(F_.US2), var(row.uy2), B)
    check("B = %d, %s: after 0, 2, 4 and 6 more keys (%d sessions in all) the error in the second part of the piece is %s, by the law %s; the budget promises %.1f"
          % (B, "without agreement tags, seed %d" % seed if drop else "under all rules", got[-1][0], ", ".join("%.1f" % x[1] for x in got[::2]), ", ".join("%.1f" % x[2] for x in got[::2]), bound),
          all(abs(error / law - 1) < 0.06 for _, error, law in got) and (got[-1][1] < bound) == bool(drop))
for name, prior, nonce, seen in (("first", var(F_.US1), var(row.uy1), var(row.uy1)), ("second", var(F_.US2), var(row.uy2), noise(row))):
    step_ = by_law(prior, seen, row.B, 60) ** -2 - by_law(prior, seen, row.B, 59) ** -2
    print("scaled by the law to the budget of the row, %s part: %d more spent keys pass the promise of %.1f, each key then adds the leak of %.2f B, and about %d keys give an error of 1/7, at which nearly all values round to the true ones"
          % (name, next(n for n in range(60) if by_law(prior, seen, row.B, n) < promise(prior, nonce, row.B)), promise(prior, nonce, row.B), step_ * seen / row.B, round(49 / step_, -2)))
end()
