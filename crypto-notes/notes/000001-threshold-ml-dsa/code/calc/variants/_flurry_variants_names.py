"""Plays for flurry_variants_inputs.py: identifiable abort, on an ideal proof system."""
from _flurry_variants_spot import *

FOUR = (1, 2, 4, 5)
def session(w, k, S=LONE, **more): z = w.reveal(k, S, **more); return z if z.ops and w.answer(z) else None
def share_of(w, z, y, v=None):  # the share of party 1, the only honest signer, from its response and its nonce
    return scaled(pow(lag(z.S, 1), -1, Q), divide(w.strip(z, 1, z.z[1]) - R.X(z.g[1], y), z.c))
def true_bare(z, i): p, life = z.site[i]; return p.bare(p.states[life], p.history[z.cm[i]])  # read only to judge a play
def near(x, y, room=8): return R.size(R.centre(x - y, Q)) <= room


# ---- audits of tokens ----
def audited(net, how):
    w, k = lone(net, LN, counted=how in ("first", "last", "life")); p, life = k.site[1]
    other = w.enter(k, 1, p)[1] if how == "life" else life
    made = p.commit(by=w.by, life=life, ask=None); was = p.copy()
    ask = lambda p: p.audit(by=w.by, life=other, cm=made[:64])
    seed = ask(p) if how in ("again", "first", "life", "key") else None
    if how == "key":  # the reply holds the own key, which gives the own point of the dealing
        x, K = k.x[1], seed[64:96] or bytes(32)
        return w.pieces(k, {1: rebuilt(w, x, theirs(w, x) | {1: subkey(net, K, w.lst.lid, 1, 1, x[:64], 1)})})
    z = session(w, k, made={1: made}, sites={1: (was if how in ("first", "life") else p, life)})
    seed = seed or ask(was if how == "last" else p)
    return bool(z and seed) and w.whole(k, 1, share_of(w, z, nonce(k.row, k.kid, 1, seed)[1]))
def wild(net, how):  # party 5 draws its nonces from another seed than it can show, eight times
    w, told = World(net, LN, (5,)), {}
    lead = Lead(w, told.__setitem__); k = lead.key(); bad = []
    def lie(*true):
        if how == "told" and told.get(5): return true
        bad.append(1)
        return nonce(k.row, k.kid, 5, net.rng.bytes(64))
    w.P[5].lie = dict(nonce=lie)
    while len(bad) < 8 and lead.token(k, 5): pass
    return not lead.named
def unheard(net):  # the reply of honest party 2 to an audit is lost
    w = World(net, LN); lead = Lead(w); k = lead.key(); w.P[2].audit = lambda **m: None
    while lead.token(k, 2): pass
    return 2 in lead.named


# ---- masks and copies. Parties 1 and 2 are honest and share one hidden mask. ----
def copies(w, z, i=1): return [w.strip(z, i, z.z[i])] + [w.strip(z, i, F.below_q(w.ask(z, i, "copies", l=l)), l) for l in (1, 2, 3)]
def known_part(w, z):  # the part of the response of party 1 that the corrupt shares fix
    nodes = [0, *sorted(w.C)]
    return R.mul(z.c, scaled(lag(z.S, 1), sum(scaled(int(x), w.share(z.k, c)) for x, c in list(zip(F.lagrange(nodes, 1), nodes))[1:]) % Q)) % Q
def unmask(net, how):
    """True if the response of party 1, or the difference of two, shows within 8 in each coefficient."""
    w, k = lone(net, LN, ALL); z = session(w, k, FOUR); v, A = copies(w, z), [wide(net, k.kid, z.bd, l) for l in range(4)]
    if how == "matrix": return near(np.rint(R.centre(v[1] - v[0] - 4 * known_part(w, z), Q) / 4).astype(np.int64) + known_part(w, z), true_bare(z, 1))
    d, M = [(v[l] - SCALE[l] * v[0]) % Q for l in (1, 2, 3)], [(A[l] - SCALE[l] * A[0]) % Q for l in (1, 2, 3)]
    if how in ("twice", "request"):
        y = session(w, k, FOUR, M=b"two"); u, A2 = copies(w, y), [wide(net, k.kid, y.bd, l) for l in range(4)]
        if how == "twice": return near(v[0] - u[0], true_bare(z, 1) - true_bare(y, 1))
        d, M = [(d[l - 1] - u[l] + SCALE[l] * u[0]) % Q for l in (1, 2, 3)], [(M[l - 1] - A2[l] + SCALE[l] * A2[0]) % Q for l in (1, 2, 3)]
    if how == "public": n = [noise(net, b"", z.bd, l, 1, 2) for l in range(4)]; d = [(d[l - 1] - n[l] + SCALE[l] * n[0]) % Q for l in (1, 2, 3)]
    if how == "copy": d, M = ([((1 - SCALE[l]) * t[0] - (1 - SCALE[1]) * t[l - 1]) % Q for l in (2, 3)] for t in (d, M))
    return near(v[0] - times(A[0], solve(np.concatenate(M)[:9], np.concatenate(d)[:9])), true_bare(z, 1))
def scales(net):  # one copy at two scales
    w, k = lone(net, LN, ALL); z = session(w, k, FOUR)
    one, two = (w.strip(z, i, F.below_q(w.ask(z, i, "copies", l=1, scale=i)), 1) for i in (1, 2))
    return near(2 * (w.strip(z, 1, z.z[1]) + w.strip(z, 2, z.z[2])) - one - two, true_bare(z, 1), 0)
def resummed(net):  # a copy on a request with another sum
    w, k = lone(net, LN); z = session(w, k); y = copy.copy(z)
    y.sent = (*z.sent[:3], net.rng.bytes(len(z.sent[3]))); y.request = F.enc(z.S) + b"".join(y.sent[1:]); w.opened(y, z.ops)
    v = w.strip(y, 1, F.below_q(w.ask(z, 1, "copies", l=1, request=y.request, ops=z.ops)), 1)
    return w.whole(k, 1, scaled(pow(lag(z.S, 1), -1, Q), divide(scaled(pow(5, -1, Q), v) - w.strip(z, 1, z.z[1]), y.c - z.c)))
def across(net, what):  # the answered token of one key is used on the state of another
    w, k = lone(net, LN); x = w.key(LONE); z = session(w, k); y = copy.copy(z); y.k = x
    got = w.ask(z, 1, what, site=x.site[1], **({"l": 1} if what == "copies" else {}))
    if what == "prove" or not got: return leaked(w, x)
    gap = scaled(pow(lag(z.S, 1), -1, Q), divide(scaled(pow(5, -1, Q), w.strip(y, 1, F.below_q(got), 1)) - w.strip(z, 1, z.z[1]), z.c))
    return near(gap, x.site[1][0].states[x.site[1][1]].share - k.site[1][0].states[k.site[1][1]].share, 0)  # read only to judge
def many(net): w, k = lone(net, LN, ALL); z = session(w, k, FOUR); return len({w.ask(z, 1, "copies", l=l) for l in range(1, 9)} - {None}) > 3
def orders(net): w = World(net, LN); return not w.signs(w.key(), (1, 2, 3))


# ---- proofs ----
def leaked(w, k):  # the key from a witness that the proof system has shown
    for x in getattr(w.net, "shown", []):
        if len(x) == 3 and w.pieces(k, {1: x[0]}): return True
        if len(x) == 5 and w.whole(k, 1, (F.below_q(k.e[1]) + sum(R.X(k.a[j], pad(x[2][j])) for j in k.D)) % Q): return True
def told(net, how):
    w = World(net, LN, (4, 5), source=SAME if how in ("known", "stuck") else None); x = w.offer(1)
    k = w.key(LONE, offers={1: x}, told={1: shifted(w, x)} if how == "open" else None)
    for M in (b"one", b"two"):
        z = session(w, k, M=M)
        for _ in range(2): w.ask(z, 1, "prove", **({"told": dict.fromkeys(k.D, bytes(1472))} if how == "prove" else {}))
    return leaked(w, k)
def tails(net):  # Prove after each Answer
    w, k = lone(net, LN)
    while (z := session(w, k)) and not getattr(net, "shown", 0): w.ask(z, 1, "prove")
    return leaked(w, k)
def loose(net):  # a shifted point for party 2, under the commitment that 2 matches, with bits that are no bits
    d = np.zeros((14, 256), np.int64); d[:5] = Q // 3
    def fit(x): x[2][2:7] -= Q // 3; x[2][:2] = (x[2][:2] + times(B1, d)) % Q
    w, lead, k = kept(net, lambda w: cheat(w, "first", {}) | dict(bits=fit))
    return bool(k) and not lead.named and not w.signs(k, (1, 2, 3))
def moved_nonce(net, part):  # party 5 answers and proves with another nonce under its commitment, or commits to a long one
    w = World(net, LN, (5,)); lead = Lead(w); k = lead.key(); d = np.full((5, 256), 60000 if part == 2 else 600000)
    if part == 1: w.P[5].lie = dict(nonce=lambda op, y1, y2, *_: (op, y1 + d, y2, *committed(k.row, k.kid, 5, op, y1 + d, y2))); lead.coin = lambda n: 0
    z = lead.begin(k, (1, 2, 5)); n = w.P[5].bound[z.cm[5]]
    if part == 2: n.y1, n.y2 = n.y1 + d, R.centre(n.y2 - R.matvec(R.ExpandA(R.rho()), d), Q)
    return lead.end(z) is False and not lead.named
def forked(net):  # after a failed session party 5 sends false copies at Copy and true ones at Prove
    w = World(net, LN, (5,)); lead = Lead(w); k = lead.key(); w.P[5].lie = dict(copy=lambda z: bytes(3680)); w.combine = lambda z: False
    return lead.sign(k, (1, 2, 5)) is False and not lead.named
def deniers(net):  # parties 4 and 5 each deny the commitment of one honest dealer
    w = World(net, LN, (4, 5)); lead = Lead(w)
    for c, v in ((4, 1), (5, 2)): w.P[c].match = lambda real=w.P[c].match, v=v, **m: bytes(32) if m["dealer"] == v else real(**m)
    return not lead.key() and not lead.named
def other_c(net):  # party 5 answers and proves on another challenge
    w = World(net, LN, (5,)); lead = Lead(w); k = lead.key(); w.P[5].ball = lambda c: -c
    return lead.sign(k, (1, 2, 5)) is False and not lead.named
def other_op(net):  # party 5 pads its body for another opening, and proves on that one
    def lie(w):
        mask = lambda op: R.padded("share", w.lst.lid + b(5) + op, 23)[1]
        return dict(op=bytes(48), offer=lambda o, n: n == 1 and setattr(o, "x", o.cm + R.pack((F.below_q(o.body) - mask(o.op) + mask(bytes(48))) % Q, 23) + o.x[4480:]))
    w, lead, k = kept(net, lie)
    return bool(k) and not lead.named and not w.signs(k, (1, 2, 3)) and not w.signs(k, (1, 2, 5))
def kept(net, lie, link=()):  # party 5 falsifies the first of two offers, stays silent if this one is to be shown, and gets new batches
    w = World(net, LN, (5,)); lead = Lead(w); vet, w.link = lead.vet, link
    w.P[5].lie = lie(w) | dict(show=lambda got, keep: whole(got, keep) if keep == 1 else None)
    lead.vet = lambda i: vet(i) if i != 5 else next(filter(None, (vet(5) for _ in range(40))))
    return w, lead, lead.key()
def framed(net, link=()):  # bits for party 2 from a false subkey, under a commitment and a proof that fit them
    w, lead, k = kept(net, lambda w: dict(keys=lambda o, n: n == 1 and o.keys.update({2: bytes(32)})), link)
    if k and len(k.D) == N: lead.sign(k, (1, 2, 3))
    return 2 in lead.named
def slipped(net):
    w, lead, k = kept(net, lambda w: cheat(w, "first", {}))
    return bool(k) and not lead.named and not w.signs(k, (1, 2, 3))
def spoiler(net):  # party 5 sends a false response and proves the true one
    w = World(net, LN, (5,)); lead = Lead(w); k = lead.key(); w.P[5].lie = dict(z=lambda z: bytes(3680))
    return lead.sign(k, (1, 2, 5)) is False and not lead.named
def few(net):  # party 2 opens under another name of the key, and T others are to vouch
    w = World(net, LN, (4, 5)); real = w.P[2].open
    w.P[2].open = lambda request, **m: real(request=F.flip(request, 1 + 65 * N), **m)
    k = w.key()
    return bool(k) and certified(net, LN, k, LONE)


TABLE_C = [
    ("Audit takes the token", "Audit takes the token: a session on the shown nonce, a forgery", [play(audited, "again")]),
    ("Audit refuses a bound token, Reveal erases the seed", "both rules on bound tokens: an audit after Answer, a forgery", [play(audited, "after")]),
    ("Audit shows only the seed", "Audit shows only the seed of the token: the own key shows, a forgery", [play(audited, "key")]),
    ("count at Audit", "the count at Audit: a return after the audit, or to before Reveal, a forgery", [play(audited, "first"), play(audited, "last")]),
    ("key and life at Audit", "key and life at Audit: the count of another life is raised, a forgery", [play(audited, "life")]),
    ("key and life at Audit", "key and life at Audit: a second requester ends a session", [play(neighbour, "audit")]),
    ("an empty Audit names nobody", "an empty reply to Audit names nobody: an honest signer is named", [unheard]),
    ("audit after the digest", "the choice of audits comes after the digest: eight nonces that no shown seed gives pass with no name", [play(wild, "told")]),
    ("audited seed is tested", "the audited seed is tested: the same", [play(wild, "blind")]),
] + [(r, "%s: a response of one of two honest signers shows within 8" % t, [play(unmask, h)]) for r, t, h in (
    ("noise in the mask", "noise in the mask", "none"), ("pair key in n", "the pair key in n", "public"), ("copy in n", "the number of the copy in n", "copy"),
    ("request in n", "the request in n", "request"), ("copy in A", "the number of the copy in A'", "matrix"))] + [
    ("request in A", "the request in A': the difference of two responses shows within 8", [play(unmask, "twice")]),
    ("scale is formed", "the scale is formed: a response of one of two honest signers shows", [scales]),
    ("Copy reads the token", "Copy reads request and challenge from the token: a forgery", [resummed]),
    ("key and life at Copy", "key and life at Copy: the difference of the shares of two keys shows", [play(across, "copies")]),
    ("key and life at Prove", "key and life at Prove: a false statement, a forgery", [play(across, "prove")]),
    ("number of the copy", "the range of the number of a copy: more than three copies leave", [many]),
    ("bits of the lower place", "the bits of the lower place: honest signers cannot sign", [orders]),
    ("statement at Open", "the statement at Open is formed: a forgery", [play(told, "open")]),
    ("statement at Prove", "the statement at Prove is formed: a forgery", [play(told, "prove")]),
    ("own key in the tape", "the own key in the tape, on a known source: a forgery", [play(told, "known")]),
    ("statement in the tape", "the statement in the tape, on a source that repeats: a forgery", [play(told, "stuck")]),
    ("ranges hold all values", "ranges that hold all values, with four deviations in their place: an honest statement is false, a forgery", [tails]),
    ("bits are bits", "bits are 0 or 1: a false dealing passes, and three honest makers cannot sign", [loose]),
    ("range of y1", "the range of the first part of the nonce: a spoiled session has no name", [play(moved_nonce, 1)]),
    ("range of y2", "the range of the second part: the same", [play(moved_nonce, 2)]),
    ("statement holds the first copies", "the statement holds the first copies: false copies have no name", [forked]),
    ("each pair matches", "each pair matches: the proof of an honest signer fails, and it is named", [framed]),
    ("authentic replies", "authentic replies to Match: the same", [play(framed, (2,))]),
    ("a failure bars only its pair", "a failure bars only its pair: two deniers leave no key, with no name", [deniers]),
    ("opening in the statement", "the opening in the statement at Open: a key that signs nothing, with no name", [other_op]),
    ("challenge in the statement", "bd and c in the statement at Prove: a spoiled session has no name", [other_c]),
    ("a failed Match names nobody", "a failed Match names nobody: an honest receiver is named", [framed]),
    ("proofs at Open", "proofs at Open: a false dealing passes, and three honest makers cannot sign", [slipped]),
    ("proofs of responses", "proofs of responses: a false response has no name", [spoiler]),
    ("statement holds the first reply", "the statement holds the first reply: the same", [spoiler])]
IDLE_C = [("Audit refuses a bound token", "the refusal of a bound token, alone", [play(audited, "after")]), ("Reveal erases the seed", "the erasure of the seed, alone", [play(audited, "after")]),
          ("places in n", "the places in n", [play(unmask, h) for h in ("none", "copy")]), ("Prove takes the token", "one Prove for a token", [play(told, "twice")]),
          ("vouches of all makers", "the vouches of all makers", [few])]
