"""Attacks on the lists, the pairing, the stores and the disks of Flurry (specs/flurry.md, sections 1, 3, 7 and 8), against the hosts of _flurry_rules.py.

Run: python3 attacks-flurry-pairs.py   (about one minute)

Unless a play says otherwise the list has five places and T = 3, places 1 and 2 and the coordinator are corrupt, and the pairing runs on ML-KEM-1024.
A forgery is a signature on a message that no application approved, which OpenSSL takes under a key whose certificate passes on the list.
A play with a rule runs with the rule dropped and under all rules. A play with an event runs under all rules, with the event and with its control.
The source of lists, the root, the module and the tags on links are small models. Where such a model only lacks a call or refuses an input, the control holds by its definition.
"""
from _flurry_pieces import *

OTHER, FEW = b(7) * 32, b(1, 2, 3)
def view(g, domain): return read_list(g.net, g.raw, kem_digest(g.net, domain, list(g.lst.ek.values())), list(g.lst.ek.values()))
def claims_for(g, claims, i): return b"".join(claims[j] for j in g.lst.all[i:])
def rows_of(g, who, claims): return {i: g.host[i].pair(claims_for(g, claims, i)) for i in who}
def joined(g, rows, who): return None not in rows.values() and all([g.host[i].join(column(g.lst, rows, i)) for i in who])
def opened_by(g, dk, rows, i): return both_ends(i, {j: pair_key(g.net, Decaps(dk, ciphertext(g.lst, rows, j, i)), g.lst.lid, j, i) for j in rows if j < i})
def dk_of(seed): return KeyGen(seed[:32], seed[32:])[1]


# ---- lists ----
def two_domains(net):
    """Nobody is corrupt, and party 2 holds another domain. All makers finish under one name on two public keys, and the honest coordinator names party 2."""
    g = group(net, bad=(), pair=False)
    g.host[2].supply(view(g, OTHER), 2, OTHER)
    if not g.pair(): return False
    done = (lead := Lead(g)).key(g.lst.all)
    keys = {s.pk for h in g.host.values() for s in h.mem.states.values()}
    return bool(done) and all(done.values()) and len(keys) == 2 and lead.named == {2}


def second_matrix(net):
    """The deployment draws a new domain and keeps list and disks. A new process of party 3 enters the key, and its share answers under commitments by the second matrix."""
    g = group(net, paired=True)
    k, h = g.key(FEW), g.host[3]
    share, first, state = h.secret(k.at[3]).share, g.session(k, FEW, b"one"), k.at[3]
    old, lst = h.twin(), view(g, OTHER)  # the running process moves aside and only hands its ledger over
    h.supply(lst, 3, OTHER).disk[lst.lid] = h.disk[g.lst.lid]
    if not h.start(): return False
    for c in g.bad: g.host[c].supply(lst, c, OTHER)
    g.domain = OTHER
    hand_over(g, k, 3, old, state, g.enter(k, 3))
    def under(domain, s):
        w = Dec((unpack(s.c.made[2][64:], k.row.bw) - unpads(k.kid, 3, s.ops[96:], k.row)[1]) % (1 << k.row.bw), k.row.bw)
        y = g.unmask(k, s, 3) - mul(s.ch[3], weights(FEW)[2] * share % Q)
        return R.size(centre(matvec(A_of(domain), y) - X(s.g[3], w), Q)) < 1 << 16
    second = g.session(k, FEW, b"two")
    return under(DOMAIN, first) and under(OTHER, second) and not under(DOMAIN, second)


def identity_twice(net):
    """Two holders are corrupt, one at place 3 and one at places 4 and 5, where its identity key stands twice. They read a key that honest makers vouched for."""
    hs = hosts(net, bad=(3, 4, 5))
    hs[5].sk, hs[5].pk = hs[4].sk, hs[4].pk
    g = group(Lax(net), bad=(3, 4, 5), hosts=hs, pair=False)
    if not g.pair(): return False
    g.net, g.verifier = net, refused(net, lambda: Verifier(net, g.raw, g.digest))
    return bool(g.verifier) and breaks(g, g.key(), held(g))


def kem_twice(net):
    """Only place 1 is corrupt. Places 4 and 5 hold one KEM key, and its seed is read once."""
    hs = hosts(net, bad=(1,))
    hs[5] = Keeper(net, kseed=hs[4].kseed)
    g = group(net, bad=(1,), hosts=hs, pair=False)
    return g.pair() and breaks(g, g.key(FEW), held(g) | opened_by(g, dk := dk_of(hs[4].kseed), g.rows, 4) | opened_by(g, dk, g.rows, 5))


def vouch_twice(net):
    """The same list at a verifier. The two holders fill T vouches on a key of their own."""
    a, c, s1, t = R.KeyGen_internal(net.fresh(32)), R.KeyGen_internal(net.fresh(32)), *own_key(net)
    raw = b(65, 3, 5) + u64(1000) + b"".join([Host(net).pk, Host(net).pk, a.pk, c.pk, c.pk])
    v = refused(net, lambda: Verifier(net, raw, bytes(64)))
    return bool(v) and v.takes(vouched(v.lst, b(3, 4, 5), pk := key_of(DOMAIN, t), {3: signer(a), 4: signer(c), 5: signer(c)}), 150, b"", GOAL, sign_with(s1, pk, GOAL))


def double_key(net):
    """The source joins the keys that five parties sent. The keys of honest party 5 were lost on the way, and corrupt party 4 sent two of each kind."""
    hs = hosts(net, bad=(3, 4, 5))
    sent = [(hs[i].pk, hs[i].ek) for i in (1, 2, 3)] + [(hs[4].pk + hs[5].pk, hs[4].ek + hs[5].ek), (b"", b"")]
    def source():
        net.need("the source tests the length of each key", all((len(x), len(y)) == (1952, 1568) for x, y in sent))
        return cut(b"".join(x for x, _ in sent), 1952), cut(b"".join(y for _, y in sent), 1568)
    if not (keys := refused(net, source)): return False
    g = group(net, bad=(3, 4, 5), hosts=hs, eks=keys[1], paired=True)
    return list(g.lst.key.values()) == keys[0] and breaks(g, g.key(), held(g))


def other_list(net):
    """One root serves two lists, and the adversary holds the second. A verifier for the first takes a key of the second."""
    g, mine, root = group(net, bad=(), paired=True), group(net, bad=(1, 2, 3, 4, 5), paired=True), R.KeyGen_internal(net.fresh(32))
    def approve(grp, cert): pk, terms = grp.verifier.check(cert); return (text := grp.lst.lid + pk + terms), R.MLDSA_Sign(root, text, b"nilas-root/flurry", bytes(32))
    k = mine.key()
    text, sig = approve(mine, k.cert)
    def takes():
        net.base("root", stock(root.pk, text, sig, b"nilas-root/flurry"))
        net.need("the verifier compares lid", text[:64] == g.lst.lid)
        return forges(value_at(mine, k, held(mine)), text[64:2016], GOAL)
    return refused(net, takes)


# ---- pairing ----
def planted(g, at):
    """The network puts ciphertexts of its own in place of those from the places at, in the request of Join to party 5."""
    claims = {i: g.host[i].claim(g.lst.lid) for i in g.lst.all[1:]}
    rows, known = rows_of(g, g.lst.all, claims), {}
    col = cut(column(g.lst, rows, 5), 4877)
    for j in at:
        ss, ct = Encaps(g.lst.ek[5], g.net.fresh(32))
        col[j - 1], known[5, j] = ct + col[j - 1][1568:], pair_key(g.net, ss, g.lst.lid, j, 5)
    return joined(g, rows, (1, 2, 3, 4)) and g.host[5].join(b"".join(col)) and known


def unsigned(net):
    g = group(net, pair=False)
    return bool(known := planted(g, (3,))) and breaks(g, g.key(b(1, 2, 5)), held(g) | known)


def stripped(net):
    """No place is corrupt. The coordinator plays places 3 and 4 toward party 5, forms its share from public bytes and strips its masks."""
    g = group(net, bad=(), pair=False)
    if not (known := planted(g, (1, 2, 3, 4))): return False
    g = with_hosts(g, {j: puppet(g, j, {5: known[5, j]}) for j in (3, 4)}, (3, 4))
    g.host[4].mem.K[3] = g.host[3].mem.K[4]
    k = g.key(b(3, 4, 5))
    share = value_at(g, k, known | {(j, l): x for j in (3, 4) for l, x in g.host[j].mem.K.items()}, 5)
    return same(share, g.host[5].secret(k.at[5]).share) and bare(g, k, g.session(k, k.D, b"m"), 5, share)


def false_kem(net, module=False):
    """The list holds a KEM key of the adversary beside the identity key of honest party 5. With module, the claim is asked of the module that holds this identity key."""
    hs, seed = hosts(net), net.fresh()
    g = group(net, hosts=hs, eks=[hs[i].ek for i in (1, 2, 3, 4)] + [KeyGen(seed[:32], seed[32:])[0]], pair=False)
    claims = {i: hs[i].claim(g.lst.lid) or bytes(3309) for i in (2, 3, 4, 5)}
    if module: claims[5] = Module(net, hs[5], net.fresh()).sign(PAIR, g.lst.lid + b(5)) or bytes(3309)
    rows = rows_of(g, (1, 2, 3, 4), claims)
    return joined(g, rows, (1, 2, 3)) and breaks(g, g.key(FEW), held(g) | opened_by(g, dk_of(seed), rows, 5))


def second_list(g, place, cts, kseed, N):
    """Party 5 joins a second list at this place, under a new identity key. All other places are corrupt, and sign the given ciphertexts again."""
    net, bad = g.net, [j for j in range(1, N + 1) if j != place]
    two = group(net, 2, bad=bad, hosts=hosts(net, N, bad) | {place: Keeper(net, kseed=kseed)}, pair=False)
    lid, h = two.lst.lid, two.host[place]
    h.pair(b"".join(two.host[j].claim(lid) for j in two.lst.all[place:]))
    cts = {j: cts.get(j) or Encaps(h.ek, net.fresh(32))[1] for j in range(1, place)}
    h.join(b"".join(ct + R.MLDSA_Sign(two.host[j].sk, lid + b(j, place) + ct, PAIR, bytes(32)) for j, ct in cts.items()))
    return two


def replay(net, place):
    """One KEM key serves two lists. One read of the pair keys stored for the second list opens a key of the first."""
    g = group(net, paired=True)
    k, to = g.key(), {3: place - 2, 4: place - 1}
    two = second_list(g, place, {to[j]: ciphertext(g.lst, g.rows, j, 5) for j in to}, g.host[5].kseed, place)
    read = on_disk(two.lst, two.host[place].disk[two.lst.lid])
    return breaks(g, k, held(g) | both_ends(5, {j: read[to[j]] for j in to}))


def seed_read(net, shared):
    """The first list is retired and its pair keys are erased. Then the seed that party 5 uses on a second list is read."""
    g = group(net, paired=True)
    k, mine = g.key(), held(g)
    two = second_list(g, 3, {}, g.host[5].kseed if shared else net.fresh(), 3)
    for h in g.host.values(): h.disk.clear(); h.crash()
    return breaks(g, k, mine | opened_by(g, dk_of(two.host[3].kseed), g.rows, 5))


def identity_read(net, shared):
    """The identity key that party 3 uses on a second list is read."""
    g, (s1, t), there = group(net, paired=True), own_key(net), hosts(net, 3, ())
    if shared: there[2].sk, there[2].pk = g.host[3].sk, g.host[3].pk
    two = group(net, 2, bad=(), hosts=there, paired=True)
    return forged(g, vouched(g.lst, FEW, key_of(DOMAIN, t), {1: signer(g.host[1].sk), 2: signer(g.host[2].sk), 3: signer(two.host[2].sk)}), s1)


class Module:
    """It hides the identity key and the KEM key of party 5, and serves a corrupt host that runs this party on a second list."""
    def __init__(m, net, h, lid): m.net, m.sk, m.dk, m.lid = net, h.sk, dk_of(h.kseed), lid
    @step
    def sign(m, ctx, text):
        m.net.need("a module signs for the list of its host alone", ctx in (VOUCH, PAIR) and text[:64] == m.lid)
        return R.MLDSA_Sign(m.sk, text, ctx, bytes(32))
    @step
    def sign_mu(m, mu):
        m.net.need("no representative from outside", False)
        formed, R.mu_of = R.mu_of, lambda *a: mu
        try: return R.MLDSA_Sign(m.sk, b"", b"", bytes(32))
        finally: R.mu_of = formed
    @step
    def join(m, j, ct, lid):
        m.net.need("a module hashes the list of its host", lid == m.lid)
        return (pair_key(m.net, ss := Decaps(m.dk, ct), lid, j, 5), None if m.net.keeps("a module keeps the secret") else ss)


def module_signs(net, how):
    g, (s1, t) = group(net, paired=True), own_key(net)
    m = Module(net, g.host[5], net.fresh())
    ask = (lambda stmt: m.sign(VOUCH, stmt)) if how == "text" else lambda stmt: m.sign_mu(R.mu_of(H(g.lst.key[5], 64), VOUCH, stmt))
    return forged(g, vouched(g.lst, b(1, 2, 5), key_of(DOMAIN, t), {1: signer(g.host[1].sk), 2: signer(g.host[2].sk), 5: ask}), s1)


def module_joins(net, how):
    g = group(net, paired=True)
    k, m, got = g.key(), Module(net, g.host[5], net.fresh()), {}
    for j in (3, 4):
        out = m.join(j, ciphertext(g.lst, g.rows, j, 5), g.lst.lid if how == "list" else m.lid)
        if out: got[j] = pair_key(net, out[1], g.lst.lid, j, 5) if out[1] else out[0]
    return breaks(g, k, held(g) | both_ends(5, got))


def given_up(net):
    """Party 5 only claimed, the others joined and made a key, and the source replaced the list. Later the seed of party 5 is read."""
    g = group(net, pair=False)
    rows = rows_of(g, (1, 2, 3, 4), {i: g.host[i].claim(g.lst.lid) for i in (2, 3, 4, 5)})
    k = joined(g, rows, (1, 2, 3, 4)) and g.key(FEW)
    if net.keeps("the seed is erased with the list"): g.host[5].kseed = bytes(64)
    if net.keeps("verifiers take the new list"): g.verifier = Verifier(net, g.raw[:3] + u64(1001) + g.raw[11:], g.digest)
    return breaks(g, k, held(g) | opened_by(g, dk_of(g.host[5].kseed), rows, 5))


def stops(net, how, lies):
    """One party is silent, signs falsely or copies a ciphertext. Some honest party holds no pair keys at the end."""
    g = group(net, bad=(2,), pair=False)
    claims = {i: g.host[i].claim(g.lst.lid) for i in g.lst.all[1:]}
    if lies and how == "silent": claims[2] = bytes(3309)
    rows = {i: row if row is not None else bytes(4877 * (5 - i)) for i, row in rows_of(g, g.lst.all, claims).items()}
    if lies and how != "silent":
        ct = ciphertext(g.lst, rows, 1 if how == "copy" else 2, 5)
        rows[2] = rows[2][:-4877] + ct + (R.MLDSA_Sign(g.host[2].sk, g.lst.lid + b(2, 5) + ct, PAIR, bytes(32)) if how == "copy" else bytes(3309))
    return not joined(g, rows, g.lst.all)


# ---- stores ----
def torn(net):
    """A torn write leaves zeros from the key for place 4 on. The adversary plays place 4 toward party 3."""
    g = group(net, paired=True)
    h = g.host[3]
    h.disk[g.lst.lid] = h.disk[g.lst.lid][:65 + 96] + bytes(96)
    if not h.start(): return False
    g = with_hosts(g, {4: puppet(g, 4, {1: g.host[1].mem.K[4], 2: g.host[2].mem.K[4], 3: bytes(32)})}, (1, 2, 4))
    return breaks(g, g.key(b(1, 2, 3, 4)), held(g))


class Tagged(Keeper):
    """A host whose file holds the store and 32 more bytes: zeros, or a tag under a key that no writer has. With stop, a refused load stops it for good."""
    def guard(h, tagged, stop): h.key, h.stop, h.stopped = tagged and h.net.fresh(32), stop, False; h.file = h.disk[h.lst.lid] + h.tag(h.disk[h.lst.lid])
    def tag(h, x): return hmac.digest(h.key, x, "sha256") if h.key else bytes(32)
    @step
    def boot(h):
        h.net.base("stopped", not h.stopped)
        h.stopped = h.stop
        h.net.base("tag of the store", h.file[-32:] == h.tag(h.file[:-32]))
        h.disk[h.lst.lid] = h.file[:-32]
        if not h.start(): return None
        h.stopped = False
        return True


def false_store(net, plain):
    """A writer puts a whole store of its own keys on the disk of party 3, with a true check value."""
    g = group(net, hosts=hosts(net) | {3: Tagged(net)}, paired=True)
    h, keys = g.host[3], {j: net.fresh(32) for j in g.lst.all} | {c: g.host[c].mem.K[3] for c in g.bad}
    store = sealed(g.lst.lid + b(3) + b"".join(keys.values()))
    h.guard(not plain, False)
    h.file = store + h.file[-32:]
    return bool(h.boot()) and breaks(g, g.key(FEW), held(g) | both_ends(3, keys))


def blind(net, tagged, again):
    """A writer that cannot read tries each value of one byte after the other, and sees whether the load passes. It so reads the key of party 3 for place 4."""
    g = group(net, hosts=hosts(net) | {3: Tagged(net)}, paired=True)
    k, h, at, got = g.key(FEW), g.host[3], 65 + 96, b""
    h.guard(tagged, not again)
    def write(pos, v): h.file = h.file[:pos] + b(v) + h.file[pos + 1:]; return h.boot()
    for pos in range(at, at + 32): got += b(next((v for v in range(256) if write(pos, v)), 0))
    return breaks(g, k, held(g) | both_ends(3, {4: got}))


def crash(net):
    """Nobody is corrupt. Party 3 crashes after its reply to Pair has left, and the coordinator asks again for what is missing."""
    g = group(net, bad=(), pair=False)
    claims = {i: g.host[i].claim(g.lst.lid) for i in g.lst.all[1:]}
    rows = {i: h.serve_pair(claims_for(g, claims, i)) for i, h in g.host.items()}
    g.host[3].crash()
    for h in g.host.values(): h.settle()
    joined(g, rows, (1, 2, 4, 5))
    rows[3] = g.host[3].serve_pair(claims_for(g, claims, 3))
    g.host[3].settle()
    joined(g, rows, (3,))
    keys = [g.key(D) for D in (b(1, 3, 4), b(2, 3, 5), b(1, 3, 4), b(1, 4, 5))]
    return not any(d for k in keys[:3] for i, d in k.done.items() if i > 2) and bool(keys[3].cert)


def resent(net, how):
    """Nobody is corrupt. The stored reply of party 3 is asked for on another list, or after damage, and the honest coordinator names a false signature."""
    g = group(net, bad=(), pair=False)
    h = g.host[3]
    h.serve_pair(ask := claims_for(g, {i: g.host[i].claim(g.lst.lid) for i in (4, 5)}, 3))
    if how == "damage": lst, x = h.disk["reply"]; h.disk["reply"] = (lst, x[:99] + b(x[99] ^ 1) + x[100:])
    else:  # a list of the same five parties, or of the first three, where the request to the last place is empty
        g = group(net, bad=(), hosts={i: g.host[i] for i in range(1, how + 1)}, not_after=1001, pair=False)
        ask = claims_for(g, {i: g.host[i].claim(g.lst.lid) for i in g.lst.all[3:]}, 3)
    return bool(reply := h.serve_pair(ask)) and not true_row(g.lst, 3, reply)


def late_row(net):
    """Nobody is corrupt. The network puts the true reply of party 3 to Pair on a replaced list in place of the new one."""
    g, seen = group(net, bad=(), pair=False), []
    lead = Lead(g, lambda where, i, r: seen.append(r) or seen[0])
    for name, last in (("old", 1000), ("new", 1001)):
        g = group(net, bad=(), hosts=g.host, not_after=last, pair=False)
        reply = lead.get("pair", 3, name, g.host[3].pair(claims_for(g, {i: g.host[i].claim(g.lst.lid) for i in (4, 5)}, 3)))
    return bool(reply) and not true_row(g.lst, 3, reply)


def waiting(net, read):
    """The waiting state of party 3 is read once before its Join."""
    g = group(net, pair=False)
    rows = rows_of(g, g.lst.all, {i: g.host[i].claim(g.lst.lid) for i in g.lst.all[1:]})
    got = {j: k for j, k in on_disk(g.lst, g.host[3].disk["wait", g.lst.lid][1:]).items() if j >= 3 and read}
    return joined(g, rows, g.lst.all) and breaks(g, g.key(FEW), both_ends(3, got) | held(g))


# ---- sources ----
def known_at_pair(net):
    """No host is taken over, and the seeds of Pair are known."""
    g, seed, known = group(net, bad=(), pair=False), {i: net.fresh() for i in range(1, 6)}, {}
    for i, h in g.host.items(): h.source = lambda i=i: seed[i]
    g.pair()
    for i, h in g.host.items():
        h.source = net.fresh
        known |= both_ends(i, {j: pair_key(net, Encaps(g.lst.ek[j], G("pair-coin", seed[i] + g.lst.lid + b(i, j)).read(32))[0], g.lst.lid, i, j) for j in g.lst.all[i:]})
    return breaks(g, g.key(), known)


def module_coins(net, shown):
    """No host is taken over. A module draws the coins of ML-KEM itself, from a source that is known or not."""
    g, coins, known = group(net, bad=(), pair=False), {}, {}
    def encaps(ek, _): coins.setdefault(ek, []).append(m := net.fresh(32)); return Encaps(ek, m)
    rules.Encaps = encaps
    try: g.pair()
    finally: rules.Encaps = Encaps
    for j in g.lst.all[1:]:
        for i, m in enumerate(coins[g.lst.ek[j]], 1): known |= both_ends(i, {j: pair_key(net, Encaps(g.lst.ek[j], m if shown else net.fresh(32))[0], g.lst.lid, i, j)})
    return breaks(g, g.key(), known)


# ---- disks ----
def one_disk(net, read):
    """The pair keys on the disk of party 3 are read once, after all states were erased. Keys made before and after fall."""
    g = group(net, paired=True)
    past = g.key()
    for h in g.host.values(): h.start()
    known = held(g) | (both_ends(3, on_disk(g.lst, g.host[3].disk[g.lst.lid])) if read else {})
    return breaks(g, past, known) and breaks(g, g.key(b(3, 4, 5)), known)


def no_makers(net, read):
    """Six places. Neither the corrupt places nor the owner of the disk make the key."""
    g = group(net, N=6, paired=True)
    return breaks(g, g.key(b(4, 5, 6)), held(g) | (both_ends(3, on_disk(g.lst, g.host[3].disk[g.lst.lid])) if read else {}))


def three_disks(net, all_three):
    """No host is taken over. Disks are read one at a time, with keys made between the reads."""
    g, known, keys = group(net, bad=(), paired=True), {}, []
    for i in (1, 3, 5)[:2 + all_three]:
        keys.append(g.key())
        known |= both_ends(i, on_disk(g.lst, g.host[i].disk[g.lst.lid]))
    return all(breaks(g, k, known) for k in keys + [g.key()])


def past_session(net, read):
    """No host is taken over. The disk of party 3 gives its share, its piece and the nonce of a past response, which passes against the opened commitment."""
    g = group(net, bad=(), paired=True)
    k = g.key()
    s, keys = g.session(k, FEW, b"m"), on_disk(g.lst, g.host[3].disk[g.lst.lid]) if read else {j: net.fresh(32) for j in g.lst.all}
    share = (unpack(k.e[3], 23) + sum(X(a, deal(net, keys[j], g.lst.lid, j, 3, o[:64])) for a, j, o in zip(k.a, k.D, k.offers))) % Q
    bd = bind(net, k.row.bw, k.kid + s.mu + s.request, s.ch[2])
    y = s.z[3] - sum(sign(3, j) * mask(net, keys[j], k.kid, bd, 3, j) for j in (1, 2)) - mul(s.ch[3], weights(FEW)[2] * share % Q)
    w = Dec((unpack(s.c.made[2][64:], k.row.bw) - unpads(k.kid, 3, s.ops[96:], k.row)[1]) % (1 << k.row.bw), k.row.bw)
    piece = point(net, g.lst, 3, k.offers[2], both_ends(3, keys))
    return (same(share, g.host[3].secret(k.at[3]).share) and R.size(centre(matvec(A_of(DOMAIN), y) - X(s.g[3], w), Q)) < 1 << 16
            and same(piece, point(net, g.lst, 3, k.offers[2], everything(g))) and R.size(centre(piece, Q)) < 1000)


def of(f, *a): return lambda net, *more: f(net, *a, *more)
check("the hosts give the bytes of the vector file", vectors())
check("honest runs sign for the stock verifier", honest())
table([
    ("makers under two domains finish on one name with two public keys, and an honest maker is named", "digest of KEM keys covers rho", two_domains),
    ("one share answers under two matrices", "digest of KEM keys covers rho", second_matrix),
    ("an identity key at two places: two holders vouch for a key of their own, and forge", "identity keys differ", vouch_twice),
    ("an identity key at two places: two holders hold three points, and forge", "makers test the identity keys, identity keys differ", identity_twice),
    ("a KEM key at two places: one read beside one corrupt place gives three points, and a forgery", "KEM keys differ", kem_twice),
    ("a double key beside an empty one gives one holder two places, and two holders forge (control by definition)", "the source tests the length of each key", double_key),
    ("under a root of two lists a key of the other list passes (control by definition)", "the verifier compares lid", other_list),
    ("the network plants a key at one end, and forges beside two corrupt makers", "pair messages are signed", unsigned),
    ("the coordinator alone plants keys, reads the share of that party and strips its masks", "pair messages are signed", stripped),
    ("a false KEM key beside an honest identity key is one more corrupt place: forgery", "claims pass", false_kem),
    ("the same, if the owner of the place claims it", "own KEM key at claim", false_kem),
    ("ciphertexts signed again at the same places of a second list: its disk gives a forgery on the first", "pair key names the list", of(replay, 5)),
    ("the same at other places", "pair key names the list, pair key names both places", of(replay, 3)),
    ("the same where pair keys are the secrets of ML-KEM as they are", "pair key is hashed", of(replay, 3)),
    ("a read of the seed of a KEM key gives a forgery on a retired list", ("one key for both lists", "a key for each list"), seed_read),
    ("a read of an identity key fills the last vouch on another list", ("one key for both lists", "a key for each list"), identity_read),
    ("a module vouches on another list", "a module signs for the list of its host alone", of(module_signs, "text")),
    ("a module signs a claim on a list with a false KEM key: forgery", "a module signs for the list of its host alone", of(false_kem, True)),
    ("a module signs a representative from outside, which is a vouch (control by definition)", "no representative from outside", of(module_signs, "mu")),
    ("a module shows a decapsulated secret: forgery", "a module keeps the secret", of(module_joins, "secret")),
    ("a module hashes the secret with another list: forgery", "a module hashes the list of its host", of(module_joins, "list")),
    ("a later read of the seed of a place that only claimed: forgery", "the seed is erased with the list, verifiers take the new list", given_up),
    ("one party stops the set-up by silence", ("it lies", "it does not"), of(stops, "silent")),
    ("one party stops the set-up by a false signature", ("it lies", "it does not"), of(stops, "false")),
    ("one party stops the set-up by a copied ciphertext", ("it lies", "it does not"), of(stops, "copy")),
    ("a torn write leaves keys of zeros, and the adversary plays their place: forgery", "check value", torn),
    ("a whole false store loads: forgery", ("a check value alone", "a tag under a key kept apart"), false_store),
    ("blind writes and loads read a pair key: forgery", ("loads may repeat", "a refused load stops the host"), of(blind, False)),
    ("the same under a tag", ("loads may repeat", "a refused load stops the host"), of(blind, True)),
    ("a crash leads to a second Pair, and no key with party 3 and a higher place finishes", "state and reply and record are written before the reply leaves", crash),
    ("a request for another list names the honest sender", "a stored reply leaves only on claims for its list", of(resent, 5)),
    ("so does an empty request for a shorter list", "a stored reply leaves only on claims for its list", of(resent, 3)),
    ("damage to the stored reply names the honest sender", "a stored reply is tested before it leaves", of(resent, "damage")),
    ("a late reply on a replaced list names the honest sender", "replies are bound to their requests", late_row),
    ("a read of a waiting state is one more corrupt place: forgery", ("read", "not read"), waiting),
    ("a known source at Pair gives the key, with no host taken over", "KEM seed in the coins", known_at_pair),
    ("so does the source of a module that draws the coins", ("known", "secret"), module_coins),
    ("one honest disk beside two corrupt places gives past and later keys", ("read", "not read"), one_disk),
    ("the same where none of the three is a maker", ("read", "not read"), no_makers),
    ("disks read at different times give all keys, with no host taken over", ("three disks", "two disks"), three_disks),
    ("a disk gives share, piece and the nonce of a past response", ("read", "not read"), past_session),
])
end()
