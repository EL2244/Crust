"""Plays against Table A. One signer is corrupt, three are copied after Commit, and the good one falls later."""
from _ramp_gates_sign import *

NAME = b"a session's name"


class World:
    """A key on seeds of pieces, as key generation leaves it, and one process for each signer."""

    def __init__(w, net, seeds=None):
        w.net, w.seeds = net, seeds or [net.rng.bytes(32) for _ in HOLD]
        salt, rho = net.rng.bytes(64), net.rng.bytes(32)
        total = sum(piece(x, salt, m) for m, x in enumerate(w.seeds))
        w.s = total >> 10
        w.rec = record(rho, image(ml.expand_a(rho), w.s), total & 1023, salt, b"origin", [], "variant")
        w.gid, w.mu = w.rec["gid"], ml.message_hash(w.rec["pk"], MSG)
        w.p = {j: Signer(net, w.rec, j, {m: x for m, x in enumerate(w.seeds) if j in HOLD[m]}) for j in S}
        for p in w.p.values():
            p.approvals.append(MSG)
        w.off, w.com, w.out, w.seen, w.names, w.once = {}, {}, {}, [], [NAME], Once(w.p[CHEAT])

    def offer(w, who, **more): w.off.update({j: w.p[j].offer(gid=w.gid[:16], name=NAME, **more) for j in who})
    def tags(w, j): return fold(w.off[l]["tags"].get(j, bytes(32)) for l in S if l != j)

    def false_offer(w, tags=None):
        """A handle of the adversary at the place of the good signer, with tags that it makes up."""
        w.key = w.once.key(GOOD, w.net.rng.bytes(64))
        w.off[GOOD] = dict(hd=w.once.handle(GOOD, w.key), tags=tags or {j: w.net.rng.bytes(32) for j in range(N)})

    def commit(w, who, procs=None, **more):
        w.hds = [w.off[j]["hd"] for j in S]
        w.com.update({j: (procs or w.p)[j].commit(**{**dict(name=NAME, signers=list(S), hds=w.hds, tags=w.tags(j)), **more}) for j in who})
        return all(w.com[j] for j in who)

    def copy(w): w.snap = {j: w.p[j].clone() for j in HIT + (CHEAT,)}
    def total(w): return w.net.rng.integers(0, 1 << BITS, (K, 6, 256))

    def run(w, procs, cms, total, made=None, more=None):
        """Reveal, Flag and Respond on procs. made gives the reply that the adversary puts at the place of the good signer, with a bare seed."""
        ssid = session(w.gid, w.mu, list(S), cms, total, w.hds)
        out = {j: p.reveal(name=NAME, cms=cms, total=total) for j, p in procs.items()}
        if not all(out.values()):
            return None
        if made:
            out[GOOD] = made(ssid)
        sds = uncover(ssid, S, out)
        if made:
            sds[S.index(GOOD)] = out[GOOD]["sd"]
        bits = {j: procs[j].flag(name=NAME, **{**to_flag(S, out, sds, j), **(more(j) if more else {})}) for j in HIT}
        if all(bits.values()):
            lb, pk = picks(w.gid, S, w.mu, ssid, sds, total)
            live = [k for k in range(K) if all(b["bits"][k] for b in bits.values())]
            ks = sorted(sorted(live, key=lambda k: k not in {r[0] for r in w.seen})[:2])
            z = {j: procs[j].respond(name=NAME, ks=ks) for j in HIT} if ks else {}
            w.seen += [(k, pk[k][2], lb, sum(z[j][k] for j in HIT) % Q) for k in ks]
        return ssid, out

    def true_session(w):
        """All bind one session. The good signer gets no request of Flag."""
        w.ssid, w.out = w.run(w.p, [w.com[j]["cm"] for j in S], sum(w.com[j]["sw"] for j in S) % (1 << BITS))

    def fall(w, known=()):
        """The fall of the good signer. The adversary looks for its one-time key in all that shows."""
        strings, keys = w.p[GOOD].fall()
        w.mine = {**w.p[CHEAT].seeds, **w.p[GOOD].seeds}
        strings |= set(known)
        kii = own_key(w.mine, GOOD)
        vs = [x for x in strings if len(x) == 64] + [offer_values(w.gid, GOOD, kii, n, x)[:64] for x in strings if len(x) == 48 for n in w.names]
        for key in keys + [w.once.key(GOOD, v) for v in vs]:
            if w.once.handle(GOOD, key) == w.off[GOOD]["hd"]:
                w.key = key

    def resume(w, sig=None, more=None, pick=None, sd=None, tries=6):
        """Runs the copies on new sessions. True if two responses on one nonce give the key and a forgery."""
        sd = sd or w.net.rng.bytes(48)
        cms = [H("commit", [w.gid, GOOD, sd]) if j == GOOD else w.com[j]["cm"] for j in S]
        old = w.out[GOOD]["sig"] if w.out else [w.net.rng.bytes(32) for _ in range(100)]
        own = lambda ssid: w.once.sign(GOOD, w.off[GOOD]["hd"], w.key, ssid) if hasattr(w, "key") else old
        made = lambda ssid: dict(sd=sd, gates={j: gate(pair(w.mine, GOOD, j), ssid, GOOD, j) for j in S if j != GOOD}, sig=(sig or own)(ssid))
        for _ in range(tries):
            w.run({j: p.clone() for j, p in w.snap.items()}, cms, pick(cms) if pick else w.total(), made, more)
            for a, b in combinations(w.seen, 2):
                if a[0] == b[0] and (a[1] != b[1]).any():
                    bare = lambda r: r[3] - sum((1 if l > j else -1) * mask(pair(w.mine, l, j), r[2], r[0]) for j in HIT for l in (CHEAT, GOOD))
                    x = ml.divide((bare(a) - bare(b)) % Q, a[1] - b[1])
                    if x is not None:
                        s1 = ml.centre(x + share(w.rec, w.mine, CHEAT, S) + share(w.rec, w.mine, GOOD, S) - w.rec["phi"][:5] * GRID)
                        return bool((s1 == w.s[:5]).all() and ml.forges(w.rec["pk"], s1, w.net.rng))
        return False


def bound(net, known=(), **more):
    """All offer, commit and bind one session. The others were copied after Commit. Then the good signer falls."""
    w = World(net)
    w.p[GOOD].supply += list(known)
    w.offer(S, **more)
    w.commit(S)
    w.copy()
    w.true_session()
    w.fall(list(known) + [x for x in more.values() if isinstance(x, bytes)])
    return w


def after_reveal(net): return bound(net).resume()
def bytes_in_request(net): return bound(net, fresh=net.rng.bytes(48)).resume()
def form_in_request(net): return bound(net, form="bound").resume()
def known_bytes(net): return bound(net, [net.rng.bytes(48)]).resume()
def short_signature(net): return (w := bound(net)).resume(sig=lambda ssid: w.out[GOOD]["sig"][1:])
def fewer_signers(net): return bound(net).resume(more=lambda j: dict(signed=[l for l in S if l != GOOD]))
def old_ssid(net): return (w := bound(net)).resume(more=lambda j: dict(ssid=w.ssid, sigs={l: w.out[l]["sig"] for l in S if l != j}))


def from_tweak(net):
    w = bound(net)
    w.key = w.once.grown(w.out[GOOD]["sig"][99])
    return w.resume()


def served_again(net):
    """The source serves the bytes of Offer again after the fall."""
    w, b = World(net), net.rng.bytes(48)
    w.p[GOOD].supply += [b]
    w.offer(S)
    w.commit(S)
    w.copy()
    w.true_session()
    w.p[GOOD].supply += [b]
    w.fall([w.p[GOOD].draw(48)])
    return w.resume()


def stored_offer(net):
    w = World(net)
    w.offer(S)
    old = w.p[GOOD].clone()
    w.commit(S)
    w.copy()
    w.true_session()
    w.fall(old.fall()[0])
    return w.resume()


def other_handles(net):
    w = bound(net)
    true = w.hds
    w.false_offer()
    return w.resume(more=lambda j: dict(hds=[w.off[GOOD]["hd"] if l == GOOD else hd for l, hd in zip(S, true)]))


def false_handle(net, how="made up"):
    """The others commit, while the good signer stands, on a list with another handle at its place."""
    w, more = World(net), {}
    w.offer(S)
    true = w.off[GOOD]
    w.p[GOOD].tick()
    w.false_offer(true["tags"] if how == "old tags" else {j: bytes(32) for j in range(N)} if how == "left out" else None)
    if how == "left out":
        more = dict(taggers=[l for l in S if l != GOOD])
    if how == "mirrored":
        w.off[GOOD] = dict(hd=w.off[1]["hd"], tags={**w.off[GOOD]["tags"], 1: w.off[1]["tags"][GOOD]})
    if how == "other key":
        other = World(net, w.seeds)
        other.offer([GOOD])
        other.p[GOOD].tick()
        w.off[GOOD] = other.off[GOOD]
        del w.key
    if not w.commit(HIT + (CHEAT,), **more):
        return False
    w.copy()
    w.fall()
    return w.resume()


def ended(net, how):
    """The good signer has offered, its offer or state has ended with no signature, and it falls."""
    w = World(net)
    w.offer(S)
    w.commit(HIT + (CHEAT,))
    w.copy()
    g = w.p[GOOD]
    if how == "bad tags":
        w.commit([GOOD], tags=net.rng.bytes(32))
    if how in ("bad sum", "state", "held state"):
        w.commit([GOOD])
    if how == "bad sum":
        g.reveal(name=NAME, cms=[w.com[j]["cm"] for j in S], total=w.total()[:1])
    if how in ("offer", "state"):
        g.tick()
    w.fall()
    return w.resume()


def many_lists(net):
    """One offer of the good signer is asked into 40 Commits, and its key signs once in each. The least digits sign a new ssid."""
    w = World(net)
    w.offer(S)
    w.commit(HIT + (CHEAT,))
    w.copy()
    g, low = w.p[GOOD], [(16, None)] * 99
    digits = lambda ssid: w.once.digits(GOOD, w.off[GOOD]["hd"], sig[99], ssid)
    for _ in range(40):
        hd = net.rng.bytes(48)
        hds = [hd if l == CHEAT else x for l, x in zip(S, w.hds)]
        com = g.commit(name=NAME, signers=list(S), hds=hds, tags=fold(w.p[CHEAT].tag(hd, CHEAT, GOOD) if l == CHEAT else w.off[l]["tags"][GOOD] for l in S if l != GOOD))
        if com:
            cms, total = [com["cm"]] * T, w.total()
            g.approvals.append(MSG)
            sig = g.reveal(name=NAME, cms=cms, total=total)["sig"]
            low = [min(a, b, key=lambda x: x[0]) for a, b in zip(low, zip(digits(session(w.gid, w.mu, list(S), cms, total, hds)), sig))]
    g.tick()
    w.fall()

    def pick(cms):
        for _ in range(200):
            total = w.total()
            if all(d >= a for d, (a, _) in zip(digits(session(w.gid, w.mu, list(S), cms, total, w.hds)), low)):
                break
        return total
    return w.resume(pick=pick, sig=lambda ssid: [w.once.chain(GOOD, sig[99], n, x, a, d) for n, ((a, x), d) in enumerate(zip(low, digits(ssid)))] + [sig[99]])


def ahead(strings, size):
    """The next four draws of each string that may be the state of a source."""
    out = []
    for x in [x for x in strings if len(x) == 32]:
        for _ in range(4):
            out, x = out + [H("out", [x], size)], H("next", [x], 32)
    return out


def older_image(net, runs=None):
    """An image of the good signer from before Offer shows at the fall. With runs it has made an offer before, on bytes that repeat unseen or on new ones."""
    w, b = World(net), net.rng.bytes(48)
    old = w.p[GOOD].clone()
    w.p[GOOD].supply += [b] if runs else []
    w.offer(S)
    w.commit(S)
    w.copy()
    w.true_session()
    if runs:
        old.supply += [b] if runs == "repeat" else []
        old.offer(gid=w.gid[:16], name=NAME)
    w.fall(list(old.fall()[0]) + ahead({x for x in (old.source, w.p[GOOD].source) if x}, 48))
    return w.resume()


def collision(net):
    """The digest has 3 bytes. The coordinator seeks two sums with one digest in 16,384 calls before the good signer signs, or one more sum in as many calls after."""
    net.digest_bytes = 3
    w = World(net)
    w.offer(S)
    w.commit(S)
    w.copy()
    cms, first = [w.com[j]["cm"] for j in S], w.total()
    total = lambda n: (first + n % 1024 * (np.arange(256) < 128) + n // 1024 * (np.arange(256) >= 128)) % 1024
    digest = lambda n, name: w.once.digest(GOOD, w.off[GOOD]["hd"], name, session(w.gid, w.mu, list(S), cms, total(n), w.hds))
    seen, a, b = {}, 0, None
    for n in range(1 << 14):
        if seen.setdefault(digest(n, b""), n) != n:
            a, b = seen[digest(n, b"")], n
            break
    w.ssid, w.out = w.run(w.p, cms, total(a))
    name, sd = w.out[GOOD]["sig"][99], uncover(w.ssid, S, w.out)[S.index(GOOD)]
    if b is None or digest(a, name) != digest(b, name):
        b = next((n for n in range(1 << 14) if n != a and digest(n, name) == digest(a, name)), a + 1)
    w.fall()
    turn = iter([a, b, a, b])
    return w.resume(sd=sd, pick=lambda cms: total(next(turn)), tries=4)


def step_back(net):
    """Chain values have 20 bits. The good signer signs under 128 keys. True if 40,000 calls give a value one step below a signature."""
    net.chain_bits = 20
    w, shown = World(net), {}
    w.offer(HIT + (CHEAT,))
    g = w.p[GOOD]
    for _ in range(128):
        name = net.rng.bytes(16)
        w.off[GOOD] = g.offer(gid=w.gid[:16], name=name)
        hds, total = [w.off[j]["hd"] for j in S], w.total()
        cms = [g.commit(name=name, signers=list(S), hds=hds, tags=w.tags(GOOD))["cm"]] * T
        g.approvals.append(MSG)
        sig = g.reveal(name=name, cms=cms, total=total)["sig"]
        if w.once.digits(GOOD, w.off[GOOD]["hd"], sig[99], session(w.gid, w.mu, list(S), cms, total, hds))[96] == 2:
            shown[sig[99]] = sig[96]
    names, values = list(shown), set(shown.values())
    for n in range(40000):
        name = names[n % len(names)]
        x = w.once.chain(GOOD, name, 96, n.to_bytes(32, "little"), 1, 2)
        if x in values and any(x == y == w.once.chain(GOOD, other, 96, n.to_bytes(32, "little"), 1, 2) for other, y in shown.items()):
            return True
    return False


def early_copies(net, old, again=False):
    """Copies from before Commit commit after the fall, on a list with a handle of the adversary."""
    w = World(net)
    w.offer(S)
    early = {j: w.p[j].clone() for j in HIT + (CHEAT,)}
    w.commit(S)
    w.true_session()
    w.fall()
    w.false_offer()
    w.off[GOOD]["tags"] = {j: w.p[GOOD].tag(w.off[GOOD]["hd"], GOOD, j) for j in S if j != GOOD}
    fixed, w.seen, w.out = {j: net.rng.bytes(48) for j in early}, [], {}
    for _ in range(6):
        w.snap = {j: p.clone() for j, p in early.items()}
        for j, p in w.snap.items():
            p.supply += [fixed[j]] if old else []
        w.commit(early, procs=w.snap)
        if w.resume(tries=6 if again else 1):
            return True
    return False


def honest(net):
    """Two sessions on two signer sets, with a drop by the clock between them."""
    w = World(net)
    procs = {j: Signer(net, w.rec, j, {m: x for m, x in enumerate(w.seeds) if j in HOLD[m]}) for j in range(N)}
    return signs(net, w.rec, procs)


def signs(net, rec, procs):
    for S_ in (S, (1, 2, 4, 5, 6)):
        for j in S_:
            procs[j].offer(gid=rec["gid"][:16], name=net.rng.bytes(16))
            procs[j].tick()
        if not any(sign(rec, {j: procs[j] for j in S_}, b"message", net.rng.bytes(16)) for _ in range(4)):
            return False
    return True
