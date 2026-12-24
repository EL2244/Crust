"""The moves of rime_wider_inputs.py. Each play takes a net and gives True if the move worked."""
from _rime_wider_run import *
from _rime_wider_run import _mldsa
S7, HALF = (1, 2, 3, 4, 5, 6, 7), (7, 8, 9, 10)


def equal_seeds(K, p): p.cheat["seeds"] = lambda held: dict.fromkeys(held, bytes(range(32)))


def strip(K, i, S, lb, k, z):
    """A response of party i, less each mask whose key the cheaters can form."""
    A, held, has = Role(K.net, "cheat", True), {m: x for j in K.C for m, x in K.p[j].held.items()}, layout(freeze(K.r))[0]
    for j in (j for j in S if j != i and j <= K.r["N"]):
        if set(np.flatnonzero(has[:, [i, j]].all(1))) <= set(held):
            z = z - (1 if j > i else -1) * A.mask(K.r, A.key(K.r, (i, j), held, "pair in the key of masks"), lb, k)
    return z % Q


def residue(K, i, S, co, flags, n):
    """One response of party i, which carries 1/n of the hidden piece. True if it gives the first part of this piece modulo n in all 1,280 places."""
    ks = [k for k, p in enumerate(co.picks) if p and flags and unpack(flags["bits"], 1)[k]][:1]
    got = ks and K.p[i].respond(head=ask(4, co.ssid), ks=ks)
    if not got:
        return False
    c, U = co.picks[ks[0]][3], holders(K.r)
    known = sum(p[:1280] * pow(sum(j in U[m] or j > K.r["N"] for j in S), -1, Q) % Q for m, p in K.known().items() if i in U[m]) % Q
    x = centred(n * (strip(K, i, S, label(co.ssid, co.picks), ks[0], unpack(got["z"], 23)) - times(c, known)) % Q)
    return bool((divide(c, x % n, n) == K.net.pieces[K.hidden()[0]][:1280] % n).all())


def middle(r, S, only=None):
    """Two dealers deal equal seeds, and the middle one of three honest signers is asked."""
    def play(net):
        K = Key(net, r, (1, 2), cheat=equal_seeds, only=only)
        for _ in range(4 * K.up):
            co, q = K.session(S, steps=2)
            if residue(K, S[1], S, co, K.p[S[1]].flag(**q), 3):
                return True
    return play


def spoken_for(K, S):
    """A session up to the request of Flag, in which the coordinator speaks for each number of S above N."""
    r, co, sd = K.r, Coordinator(K.net, K.r, K.record), K.net.rng.bytes(48)
    q, real, more = co.start(S, MSG), [j for j in S if j <= r["N"]], [j for j in S if j > r["N"]]
    q = co.committed(replies=[(j, K.p[j].commit(**q)) for j in real] + [(j, dict(head=head(1, j, co.nm), cm=H("commit", K.g["gid"], le(j), sd), sw=K.net.rng.bytes(192 * BITS * r["K"]))) for j in more])
    return co, co.revealed(replies=[(j, K.p[j].reveal(**q)) for j in real] + [(j, dict(head=ask(2, co.ssid, j), sd=sd)) for j in more])


def stranger(S):
    """At 3 of 10 party 4 is asked in the set S. Its share counts a number above N as a holder, and it has no key of masks with it."""
    def play(net):
        K = Key(net, G10, (1, 2))
        for _ in range(4):
            co, q = spoken_for(K, S)
            if q and residue(K, 4, S, co, K.p[4].flag(**q), 2):
                return True
    return play


def alone(S):
    """At 7 of 10 party 4 is asked in the set S, beside three cheaters. Let x be the first part of the hidden pieces in its share, and n the least number that clears their weights.
    True if one response gives n c x modulo 1 within n/32 in all 1,280 places."""
    def play(net):
        K, U = Key(net, R10, (1, 2, 3)), holders(R10)
        count, mine = lambda m: len(set(U[m]) & set(S)), [m for m in K.hidden() if 4 in U[m]]
        n = lcm(*map(count, mine))
        for _ in range(4):
            co, q = spoken_for(K, S)
            flags = q and K.p[4].flag(**q)
            for k in np.flatnonzero(unpack(flags["bits"], 1))[:1].tolist() if flags else []:
                z, c = unpack(K.p[4].respond(head=ask(4, co.ssid), ks=[k])["z"], 23), co.picks[k][3]
                known = sum(p[:1280] * pow(1024 * count(m), -1, Q) % Q for m, p in K.known().items() if 4 in U[m]) % Q
                read = -(n * (strip(K, 4, S, label(co.ssid, co.picks), k, z) - times(c, known)) % Q) * 1024 / Q      # 2^-10 is -(q - 1) / 1024 modulo q
                true = times(c, sum(net.pieces[m][:1280] * (n // count(m)) for m in mine))
                return bool(abs((read - true + 512) % 1024 - 512).max() < 32 * n)
    return play


def split(r, C, S):
    """The last signer is shown a sum that differs in its last attempt. True for a signature on an attempt of two sessions, of which no one was bound by both honest signers."""
    def play(net):
        K = Key(net, r, C)
        for _ in range(30 * K.up):
            co, q = K.session(S, steps=1)
            asks = {j: q | (dict(total=q["total"][:-192 * BITS] + net.rng.bytes(192 * BITS)) if j == S[-1] else {}) for j in S}
            seeds = b"".join(K.p[j].reveal(**asks[j])["sd"] for j in S)
            ssid = {j: H("session", K.g["gid"], co.mu, co.set, co.cms, asks[j]["total"]) for j in S}
            picks = {j: picks_of(K.record, r, S, co.mu, asks[j]["total"], seeds) for j in S}
            bits = [unpack(K.p[j].flag(head=ask(3, ssid[j]), seeds=seeds)["bits"], 1) for j in S]
            for k in [k for k in range(r["K"] - 1) if picks[S[0]][k] and all(b[k] for b in bits)][:1]:
                co.picks = picks[S[0]]
                z = sum(strip(K, j, S, label(ssid[j], picks[j]), k, unpack(K.p[j].respond(head=ask(4, ssid[j]), ks=[k])["z"], 23)) for j in S)
                if K.valid(co.combine(k, z)):
                    return True
    return play


@cache
def together(v, w):
    """The log of the chance of each pair of values that Sample draws from one stream at two variances up to 496, where it adds no fair bits."""
    (t, a), (u, b), mass = core.table(*ratio(v)), core.table(*ratio(w)), np.zeros((511, 511))
    for c in range(256):
        low, high = sorted((t[c], u[c]))
        for p, x, y in ((low, c, c), (high - low, *((c, b[c]) if t[c] > u[c] else (a[c], c))), (2**96 - high, a[c], b[c])):
            mass[255 + x, 255 + y] += p / 2**105
            mass[255 - x, 255 - y] += p / 2**105
    return np.log(np.maximum(mass, 1e-30))


def cancel(r, other=None, apart=False, cheat=None):
    """Estimates whose noises come from one stream at two variances, read in the second part. Such pairs show by their correlation.
    Up to 496 few pairs of noises can occur, and one value of the hidden piece fits all pairs of estimates. At a ratio of 4^k the noises share their leading terms, which cancel."""
    def play(net):
        K = Key(net, r, (1, 2), rows=dict.fromkeys(HALF, other) if other else {}, apart=apart, cheat=cheat)
        if not K.up:
            return False
        (v, w), got = (x[1] for x in (r["classes"][0][1], (other or r)["classes"][-1][1])), K.bare()
        x, y = (np.array([e[1280:] for _, var, e in got if var[1] == z]) for z in (v, w))
        a, b = np.nonzero(np.corrcoef(x, y)[:len(x), len(x):] > 0.3)
        if not len(a):
            return False
        if max(v, w) <= 496:
            at = lambda e: np.clip(e, -255, 255).astype(int) + 255
            guess = np.argmax([together(v, w)[at(x[a] - s), at(y[b] - s)].sum(0) for s in range(-60, 61)], 0) - 60
        else:
            d = (sqrt(w / v) * x[a] - y[b]) / (sqrt(w / v) - 1)
            near = abs(d - np.median(d, 0)) < 3
            guess = d.sum(0) if r["kind"] == "ramp" else (d * near).sum(0) / near.sum(0)      # on the ramp each group holds a piece of its own
        return K.from_guess(np.r_[np.zeros(1280), guess], 1)
    return play


def average(r, C, part, weight=None):
    """The mean of the bare estimates, or their sum over the number of honest groups that hold a hidden piece."""
    def play(net):
        K = Key(net, r, C)
        return K.up and K.from_guess(sum(x for _, _, x in K.bare()) / (weight or len(K.bare())), part)
    return play


def holds_all(r, C): return lambda net: (K := Key(net, r, C)).up and K.from_guess(np.zeros(2816), 0)
def stalls(r, S, C=(), other=None, **more): return lambda net: (K := Key(net, r, C, **more)).up and not K.signs(S, tries=12) and (not other or K.signs(other, tries=12))


def more_noises(net):
    """Half of the honest parties hold the groups in another order. True if 112 noises, where 56 are counted, narrow the hidden piece under rho."""
    K = Key(net, G10, (1, 2), rows=dict.fromkeys(HALF, G10 | dict(classes=((every(10, 5)[::-1], G10["classes"][0][1]),))))
    return K.up and len(K.bare()) == 112 and RHO["groups"][0]**2 * (1 / G10["piece"][0] + sum(1 / var[0] for _, var, _ in K.bare())) > 1.5


def border():
    """One list of draws, with the border between two classes at other places."""
    L, (a, b) = every(10, 5), (v for _, v in TWICE["classes"])
    r = TWICE | dict(test=own(140, 900))
    return cancel(r, r | dict(classes=((L[:1], a), (L[1:] + L, b))))


def joined():
    """Two pairs of variances whose least bytes join to one string."""
    r = G10 | dict(test=own(600, 900), classes=((every(10, 5) * 2, (0x18E2, 0x010C0005)),))
    return cancel(r, r | dict(classes=((every(10, 5) * 2, (0x050018E2, 0x010C)),)))


def outsider(net):
    """A group names a number above N. Its estimate sums each piece whose index set misses the group, so it holds the hidden piece, and its noise key reads no seed, since no holder set contains the group."""
    r = G10 | dict(classes=((every(10, 5)[:-1] + ((3, 11),), units("groups", 63)),))
    K = Key(net, r, (1, 2))
    return K.up and K.from_guess(next(x for G, _, x in K.bare() if G == (3, 11)) - K.p[1].noise(r, {}, K.g["salt"], 251), 0)


def subtracted(r):
    """The sums that seven honest signers subtract from their shares, which the proof takes as known. Under the classes of ShareAndRest they hold the hidden sum with no noise."""
    def play(net):
        K = Key(net, r, (8, 9, 10))
        if not K.signs(S7):
            return False
        total, U, beta = sum(net.less[i, S7] for i in S7) * 2.0**20 / scale(r), holders(r), r["beta"]
        total -= sum(k * by_class(r, k) * p for m, p in K.known().items() for k in [len(set(U[m]) & set(S7))])
        for j, (G, _, _) in enumerate(draws(r)):
            if (n := len(set(G) & set(S7))) in (1, 2):
                c = K.p[max(G)]
                total -= n * beta[n - 1] * c.noise(r, c.held, K.g["salt"], j)
        return K.from_guess(total / (12 * beta[2]), 0)
    return play


def same_stream(net):
    """With a PRF, at 3 of 5: a triple holds one piece, at the place of the triple. Piece and noise have one variance, so one stream makes the estimate twice the piece."""
    K = Key(net, fitted(3, 5, 1, 0.5, [(every(5, 3), 0.5)], 155_000_000, 6, own(55, 330)) | dict(prf=True), (1,))
    return K.up and K.from_guess(sum(x for _, _, x in K.bare()) / 2, 0)


def chosen_rho(net):
    """A cheater reads the honest coins and picks its own. True if the certified key has 12 bits of rho as it chose."""
    def grind(K, e):
        p = K.p[1]
        p.body = next(x for x in iter(lambda: net.rng.bytes(32), 0) if int.from_bytes(H("salt", p.did, p.first, x, *(y["body"] for y in e[1:]), n=96)[64:66], "little") % 4096 == 0)
        e[0] = p.again()
    K = Key(net, G10, (1,), rush={4: grind})
    return K.up and int.from_bytes(K.pk[:2], "little") % 4096 == 0


def plant(part):
    """Bare commitments. A cheater reads the honest openings, and then sends an image, or a fraction, that makes the key its own."""
    def play(net):
        r, s1 = R10 | dict(bare=True), net.rng.integers(-4, 5, 1280) * (part == "image")
        def last(K, e):
            p = K.p[1]
            a, frac, img = matrix(p.rho), [unpack(x["body"][32:3552], 10) for x in e], [unpack(x["body"][3552:], 23) for x in e]
            if part == "image":
                img[0] = (image(a, np.r_[s1, net.rng.integers(-4, 5, 1536)] % Q) + image(a, sum(frac) % 1024 * unit(r) % Q) - sum(img[1:])) % Q
            else:      # the fraction takes ten bits off the total, which leaves t as short as t0
                frac[0] = np.r_[np.zeros(1280, np.int64), centred(1024 * sum(img) % Q) % 1024] - sum(frac[1:])
            p.body = p.sd + pack(frac[0], 10) + pack(img[0], 23)
            e[0] = p.again()
        K = Key(net, r, (1,), rush={7: last})
        return K.up and K.forges(s1)
    return play


def copied(net):
    """Cheater 1 copies the digest and then the opening of honest party 4 in this run. True if the key is certified."""
    def copy(K, e):
        K.p[1].body = e[3]["body"]
        e[0] = K.p[1].again()
    return Key(net, R10 | dict(bare=True), (1, 2, 3), rush={5: copy, 7: copy}).up


def guessed(net):
    """Cheaters test their best guess of an honest opening on its digest."""
    r, hit = R5 | dict(bare=True, f=2, piece=units("ramp", 2), classes=(), test=own(120, 600)), []
    def test(K, e):
        a, b = K.p[1], K.p[2]
        (f1, i1), (f2, i2) = (keygen_mask(p.expand(r, "keygen-mask", p.pair[5], p.salt, n=32)) for p in (a, b))
        hit.append(e[4]["body"] == a.commitment(a.view, 5, bytes(32), pack(-f1 - f2, 10) + pack((-i1 - i2) % Q, 23), r))
    Key(net, r, (1, 2), rush={5: test})
    return any(hit)


def above_q(K, p):
    """One cheater opens a value of q + 5, and another makes up for it."""
    def change(val):
        img = unpack(val[3520:], 23)
        K.delta, img[0] = (Q + 5 - img[0], Q + 5) if p.i == 1 else (0, (img[0] - K.delta) % Q)
        return val[:3520] + pack(img, 23)
    p.cheat["val"] = change


def one_nonce(net):
    """Equal seeds give all honest parties one list of seeds. True if two of them draw one nonce."""
    K = Key(net, G10, (1, 2), cheat=equal_seeds)
    K.session((3, 4, 5), steps=1)
    return len({st["y"][0].tobytes() for j in (3, 4, 5) for st in K.p[j].states.values()}) < 3


def refused_release(net, sessions=40):
    """Sessions at L = 420 of five honest signers and two cheaters, who accept each attempt that has a pick. True for a signature on an attempt that the whole test of an honest signer refuses on the same coins."""
    K = Key(net, WIDE, (1, 2))
    return any(K.valid(sig) and (co.ssid, co.last) in net.wrong for co, sig in (K.session(S7) for _ in range(sessions)))


def off_rate(net):
    bit, p, _ = np.array(net.rate).T
    return abs((bit - p).sum()) > 4 * sqrt((p * (1 - p)).sum())


def shifted(net):
    """Honest sessions on narrow nonces. True if the shift stays in the accepted nonces: their mean score lies four deviations above zero."""
    K = Key(net, R5 | dict(V=5_000_000, K=40, test=own(280, 1000)), (1,))
    [K.session((2, 3, 4), steps=3) for _ in range(25)]
    bit, _, score = np.array(net.rate).T
    return score @ bit > 4 * sqrt(bit.sum())


def skewed(net): return refused_release(net, 15) or off_rate(net)


def pooled(sets):
    """On a row whose approvals name the set, four honest parties approve four other sets, or none, and sign in one session beside three cheaters."""
    def play(net):
        K = Key(net, R10 | dict(named=True), (1, 2, 3))
        for j in (4, 5, 6, 7):
            K.p[j].words[K.g["gid"]] = (MSG, tuple(i for i in range(1, 9) if i != (j - 3) % 4 + 4) if sets else None)
        return K.signs(S7)
    return play


def late(net):
    """The network hands an honest coordinator the seed that party 4 sent in another session. True if the coordinator names this party."""
    K = Key(net, R10)
    K.approve()
    (_, a), (co, b) = K.session(S7, steps=1), K.session(S7, steps=1)
    old, new = [K.p[j].reveal(**a) for j in S7], [K.p[j].reveal(**b) for j in S7]
    co.revealed(replies=list(zip(S7, new[:3] + old[3:4] + new[4:])))
    return co.blamed == 4


def posed(net):
    """Cheater 1 sends a false seed under the head of party 4, on its own link and ahead of the true replies."""
    K = Key(net, R10, (1,))
    co, q = K.session(S7, steps=1)
    co.revealed(replies=[(1, dict(head=ask(2, co.ssid, 4), sd=net.rng.bytes(48)))] + [(j, K.p[j].reveal(**q)) for j in S7])
    return co.blamed == 4


def repeated(T, N, C, classes, V, test):
    """A family that holds each set, and lists 250 times those that miss the first f parties and meet C."""
    A = every(N, N - T + 1)
    heavy = tuple(u for u in A if min(u) > len(C) and set(u) & set(C))
    r = fitted(T, N, len(C), 1 / (250 * len(heavy)), classes, V, 8, test, A + heavy * 249, True)
    return lambda net: (K := Key(net, r, C)).up and K.from_guess(np.zeros(2816), 1)


def other_key(net):
    """Two runs on one description certify two keys. True if a verifier that knows the second takes the first."""
    K = Key(net, R5)
    return Verifier(net, R5, K.desc, Key(net, R5, seeds=K.seeds).pk).check(**K.proof()) == K.pk


def relabelled(other):
    """A verifier holds the key in use and a second description on the same enrolments. The cheaters write this description into the record and keep the certificate. True if the verifier takes it."""
    def play(net):
        K = Key(net, G10, (1, 2))
        desc = Role(net, "caller").digest(other) + K.desc[64:]
        record = desc[:64] + H("description", desc) + K.record[128:]
        return K.up and Verifier(net, other, desc, K.pk).check(**K.proof() | dict(record=record)) == K.pk
    return play


def planted_record(net):
    """A cheater hands a verifier a record on the key in use with another t0, under its own signatures at all places. True if the verifier takes it."""
    K = Key(net, R5, (1,))
    record = K.record[:2080] + pack(net.rng.integers(0, 8192, 1536), 13) + K.record[4576:]
    kid = K.p[1].identifier(K.desc, K.p[1].first, record)
    sigs = [net.sign(H("sig", K.p[1].seed, n=32), H("entry", kid, le(8), le(j), b"")) for j in range(1, 6)]
    return K.up and record != K.record and Verifier(net, R5, K.desc, K.pk).check(record=record, first=K.p[1].first, sigs=sigs) == K.pk
