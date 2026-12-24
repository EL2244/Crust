"""Rime under two counts: keys, counts and sessions (sections 6, 7 and 9 of specs/rime-capped.md)."""
from capped import *
from core import HK, ID, PIECE, Abort, Reader, centred, pair_number, sample, xor
from keygen import SIG, identity, identity_sign, identity_verifies, make_box, open_box
from rows import row


# 6. Keys

def others(P, i): return le(2**P.T - 1 - 2**(i - 1), ceil(P.T, 8))


def Pair(P, b):
    """Lines 4 and 5 of KeyCheck. StopIteration if b runs out."""
    signs, rest, c, I = num(b[:8]), iter(b[8:]), np.zeros(256, np.int64), []
    for i in range(207, 256):
        j = next(x for x in rest if x <= i)
        c[i], c[j] = c[j], 1 - 2 * (signs >> i - 207 & 1)
    for rho in range(6):
        part = set()
        for i in range(256 - P.m, 256):
            x = next(x for x in rest if x <= i)
            part.add(i if x in part else x)
        I += [256 * rho + x for x in sorted(part)]
    return I, c


def Hits(P, key, sid, U, x, r, first=0):
    label, hits = HR(b"check", [sid, U, le(r, 1)]), [0] * len(P.counts)
    for s in range(first, P.nc):
        try:
            I, c = Pair(P, b"".join(F(key, CHECK, 3 * s + i, label) for i in range(3)))
            value = E(P, I, times(c, x)) if passes(c) else 0
        except StopIteration:
            value = None
        hits = [h + (value is None or value > 2**56 * (P.lv + z * P.dl)) for z, h in enumerate(hits)]
    return hits


def KeyCheck(P, key, sid, U, x, r):
    x1, x2 = x[:N1], x[N1:]
    if not all(-2**nb <= part.min() and part.max() < 2**nb for part, nb in ((x1, P.nb1), (x2, P.nb2))):
        return False
    if P.a1 * P.X2 * int(x1 @ x1) + P.a2 * P.X1 * int(x2 @ x2) > P.nr * P.X1 * P.X2:
        return False
    return all(h <= bound for h, bound in zip(Hits(P, key, sid, U, x, r), P.counts))


def Draw(P, seed, sid, U, r):
    """The key of a piece and its draw r."""
    key = HR(b"piece/key", [seed, sid, U], 32)
    x = sample(Record(n1=N1, n2=N2), key, PIECE, HR(b"piece", [sid, U, le(r, 1)]), (P.X1, 1), (P.X2, 1))
    require(x is not None, "no piece")
    return key, x


def Piece(P, seed, sid, U):
    for r in range(64):
        key, x = Draw(P, seed, sid, U, r)
        if KeyCheck(P, key, sid, U, x, r):
            return x, r
    require(False, "no draw passes the key check")  # (V5)


def describe(number, name, keys, dates=None):
    require(all(len(k) == 2592 for k in keys) and len(name) < 256, "a key or name of another length")  # (V1)
    T, tail = len(keys), b"".join(le(x, 8) for x in dates or [])
    return bytes([1, 20, T, T, len(name), number, bool(dates)]) + tail + name + b"".join(keys)


def read_description(b):
    r = Reader(b)
    version, suite, T, N, size, number, way = r.take(7)
    P = row(number)
    require(version == 1 and suite == 20 and N == T and P and P.T == T and way < 2, "description")  # (V1)
    start, end = (r.number(8), r.number(8)) if way else (0, 1)
    require(start < end <= start + 2**32, "dates")
    name, keys = r.take(size), {l: r.take(2592) for l in range(1, T + 1)}
    r.done()
    require(len(set(keys.values())) == T, "two keys are equal")
    return Record(P=P, way=way, start=start, end=end, name=name, keys=keys, pid=HK(b"description", [b]))


def KeyId(key, sid, i, l): return F(key, ID, pair_number(i, l), HR(b"id", [sid]))[:64]


def honest(name, i, value): return value  # A test puts another function in its place, which changes a value that party i sends or gets.


class Views:
    """What a party and the coordinator both keep of a run: the entries so far, and the views that hash them."""

    def __init__(self, description):
        self.d = read_description(description)
        self.T, self.views, self.entries = self.d.P.T, [self.d.pid], [None]

    def read(self, r, j):
        """The entry of party j in the open round, and its signature in round 2."""
        k, above = len(self.views), self.T - j
        return r.take([96 + 64 * above, 1568 + 32, 128 * above + 128 + 4416, 48][k - 1]), r.take(SIG * (k == 2))

    def signed(self, j, entry): return HK(b"round", [self.views[1], le(2, 2), le(j, 2), HK(b"entry", [entry])])
    def coin_digest(self, j, coin): return HR(b"dkg/coin", [self.d.pid, le(j, 2), coin])
    def deal_digests(self, j): return b"".join(HR(b"dkg/deal", [self.d.pid, le(j, 2), le(l, 2), b""]) for l in range(j + 1, self.T + 1))
    def image_pad(self, j, opening): return HR(b"dkg/image", [self.views[2], le(j, 2), opening], 64 + 4416)

    def close(self, listed, own=0):
        """Tests the public part of each entry, and forms the next view."""
        k, entries = len(self.views), {j: entry for j, (entry, _) in listed.items()}
        def each(test, holds, signed=False): return [require(holds(j, x), test, j * signed) for j, x in entries.items()]  # Only (V4) names a party.
        if k == 1:
            each("empty deal", lambda j, x: x[96:] == self.deal_digests(j))  # (V2)
        if k == 2:
            each("signature", lambda j, x: j == own or identity_verifies(self.d.keys[j], b"round", self.signed(j, x), listed[j][1]))  # (V3)
            each("encapsulation key", lambda j, x: fips.kem_key_valid(x[:1568]), True)  # (V4)
            each("coin", lambda j, x: self.coin_digest(j, x[1568:]) == self.entries[1][j][32:96], True)  # (V4)
            both = HR(b"dkg/rho", [self.views[1], b"".join(x[1568:] for x in entries.values())], 96)
            self.rho, self.sid = both[:32], both[32:]
        if k == 4:
            clear = {j: xor(self.entries[3][j][-4480:], self.image_pad(j, x)) for j, x in entries.items()}
            each("opening", lambda j, x: clear[j][:64] == bytes(64))  # (V7)
            each("image", lambda j, x: (unpack(clear[j][64:], 23) < q).all())  # (V7)
            ids = [x[64 * (self.T - j):-4480] for j, x in self.entries[3].items()]
            self.public = self.rho + self.sid + b"".join(ids + [clear[j][64:] for j in reversed(clear)])  # U_T is the least set
        self.entries.append(entries)
        self.views.append(HK(b"view", [self.views[-1], le(k, 2), b"".join(HK(b"entry", [x]) for x in entries.values()), b""]))

    def public_data(self, description): return le(len(description), 4) + description + self.views[4] + self.public


def Run(description, seed, fresh, early, change=honest):
    """One party's run. It yields each message, is sent each reply, and ends at its first failed test."""
    v = Views(description)
    d, T, views, kappa = v.d, v.T, v.views, {}
    i = place(d, seed)
    require(not d.way or d.start <= early <= d.end, "clock")  # (V1)
    require(fresh not in (bytes(32), seed), "fresh")
    run = HK(b"run", [seed, d.pid, fresh])
    def draw(*name): return HK(b"draw", [run, views[-1], *name])
    role = draw(b"role")
    def deal(name, x=bytes(2), size=32): return HR(b"dkg/draw", [role, name, x], size)
    def pair(key, l, m, ct): return HK(b"pair", [key, views[2], le(l, 2), le(m, 2), ct])
    def pair_key(ps): return HR(b"dkg/pairkey", [HK(b"give", [ps])], 32)

    def exchange(entry, private=b""):
        k = len(views)
        entry = change(f"entry {k}", i, entry)
        sig = identity_sign(seed, b"round", v.signed(i, entry), draw(b"sig")[:32]) if k == 2 else b""
        r = Reader((yield entry + sig + private))
        listed, cts = {j: v.read(r, j) for j in d.keys}, {j: r.take(1568) for j in range(1, i) if k == 3}
        r.done()
        require(listed[i] == (entry, sig), "own entry")  # (V2)
        for j, ct in cts.items():
            ps = pair(fips.kem_decaps(dk, ct), j, i, ct)
            require(split(listed[j][0], 64)[i - j - 1] == HK(b"tag", [ps, b""]), "tag")  # (V6); (V2) has tested the digests of the deals
            kappa[j] = pair_key(ps)
        v.close(listed, i)

    yield from exchange(draw(b"nonce")[:32] + v.coin_digest(i, deal(b"coin")) + v.deal_digests(i))
    ek, dk = fips.kem_keygen(*split(draw(b"kem"), 32))
    yield from exchange(ek + deal(b"coin"))
    tags, private = b"", b""
    for l in range(i + 1, T + 1):
        ek = v.entries[2][l][:1568]
        key, ct = fips.kem_encaps(ek, draw(b"m", le(l, 2), ek)[:32])
        ps = pair(key, i, l, ct)
        tags, private, kappa[l] = tags + HK(b"tag", [ps, b""]), private + ct, pair_key(ps)
    root, seed_U = deal(b"root"), deal(b"seed", others(d.P, i))
    kappa[i], (x, r) = HR(b"root/key", [root])[:32], Piece(change("row", i, d.P), seed_U, v.sid, others(d.P, i))
    op, t = deal(b"opening", views[2], 48), change("image", i, pack(image(v.rho, x >> 10), 23))
    ids = b"".join(KeyId(kappa[l], v.sid, i, l) for l in range(i, T + 1))
    yield from exchange(tags + ids + xor(bytes(64) + t, v.image_pad(i, op)), private)
    yield from exchange(op)
    g = group(description, views[4], v.public)
    box = change("box", i, make_box(seed, g.gid, i, root + b"".join(kappa[l] for l in d.keys if l != i) + seed_U + le(r, 1)))
    Load(g, i, open_box(seed, g.gid, i, box))
    yield box + identity_sign(seed, b"certify", HK(b"certify", [g.gid, le(i, 2), box]), draw(b"sig")[:32])


def KeyGen(description, seeds, fresh, log=lambda name, value: None, early=0, change=honest):
    """An honest coordinator between the runs of all parties, which read early on a clock that is never ahead. It returns the recovery data."""
    v, runs = Views(description), {i: Run(change("description", i, description), seeds[i], change("fresh", i, fresh[i]), change("early", i, early), change) for i in seeds}
    replies = {i: None for i in runs}
    for k in range(1, 6):
        for i in runs:
            log(f"Keygen {k - 1} to {i}", replies[i] or b"")
        sent = {i: change(f"message {k}", i, run.send(replies[i])) for i, run in runs.items()}
        for i in runs:
            log(f"Keygen {k - 1} from {i}", sent[i])
        if k == 5:
            break
        listed, private = {}, {}
        try:
            for j in runs:
                r = Reader(sent[j])
                listed[j] = v.read(r, j)
                private |= {(j, l): r.take(1568) for l in range(j + 1, v.T + 1) if k == 3}
                r.done()
            if all(change("tests of the coordinator", i, True) for i in runs):  # A test switches them off, to reach those of the parties.
                v.close(listed)
            else:
                v.views.append(None)
        except Abort as why:
            raise Abort(f"{why} at the coordinator", why.party)
        everyone = b"".join(entry + sig for entry, sig in listed.values())
        replies = {i: change(f"reply {k}", i, everyone + b"".join(private.get((l, i), b"") for l in runs)) for i in runs}
    for j in runs:
        require(len(sent[j]) == 32 * v.T + 97 + SIG, "certification")
    data = v.public_data(description) + b"".join(sent.values())
    Check(data)
    for i in runs:
        log(f"Keygen 5 to {i}", data)
    return data


def place(d, seed):
    i = {key: l for l, key in d.keys.items()}.get(identity(seed)[0])
    require(i, "no place")  # (V1)
    return i


def group(description, view, public):
    g = read_description(description)
    T, p = g.P.T, Reader(public)
    g.gid, g.rho, g.sid = HK(b"group", [g.pid, view, HK(b"public", [public])]), p.take(32), p.take(64)
    g.ids, g.images = {l: split(p.take(64 * (T - l + 1)), 64) for l in g.keys}, {l: p.mod_q(N2) for l in reversed(g.keys)}
    g.t1 = fips.power2round(sum(g.images.values()) % q)[0]
    g.pk = fips.pk_encode(g.rho, g.t1)
    return g


def Check(data):
    r = Reader(data)
    description = r.take(r.number(4))
    T = read_description(description).P.T
    g = group(description, r.take(64), r.take(96 + 32 * T * (T + 1) + 4416 * T))
    g.boxes = {}
    for l in g.keys:
        g.boxes[l], sig = r.take(32 * T + 97), r.take(SIG)
        require(identity_verifies(g.keys[l], b"certify", HK(b"certify", [g.gid, le(l, 2), g.boxes[l]]), sig), "certification")  # (V10)
    r.done()
    return g


def Load(g, i, secret):
    r = Reader(secret)
    keys = {i: HR(b"root/key", [r.take(32)])[:32]} | {l: r.take(32) for l in g.keys if l != i}
    seed_U, number = r.take(32), r.number(1)
    require(all(KeyId(keys[l], g.sid, i, l) == g.ids[min(i, l)][abs(i - l)] for l in keys) and number < 64, "keys")  # (V8)
    x = Draw(g.P, seed_U, g.sid, others(g.P, i), number)[1]
    require((image(g.rho, x >> 10) == g.images[i]).all(), "piece")  # (V8)
    return Record(g=g, i=i, kappa=keys[i], x=x, r=number)


def Recover(seed, description, data):
    require(data.startswith(le(len(description), 4) + description), "another description")
    g = Check(data)
    i = place(g, seed)
    return Load(g, i, open_box(seed, g.gid, i, g.boxes[i]))


# 7. Counts

class Counts:
    def __init__(self, g, i, made=None):
        """By a clock, made is the date late at which the process makes its counts (the start date unless named)."""
        P = self.P = g.P
        self.made = made if made is not None else g.start if g.way else 0
        require(not g.way or g.start <= self.made <= g.end, "made")
        self.g, self.i, self.att, self.res, self.top, self.mark, self.U, self.pending, self.slots = g, i, 0, 0, 0, 0, [0] * 128, [], {}
        self.Gs, self.Hs = np.zeros(128, np.int64), np.zeros((6, 256, 256), np.int64)
        self.bounds = [P.Qa, P.Q, P.B1, P.B2]
        self.Qa, self.Q, self.B1, self.B2 = [0] * 4 if g.way else self.bounds

    def tick(self, elapsed, late):  # (S4)
        span = self.g.end - self.g.start
        if self.g.way and self.g.start <= late <= self.g.end:
            self.Qa, self.Q, self.B1, self.B2 = (max(a, b * min(elapsed, late - self.g.start, late - self.made) // span) for a, b in
                                                 zip((self.Qa, self.Q, self.B1, self.B2), self.bounds))

    def Holds(self, x):
        """The two tests, on U and on top."""
        n = sum(map(len, self.slots.values())) + x
        return max(self.U) + n * 4 * PEAK * 256 <= self.B1, self.top + n * 4 * PEAK * self.P.bB <= self.B2

    def Charge(self, I, ctilde):
        if len(self.pending) == 64:
            self.Fold()
        self.U = [u + s for u, s in zip(self.U, Spec(fips.sample_in_ball(65, ctilde)).tolist())]
        self.top += PEAK * self.P.bB
        self.pending.append((ctilde, I))

    def Fold(self):
        for ctilde, I in self.pending:
            c = fips.sample_in_ball(65, ctilde)
            C = np.array([rotate(c, j) for j in range(256)]).T
            self.Gs += auto(c)
            for rho, places in enumerate(split(np.array(I) % 256, self.P.m)):
                self.Hs[rho] += C[places].T @ C[places]
        self.pending = []

    def form(self, rho):
        line, at = np.concatenate([self.Gs, [0], -self.Gs[:0:-1]]), np.arange(256)
        return self.P.bA * line[abs(at[:, None] - at)] + (self.P.bB - self.P.bA) * self.Hs[rho]

    def Under(self, mu):
        for rho in range(6):
            D = mu * np.eye(256, dtype=np.int64) - self.form(rho)
            d = int(abs(D).max())
            if d == 0 or Factor(D * 2**((2**60 // d).bit_length() - 1) - 2**39 * np.eye(256, dtype=np.int64), 256) is None:
                return False
        return True

    def Reset(self):
        self.Fold()
        lo, hi = max(int(self.form(rho).diagonal().max()) for rho in range(6)), self.top
        for _ in range(12):
            if hi > lo + 1:
                mu = (lo + hi) // 2
                lo, hi = (lo, mu) if self.Under(mu) else (mu, hi)
        self.top, self.mark = hi, self.res

    def matrices(self):
        low = np.tril_indices(256)
        return np.concatenate([self.Gs] + [h[low] for h in self.Hs]).astype("<i4").tobytes() if self.Gs[0] else b""

    def head(self):
        body = self.g.gid + le(self.i, 2) + b"".join(le(x, 8) for x in [self.att, self.res, self.mark, self.top] + self.U)
        body += H(b"matrices", [self.g.gid, le(self.i, 2), self.matrices()]) + le(len(self.pending), 1)
        body += b"".join(ctilde + le(sum(1 << p for p in I), 192) for ctilde, I in self.pending)
        return body + H(b"counts", [body])

    def load(self, head, matrices):  # (S2)
        r, P, low = Reader(head), self.P, np.tril_indices(256)
        require(r.take(66) == self.g.gid + le(self.i, 2) and len(matrices) in (0, 4 * (128 + 6 * len(low[0]))), "not these counts")
        self.att, self.res, self.mark, self.top, *self.U = (r.number(8) for _ in range(132))
        require(r.take(64) == H(b"matrices", [self.g.gid, le(self.i, 2), matrices]), "matrices")
        self.pending = [(r.take(48), np.flatnonzero(r.codes(1, N2)).tolist()) for _ in range(r.number(1))]
        require(r.rest() == H(b"counts", [head[:-64]]) and len(self.pending) <= 64, "head")
        require(self.att <= P.Qa and self.mark <= self.res <= P.Q and all(self.Holds(0)), "bounds")
        for ctilde, I in self.pending:
            require((np.bincount(np.array(I, np.int64) // 256, minlength=6) == P.m).all() and passes(Ball(ctilde)), "pair")
        if matrices:
            x = np.frombuffer(matrices, "<i4").astype(np.int64)
            self.Gs = x[:128]
            for h, part in zip(self.Hs, x[128:].reshape(6, -1)):
                h[low] = h.T[low] = part
        n = self.res - len(self.pending)
        require(n >= 0 and bool(matrices) == (n > 0) and self.Gs[0] == 49 * n >= max(abs(self.Gs).max(), abs(self.Hs).max()), "folded pairs")
        return self


# 9. A session. Requests and replies are bytes.

STEPS = ["Commit", "Open", "Refine", "Reveal", "Sign", "Respond"]


def flags(values): return pack(np.array(values, np.int64), 1)
def echo(request): return H(b"echo", [request], 16)
def cue(seed, n, a): return H(b"fresh", [seed, le(n, 2), le(a, 2)], 8)


class Party:
    """One party with its counts and its states. A failed check raises Abort, and the state and its slots are gone."""

    def __init__(self, key, counts=None, now=(0, 0)):
        self.key, self.g, self.P, self.states, self.now = key, key.g, key.g.P, {}, now
        self.counts = counts or Counts(key.g, key.i)

    def take(self, name, request, *more):
        """A request as it is sent, for the step name. It tests the head, runs the step on the rest and puts the echo in front."""
        cm, fits = request[1:65], len(request) >= 73 and request[0] == STEPS.index(name) + 1
        if name == "Commit":
            require(fits and len(request) == 73 and cm == self.g.gid, "step 0")
            return echo(request) + self.Commit(*more)
        reply = self.step(name, cm + request[73:], *more, fits=fits)
        return reply and echo(request) + reply

    def Commit(self, fresh):
        g, P, i = self.g, self.P, self.key.i
        tk = F(self.key.kappa, TOKEN, 0, H(b"token", [g.gid, le(i, 2), fresh]))[:64]
        nonces, seeds = [list(Nonce(P, g.rho, tk, j)) for j in range(P.K)], H(b"seeds", [tk], 96)
        (cm, p), (cm1, p1, p2) = Low(g, i, seeds[:48]), High(g, i, seeds[48:])
        self.states[cm] = Record(step="Open", tk=tk, nonces=nonces, seeds=seeds, pair=cm + cm1, p2=p2)
        return cm + cm1 + b"".join(EncA(P, (nonces[j][1] + p[j] + P.L * p1[j]) % (16 * P.L)) for j in range(P.K))

    def step(self, name, request, *more, fits=True):
        """(V11) and (C0) around one step after Commit, on cm and the bytes after the head."""
        cm = request[:64]
        if cm not in self.states or self.states[cm].step != name:
            return None
        s = self.states.pop(cm)
        try:
            require(fits and self.counts.g.gid == self.g.gid and self.counts.i == self.key.i, "C0")
            require((name == "Open") != bool(self.counts.slots.get(cm)), "slots")
            reply = getattr(self, name)(s, cm, Reader(request[64:]), *more)
        except Abort:
            if name == "Open":
                raise
            self.counts.slots.pop(cm, None)
            raise
        self.states[cm] = s
        return reply

    def Expire(self, cm):
        self.states.pop(cm, None)
        self.counts.slots.pop(cm, None)

    def Open(self, s, cm, r):
        P, n = self.P, self.counts
        pairs, sums = r.take(128 * P.T), r.rest()
        r = Reader(sums)
        s.S, s.pairs = [DecA(P, r) for _ in range(P.K)], split(pairs, 128)
        r.done()
        require(s.pairs[self.key.i - 1] == s.pair, "own pair")  # (C1)
        n.tick(*self.now)
        if n.att + P.K <= n.Qa and n.Holds(P.ns) == (True, False) and n.mark < n.res:
            n.Reset()
        require(n.att + P.K <= n.Qa and all(n.Holds(P.ns)), "counts")  # (C2)
        n.att, n.slots[cm] = n.att + P.K, set(range(P.ns))
        s.vw, s.step = H(b"view", [self.g.gid, pairs, sums]), "Refine"
        return s.seeds[:48]

    def Refine(self, s, cm, r):
        g, P = self.g, self.P
        s.sd, named = split(r.take(48 * P.T), 48), r.codes(1, P.K)
        s.e = {j: r.number(2) for j in range(P.K) if named[j]}
        r.done()
        low = [Low(g, l + 1, sd) for l, sd in enumerate(s.sd)]
        require(all(x[0] == pair[:64] for x, pair in zip(low, s.pairs)), "low opening")  # (C3)
        s.p, s.I, s.kept, out = [x[1] for x in low], {}, set(), b""
        for j, offset in s.e.items():
            s.I[j] = Places(g, s, j, offset)
            keep, fine_part, n = Finer(P, s.tk, j, *s.nonces[j][1:], s.I[j]) if s.I[j] else (False, None, None)
            if keep:
                s.nonces[j][2], out = n, out + EncB(P, (fine_part + s.p2[j]) % P.L2)
                s.kept.add(j)
        s.step = "Reveal"
        return flags([j in s.kept for j in range(P.K)]) + out

    def Reveal(self, s, cm, r, approves=lambda gid, ctx, msg: False):
        live = r.codes(1, self.P.K)
        s.S1 = {j: DecB(self.P, r) for j in range(self.P.K) if live[j]}
        ctx, msg = r.take(r.number(1)), r.rest()
        require(set(s.S1) <= s.kept and approves(self.g.gid, ctx, msg), "not kept, or not approved")  # (C5), (C6)
        s.mu, s.step = fips.message_hash(self.g.pk, ctx, msg), "Sign"
        return s.seeds[48:]

    def Sign(self, s, cm, r):
        g, P = self.g, self.P
        high = [High(g, l + 1, sd) for l, sd in enumerate(split(r.take(48 * P.T), 48))]
        r.done()
        require(all(x[0] == pair[64:] for x, pair in zip(high, s.pairs)), "high opening")  # (C7)
        s.p1, s.p2, s.flagged = [x[1] for x in high], [x[2] for x in high], {}
        for j in s.S1:
            (_, ctilde, c), (y, _, n) = Challenge(g, s, j), s.nonces[j]
            if passes(c) and Admit(P, s.I[j], c) and Accept(e(P, s.I[j], times(c, self.key.x), y, n), Bytes(s.tk, COIN, j, 0, 0, 12)):
                s.flagged[j] = ctilde, c
        s.step = "Respond"
        return flags([j in s.flagged for j in range(P.K)])

    def Respond(self, s, cm, r):
        P, n, rest = self.P, self.counts, r.rest()
        wanted = [num(x) for x in split(rest, 2)]
        slots = {j % P.ns for j in wanted}
        n.tick(*self.now)
        require(len(rest) % 2 == 0 and wanted == sorted(set(wanted)), "list")  # (C0)
        require(wanted and set(wanted) <= set(s.flagged) and len(slots) == len(wanted) and slots <= n.slots[cm]
                and n.res + len(wanted) <= n.Q, "not to be answered")  # (C8)
        n.res, n.slots[cm] = n.res + len(wanted), n.slots[cm] - slots
        for j in wanted:
            n.Charge(s.I[j], s.flagged[j][0])
        z = [s.nonces[j][0] + times(s.flagged[j][1], self.key.x[:N1] >> 10) for j in wanted]
        s.flagged = {j: x for j, x in s.flagged.items() if j % P.ns not in slots}
        fit = [-2**18 <= x.min() and x.max() < 2**18 for x in z]
        return flags(fit) + b"".join(pack(x + 2**18, 19) for x, ok in zip(z, fit) if ok)


def best_offset(g, v, j):
    """The offset of least score, the first at a tie."""
    P, A = g.P, [fips.ntt_inverse(fips.expand_a(65, g.rho)[:, s]) for s in (0, 1)]
    if not hasattr(g, "steps"):
        first = np.array([rotate(A[0], x) for x in range(512)])
        g.steps = [((((first + rotate(A[1], x)) % q + P.dA // 2) // P.dA) % P.L).astype(np.uint8) for x in range(128)]
    b, cost = ((v.S[j] - sum(p[j] for p in v.p)) % P.L).astype(np.uint8), score(P, np.arange(2 * P.L) % P.L).astype(np.int32)
    return int(np.argmin(np.concatenate([cost[b + x].sum(1) for x in g.steps])))


def Combine(g, w1, ctilde, z):
    z, c = centred(z), fips.sample_in_ball(65, ctilde)
    r = image(g.rho, np.concatenate([z, -times(c, g.t1 << 13)]))
    h = fips.high_bits(r) != w1
    if abs(z).max() < 2**19 - 196 and (fips.use_hint(h, r) == w1).all() and h.sum() <= 55:
        return fips.sig_encode(65, ctilde, z, h)


def best_offsets(g, v): return {j: x for j in range(g.P.K) if Places(g, v, j, x := best_offset(g, v, j))}
def first_agreed(g, v): return [j for j in v.agreed if j % g.P.ns not in v.used][:1]


def read(S, replies, how):
    """Reads the reply of each signer to its end. A reply that fails a length, an encoding or a test in how names its sender."""
    out = []
    for i, reply in zip(S, replies):
        try:
            r = Reader(reply)
            out.append(how(r))
            r.done()
        except Abort as error:
            raise Abort(str(error), i)
    return out


def committed(P): return lambda r: r.take(128) and [DecA(P, r) for _ in range(P.K)]


def within(P, r, allowed):
    """The attempts whose bits are set, which must be in play."""
    on = np.flatnonzero(r.codes(1, P.K)).tolist()
    require(set(on) <= set(allowed), "a bit out of play")
    return on


def refined(P, named): return lambda r: {j: DecB(P, r) for j in within(P, r, named)}


def opened(S, values, digests, why):
    """(C3) or (C7) at the coordinator."""
    for i, x, cm in zip(S, values, digests):
        require(x[0] == cm, why, i)


def Near(g, l, k, c, z):
    """Whether a response of party l lies near its coarse point k."""
    gap = centred(image(g.rho, np.concatenate([z, -times(c, g.images[l])])) - gA(g.P, k))
    return abs(gap).max() <= g.P.hA * g.P.dA + 1 + 49 * 2**(g.P.nb2 - 10)


def session(parties, seed, fresh, ctx, msg, offsets=best_offsets, wanted=first_agreed, log=lambda name, value: None, approved=None,
            authentic=False, change=lambda name, i, value: value):
    """An honest coordinator on a seed of 32 fresh bytes, whose choices are offsets(g, v) and wanted(g, v). It returns a signature or None.
    With no message it stops after step 3 and leaves the session open. The parties approve msg, or approved if given.
    On authentic links it also tests single responses if no signature results. A test may change requests and replies."""
    g, P, v, steps = parties[0].g, parties[0].P, Record(), {"Offline": 0, "Online": 0}
    S = range(1, P.T + 1)

    def ask(phase, name, body, *more):
        """One round. Each party gets the arguments more, but at Commit its own fresh bytes. It returns the replies without their echoes."""
        sent = [le(STEPS.index(name) + 1, 1) + cm + cue(seed, sum(steps.values()), a) + body for a, cm in enumerate(cms)]
        requests = [change(name, i, x) for i, x in zip(S, sent)]
        replies = [x.take(name, r, *([b] if name == "Commit" else more)) for x, r, b in zip(parties, requests, fresh)]
        replies = [change("reply to " + name, i, x or b"") for i, x in zip(S, replies)]
        for way, messages in ("to", requests), ("from", replies):
            for i, message in zip(S, messages):
                log(f"{phase} {steps[phase]} {way} {i}", message)
        steps[phase] += 1
        require(all(replies), "silence")
        require(all(x[:16] == echo(r) for x, r in zip(replies, sent)), "echo")
        return [x[16:] for x in replies]

    require(any(change("seed", 2, seed)), "seed")
    cms = [g.gid] * P.T
    first = ask("Offline", "Commit", b"")
    sent, cms, pairs = read(S, first, committed(P)), [x[:64] for x in first], b"".join(x[:128] for x in first)
    v.cm, v.S = cms[0], [sum(x[j] for x in sent) % (16 * P.L) for j in range(P.K)]
    sums = b"".join(EncA(P, x) for x in v.S)
    v.vw, v.sd = H(b"view", [g.gid, pairs, sums]), read(S, ask("Offline", "Open", pairs + sums), lambda r: r.take(48))
    low = [Low(g, l, sd) for l, sd in zip(S, v.sd)]
    opened(S, low, cms, "low opening")
    v.p = [x[1] for x in low]
    v.e, sig = offsets(g, v), None
    v.I = {j: Places(g, v, j, x) for j, x in v.e.items()}
    named = flags([j in v.e for j in range(P.K)]) + b"".join(le(x, 2) for x in v.e.values())
    kept = read(S, ask("Offline", "Refine", b"".join(v.sd) + named), refined(P, v.e))
    v.S1 = {j: sum(x[j] for x in kept) % P.L2 for j in range(P.K) if all(j in x for x in kept)}
    if msg is None:
        return None
    if v.S1:
        body = flags([j in v.S1 for j in range(P.K)]) + b"".join(EncB(P, x) for x in v.S1.values())
        seeds = ask("Online", "Reveal", body + le(len(ctx), 1) + ctx + msg, lambda *asked: asked == (g.gid, ctx, msg if approved is None else approved))
        seeds = read(S, seeds, lambda r: r.take(48))
        high, v.mu = [High(g, l, sd) for l, sd in zip(S, seeds)], fips.message_hash(g.pk, ctx, msg)
        opened(S, high, [x[64:128] for x in first], "high opening")
        v.p1, v.p2 = [x[1] for x in high], [x[2] for x in high]
        flagged = read(S, ask("Online", "Sign", b"".join(seeds)), lambda r: within(P, r, v.S1))
        v.agreed, v.used = [j for j in v.S1 if all(j in x for x in flagged)], set()
        while not sig and (want := wanted(g, v)):
            v.used |= {j % P.ns for j in want}
            z = read(S, ask("Online", "Respond", b"".join(le(j, 2) for j in want)),
                     lambda r: {j: r.codes(19, N1) - 2**18 for j, fit in zip(want, r.codes(1, len(want))) if fit})
            for j in want:
                if not sig and all(j in x for x in z):
                    sig = Combine(g, *Challenge(g, v, j)[:2], Offset(g, v.e[j])[0] + sum(x[j] for x in z))
                    sig = sig if sig and fips.verify(65, g.pk, ctx, msg, sig) else None
            for l, x, k, p, p1 in zip(S, z, sent, v.p, v.p1) if authentic and not sig else ():
                require(all(Near(g, l, (k[j] - p[j] - P.L * p1[j]) % (16 * P.L), Challenge(g, v, j)[2], x[j]) for j in x), "far", l)
    for x, cm in zip(parties, cms):
        x.Expire(cm)
    return sig
