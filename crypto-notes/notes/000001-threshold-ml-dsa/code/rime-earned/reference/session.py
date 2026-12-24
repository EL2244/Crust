"""Rime with earned responses: the process, the six steps of a party and an honest coordinator (section 8 of specs/rime-earned.md).
A key has g, i, kappa and form(S), which gives the rest and the answering share or refuses. In kinds 2 and 3 it also has pair(l)."""
from earned import *

STEPS = ["Commit", "Open", "Refine", "Reveal", "Sign", "Respond"]


def flags(values): return pack(np.array(values, np.int64), 1)
def picked(ctilde, c): return ctilde + pack(c, 8)
def named(P, S): return [] if P.kind == FIXED else [code(P, S)]
def view2(P, vw, *sent): return vw if P.kind == FIXED else H(b"view2", [vw, *sent])
def view3(P, vw, mu, *sent): return vw if P.kind == FIXED else H(b"view3", [vw, mu, *sent])
def tag_size(P): return 0 if P.kind == FIXED else 32 * (P.T - 1)
def modulus(P): return PP if P.kind == GROUPS else 2**20


class Stays(Exception):
    """(E0): the request is refused, and the state stays."""


class Process:
    """One process of a party. The caller fills accounts, files (by gid and fd) and the approved sets and messages."""

    def __init__(self, machine, name):
        self.names, self.made, self.keys, self.credit, self.rests, self.states = machine + name, 0, {}, {}, {}, {}
        self.accounts, self.files, self.sets, self.messages = set(), {}, set(), set()

    def take_up(self, key, date): date and self.keys.setdefault(key.g.gid, (key, date))

    def Commit(self, account, request, fresh):
        require(len(request) == 73 and request[0] == 1 and request[1:65] in self.keys and account in self.accounts and any(fresh), "Commit")
        key, date = self.keys[request[1:65]]
        g, P, i = key.g, key.g.P, key.i
        tk = F(key.kappa, TOKEN, 0, H(b"token", [g.gid, le(i, 2), fresh, le(self.made, 8) + le(date, 8) + self.names]))[:64]
        self.made = (self.made + 1) % 2**64
        nonces, seeds = [list(Nonce(P, g.rho, tk, j)) for j in range(P.K)], H(b"seeds", [tk], 96)
        (cm, p), (cm1, p1, p2) = Low(g, i, seeds[:48]), High(g, i, seeds[48:])
        self.states[cm] = Record(step="Open", key=key, account=account, tk=tk, nonces=nonces, seeds=seeds, pair=cm + cm1, p2=p2)
        return Echo(request) + cm + cm1 + b"".join(EncA(P, (nonces[j][1] + p[j] + Ls(P) * p1[j]) % (16 * Ls(P))) for j in range(P.K))

    def step(self, account, name, request):
        """(E0), (E1), (V11), (C0) and the echo around one step after Commit."""
        cm = request[1:65]
        require(cm in self.states, "no state")
        s = self.states[cm]
        if account != s.account:
            raise Stays
        s.cr = s.key.g.gid, account
        if s.step == "Respond" and max(len(request) - 73, 0) // 2 * s.key.g.P.D > self.credit.get(s.cr, 0):
            return Wait(request)
        del self.states[cm]
        require(s.step == name and request[0] == 1 + STEPS.index(name) and len(request) >= 73, "C0")
        s.x = b""
        reply = getattr(self, name)(s, s.key, s.key.g, s.key.g.P, Reader(request[73:]))
        self.states[cm] = s
        return Echo(request, s.x) + reply

    def Expire(self, account, cm):
        if cm in self.states and self.states[cm].account == account:
            del self.states[cm]

    def Open(self, s, key, g, P, r):
        s.fd, S = r.take(64), P.kind != FIXED and r.number(8)
        pairs, sums = r.take(128 * P.T), r.rest()
        r = Reader(sums)
        s.S, s.pairs = [DecA(P, r) for _ in range(P.K)], split(pairs, 128)
        r.done()
        s.set = tuple(P.parties if P.kind == FIXED else (P.first + b for b in range(64) if S >> b & 1))
        require((g.gid, s.set) in self.sets and len(s.set) == P.T and set(s.set) <= set(P.parties) and key.i in s.set, "set")
        require(s.pairs[s.set.index(key.i)] == s.pair, "C1")
        require((g.gid, s.fd) in self.files, "C1'")
        if (g.gid, s.set) not in self.rests:
            self.rests[g.gid, s.set] = key.form(s.set)
        s.rest, s.answer = self.rests[g.gid, s.set]
        self.credit[s.cr] = min(P.C, self.credit.get(s.cr, 0) + P.K)
        s.vw, s.step, s.others = H(b"view", [g.gid, s.fd, *named(P, s.set), pairs, sums]), "Refine", [l for l in s.set if l != key.i]
        return s.seeds[:48]

    def Refine(self, s, key, g, P, r):
        require((g.gid, s.fd) in self.files, "C11")
        seeds, bits, indices = r.take(48 * P.T), r.take(ceil(P.K, 8)), r.rest()
        r = Reader(indices)
        s.sd, e = split(seeds, 48), {j: r.number(2) for j, bit in enumerate(Reader(bits).codes(1, P.K)) if bit}
        r.done()
        low = [Low(g, l, sd) for l, sd in zip(s.set, s.sd)]
        require(all(x[0] == pair[:64] for x, pair in zip(low, s.pairs)), "C3")
        s.p, s.I, s.o, out = [x[1] for x in low], {}, {}, b""
        for j in e:
            I, _, o = Places(g, self.files[g.gid, s.fd], s, j, e[j])
            keep, fine_part, n = Finer(P, s.tk, j, *s.nonces[j][1:], I) if I else (False, None, None)
            if keep:
                s.I[j], s.o[j], s.nonces[j][2], out = I, o, n, out + EncB(P, (fine_part + s.p2[j]) % P.L2)
        s.vw2, s.step = view2(P, s.vw, seeds, bits, indices), "Reveal"
        return flags([j in s.I for j in range(P.K)]) + out

    def Reveal(self, s, key, g, P, r):
        live = r.take(ceil(P.K, 8))
        sums = {j: r.take(lenB(P)) for j, bit in enumerate(Reader(live).codes(1, P.K)) if bit}
        s.S1 = {j: DecB(P, Reader(x)) for j, x in sums.items()}
        ctx, msg = r.take(r.number(1)), r.rest()
        require(set(s.S1) <= set(s.I), "C5")
        require((g.gid, ctx, msg) in self.messages, "C6")
        s.mu, s.step = fips.message_hash(g.pk, ctx, msg), "Sign"
        s.vws = view3(P, s.vw2, s.mu, live, b"".join(sums.values()))
        return s.seeds[48:] + b"".join(Tag(key.pair(l), key.i, l, s.vws) for l in s.others if P.kind != FIXED)

    def Sign(self, s, key, g, P, r):
        s.sd1, tags = split(r.take(48 * P.T), 48), r.take(tag_size(P))
        r.done()
        high = [High(g, l, sd) for l, sd in zip(s.set, s.sd1)]
        require(all(x[0] == pair[64:] for x, pair in zip(high, s.pairs)), "C7")
        require(tags == b"".join(Tag(key.pair(l), l, key.i, s.vws) for l in s.others if P.kind != FIXED), "C9")
        s.p1, s.p2, s.flagged, s.given = [x[1] for x in high], [x[2] for x in high], {}, 0
        for j in s.S1:
            if (pick := Pick(g, s, j)) and Admit(P, s.I[j], pick[2]):
                e = reduced(P, power(P, s.I[j], times(pick[2], s.rest), s.nonces[j][0], s.nonces[j][2]))
                if Accept(e, Bytes(s.tk, COIN, j, 0, 0, 12)):
                    s.flagged[j] = pick[1:]
        s.step = "Respond"
        return flags([j in s.flagged for j in range(P.K)])

    def Respond(self, s, key, g, P, r):
        rest = r.rest()
        wanted = [num(x) for x in split(rest, 2)]
        require(len(rest) % 2 == 0 and wanted and wanted == sorted(set(wanted)) and wanted[-1] < P.K, "list")
        require(set(wanted) <= set(s.flagged) and s.given + len(wanted) <= 4, "C8'")
        z = [s.nonces[j][0] + times(s.flagged[j][1], s.answer) for j in wanted]
        if P.kind == FIXED:
            fit = [-2**18 <= x.min() and x.max() < 2**18 for x in z]
            out = le(sum(int(ok) << a for a, ok in enumerate(fit)), 1) + b"".join(pack(x + 2**18, 19) for x, ok in zip(z, fit) if ok)
        else:
            out = b""
            for j, x in zip(wanted, z):
                ctilde, c = s.flagged[j]
                masks = {l: Mask(P, key.pair(l), H(b"mask", [s.vws, le(j, 2), ctilde, pack(c, 8)])) for l in s.others}
                require(all(m is not None for m in masks.values()), "a short mask")
                out += pack((x + sum(m if l > key.i else -m for l, m in masks.items())) % modulus(P), 20)
        self.credit[s.cr], s.given = self.credit[s.cr] - len(wanted) * P.D, s.given + len(wanted)
        s.x = b"".join(picked(*s.flagged.pop(j)) for j in wanted)
        return out


# The coordinator

def read(S, replies, how):
    """Reads each reply to its end. A reply that does not decode names its sender."""
    out = []
    for i, reply in zip(S, replies):
        try:
            r = Reader(reply)
            out.append(how(r))
            r.done()
        except Abort:
            require(False, "reply", i)
    return out


def best_indices(g, file, v):
    """For each attempt the index of least score, among 128 runs of Centre with 512 turns each, if it serves."""
    P, out, cost = g.P, {}, score(g.P, np.arange(g.P.L))
    first = fips.times_a(matrix(P, g.rho), np.concatenate([file.v0, np.zeros(P.N1 - 256, np.int64)]))[256:]
    turns = np.array([rotate(first, x) % q for x in range(512)], np.int32)
    for j in range(P.K):
        low, best = v.S[j] - sum(p[j] for p in v.p), []
        for b in range(128):
            base = (Off(g, file, 512 * b, low[:256] % P.L0)[1][256:] - turns[0]).astype(np.int32)
            best.append(cost[(low[256:].astype(np.int32) + ((base + turns) % q + P.dA // 2) // P.dA) % P.L].sum(1))
        I, u, o = Places(g, file, v, j, e := int(np.argmin(np.concatenate(best))))
        if I and abs(u[:256]).max() < 2**18 and Hints0(P, low[:256] % P.L0, o) <= 8 * 2**17:
            out[j] = e
    return out


def Combine(g, w1, ctilde, z):
    P = g.P
    z, c = centred(z), fips.sample_in_ball(P.format, ctilde)
    r = image(P, g.rho, np.concatenate([z, -times(c, g.t1 << 13)]))
    h = fips.high_bits(r) != w1
    if abs(z).max() < 2**19 - P.dsa.beta and (fips.use_hint(h, r) == w1).all() and h.sum() <= P.dsa.omega:
        return fips.sig_encode(P.format, ctilde, z, h)


class Session:
    """A session of an honest coordinator. send(name, parties, requests) carries one round and gives the replies."""

    def __init__(self, g, file, S, seed, send):
        require(any(seed), "seed")
        self.g, self.file, self.S, self.seed, self.send, self.n, self.v, self.cms = g, file, S, seed, send, 0, Record(), [g.gid] * len(S)

    def requests(self, name, body, own={}):
        n, self.n = self.n, self.n + 1
        return [le(1 + STEPS.index(name), 1) + cm + H(b"fresh", [self.seed, le(n, 2), le(a, 2)], 8) + body + own.get(i, b"")
                for a, (i, cm) in enumerate(zip(self.S, self.cms))]

    def ask(self, name, body, own={}):
        requests = self.requests(name, body, own)
        replies = self.send(name, self.S, requests)
        require(all(reply[:16] == Echo(request) for request, reply in zip(requests, replies)), "echo")
        return [reply[16:] for reply in replies]

    def ahead(self, indices=best_indices):
        """Steps 1 to 3."""
        g, P, v, S, file = self.g, self.g.P, self.v, self.S, self.file
        first = self.first = self.ask("Commit", b"")
        v.sent = read(S, first, lambda r: r.take(128) and [DecA(P, r) for _ in range(P.K)])
        self.cms, pairs = [x[:64] for x in first], b"".join(x[:128] for x in first)
        v.S = [sum(x[j] for x in v.sent) % (16 * Ls(P)) for j in range(P.K)]
        sums = b"".join(EncA(P, x) for x in v.S)
        v.vw, v.sd = H(b"view", [g.gid, file.fd, *named(P, S), pairs, sums]), self.ask("Open", file.fd + b"".join(named(P, S)) + pairs + sums)
        low = [Low(g, l, sd) for l, sd in zip(S, read(S, v.sd, lambda r: r.take(48)))]
        for i, x, y in zip(S, low, first):
            require(x[0] == y[:64], "C3", i)
        v.p = [x[1] for x in low]
        e = indices(g, file, v)
        places = {j: Places(g, file, v, j, x) for j, x in e.items()}
        v.I, v.u, v.o = ({j: x[part] for j, x in places.items()} for part in range(3))
        refine = b"".join(v.sd), flags([j in e for j in range(P.K)]), b"".join(le(x, 2) for x in e.values())
        kept = read(S, self.ask("Refine", b"".join(refine)), lambda r: {j: DecB(P, r) for j, bit in enumerate(r.codes(1, P.K)) if bit})
        for i, x in zip(S, kept):
            require(set(x) <= set(e), "reply", i)
        v.S1, v.vw2 = {j: sum(x[j] for x in kept) % P.L2 for j in e if all(j in x for x in kept)}, view2(P, v.vw, *refine)
        return self

    def flag(self, ctx, msg):
        """Steps 4 and 5."""
        g, P, v, S = self.g, self.g.P, self.v, self.S
        reveal = flags([j in v.S1 for j in range(P.K)]), b"".join(EncB(P, x) for x in v.S1.values())
        replies = self.ask("Reveal", b"".join(reveal) + le(len(ctx), 1) + ctx + msg)
        read(S, replies, lambda r: r.take(48 + tag_size(P)))
        v.sd1, v.mu, self.message = [x[:48] for x in replies], fips.message_hash(g.pk, ctx, msg), (ctx, msg)
        high, v.vws = [High(g, l, sd) for l, sd in zip(S, v.sd1)], view3(P, v.vw2, v.mu, *reveal)
        for i, x, y in zip(S, high, self.first):
            require(x[0] == y[64:128], "C7", i)
        v.p1, v.p2 = [x[1] for x in high], [x[2] for x in high]
        tags = {l: dict(zip([i for i in S if i != l], split(x[48:], 32))) for l, x in zip(S, replies)}
        bits = read(S, self.ask("Sign", b"".join(v.sd1), {i: b"".join(tags[l].get(i, b"") for l in S) for i in S}), lambda r: r.codes(1, P.K))
        for i, x in zip(S, bits):
            require(set(np.flatnonzero(x).tolist()) <= set(v.S1), "reply", i)
        self.agreed = [j for j in np.flatnonzero(np.all(bits, 0)).tolist() if (x := Pick(g, v, j)) and Admit(P, v.I[j], x[2])][:4]

    def respond(self, j, refill):
        """Step 6 for attempt j. At a wait, refill(n) opens n sessions, and the same requests go out once more."""
        g, P, v, S = self.g, self.g.P, self.v, self.S
        (w1, ctilde, c), requests = Pick(g, v, j), dict(zip(S, self.requests("Respond", le(j, 2))))
        replies = dict(zip(S, self.send("Respond", S, list(requests.values()))))
        require(all(x == Wait(requests[i]) or x[:16] == Echo(requests[i], picked(ctilde, c)) for i, x in replies.items()), "echo")
        if waiting := [i for i in S if replies[i] == Wait(requests[i])]:
            refill(ceil(P.D, P.K))
            replies |= zip(waiting, self.send("Respond", waiting, [requests[i] for i in waiting]))
            require(all(replies[i] != Wait(requests[i]) for i in waiting), "a second wait")  # With no clock here, it stands for the end of the time for replies.
        require(all(x[:16] == Echo(requests[i], picked(ctilde, c)) for i, x in replies.items()), "echo")
        replies = [x[16:] for x in replies.values()]
        if P.kind == FIXED:
            z = read(S, replies, lambda r: r.codes(19, P.N1) - 2**18 if r.codes(1, 1)[0] else None)
            total = None if any(x is None for x in z) else v.u[j] + sum(z)
        else:
            z, M = read(S, replies, lambda r: r.codes(20, P.N1)), modulus(P)
            for i, x in zip(S, z):
                require(x.max() < M, "reply", i)
            total = (v.u[j] + sum(z) + M // 2) % M - M // 2
        sig = total is not None and Combine(g, w1, ctilde, total)
        if sig and fips.verify(P.format, g.pk, *self.message, sig):
            return sig
        for l, x in enumerate(z if P.kind == FIXED else []):  # Each response in the clear lies near the coarse point of its sender.
            if x is not None:
                k = (v.sent[l][j] - v.p[l][j] - Ls(P) * v.p1[l][j]) % (16 * Ls(P))
                gap = centred(image(P, g.rho, np.concatenate([x, -times(c, g.images[l + 1])])) - point(P, k))
                require((abs(gap) <= star(P, P.hW * P.dW, P.hA * P.dA) + 1 + P.terms * 2**(P.nb2 - 10)).all(), "far from the coarse point", l + 1)
