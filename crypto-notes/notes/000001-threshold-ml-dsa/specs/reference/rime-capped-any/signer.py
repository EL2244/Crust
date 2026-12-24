"""Rime under two counts for any signer set: counts and sessions (sections 7 and 8 of specs/rime-capped-any.md)."""
from keys import *

TAGS, MASKS, flags, read, opened = 17, 18, fixed.flags, fixed.read, fixed.opened


# 7. Counts

class Counts(fixed.Counts):
    def tick(self, elapsed, late):  # (S4)
        g = self.g
        if g.way and g.start <= late <= g.end:
            self.Qa, self.Q, self.B1, self.B2 = (max(a, b * min(elapsed, late - g.start, late - self.made) // (g.end - g.start)) for a, b in
                                                 zip((self.Qa, self.Q, self.B1, self.B2), self.bounds))

    def Holds(self, x): return super().Holds(x) if self.P.ledger else (True, True)  # So no Reset and no Fold run.

    def Charge(self, I, ctilde):
        if self.P.ledger:
            super().Charge(I, ctilde)

    def load(self, head, matrices):
        if self.P.ledger:
            return super().load(head, matrices)
        self.att, self.res = num(head[66:74]), num(head[74:82])  # All else is as in counts at zero.
        require(head == self.head() and not matrices and self.att <= self.P.Qa and self.res <= self.P.Q, "counts")
        return self


# 8. A session. Requests and replies are bytes.

STEPS, echo, cue = fixed.STEPS, fixed.echo, fixed.cue


def Tag(key, i, l, vw): return F(key, TAGS, 0, H(b"tag", [vw, le(i, 2), le(l, 2)]))[:32]
def Mask(key, lb): return unpack(b"".join(F(key, MASKS, x, lb) for x in range(24))[:3200], 20)


class Party(fixed.Party):
    """Heads, echoes, Commit, Expire, (V11) and the test on slots are those of the first file. The caller gives the counts, the signer set and the approval."""

    def approves(self, gid, ctx, msg): return False

    def Open(self, s, cm, r, named):
        P, n, i, S = self.P, self.counts, self.key.i, r.take(8)
        pairs, sums = r.take(128 * P.T), r.rest()
        r = Reader(sums)
        s.S, s.pairs = [DecA(P, r) for _ in range(P.K)], split(pairs, 128)
        r.done()
        s.set = tuple(l for l in range(1, 65) if num(S) >> l - 1 & 1)
        require(S == named and len(s.set) == P.T and s.set[-1] <= P.N and i in s.set and s.pairs[s.set.index(i)] == s.pair, "C1")
        n.tick(*self.now)
        if n.att + P.K <= n.Qa and n.Holds(P.ns) == (True, False) and n.mark < n.res:
            n.Reset()
        require(n.att + P.K <= n.Qa and all(n.Holds(P.ns)), "C2")
        n.att, n.slots[cm] = n.att + P.K, set(range(P.ns))
        s.vw, s.others, s.step = H(b"view", [self.g.gid, S, pairs, sums]), [l for l in s.set if l != i], "Refine"
        return s.seeds[:48]

    def Refine(self, s, cm, r):
        g, P = self.g, self.P
        seeds, named, offsets = r.take(48 * P.T), r.take(ceil(P.K, 8)), r.rest()
        r = Reader(offsets)
        s.sd, s.e = split(seeds, 48), {j: r.number(2) for j, bit in enumerate(Reader(named).codes(1, P.K)) if bit}
        r.done()
        low = [Low(g, l, sd) for l, sd in zip(s.set, s.sd)]
        require(all(x[0] == pair[:64] for x, pair in zip(low, s.pairs)), "C3")
        s.p, s.I, s.kept, out = [x[1] for x in low], {}, set(), b""
        for j, offset in s.e.items():
            s.I[j] = Places(g, s, j, offset)
            keep, fine_part, n = Finer(P, s.tk, j, *s.nonces[j][1:], s.I[j]) if s.I[j] else (False, None, None)
            if keep:
                s.nonces[j][2], out = n, out + EncB(P, (fine_part + s.p2[j]) % P.L2)
                s.kept.add(j)
        s.vw2, s.step = H(b"view2", [s.vw, seeds, named, offsets]), "Reveal"
        return flags([j in s.kept for j in range(P.K)]) + out

    def Reveal(self, s, cm, r):
        P, live = self.P, r.take(ceil(self.P.K, 8))
        sums = {j: r.take(enc_size(P.L2, 6 * P.m)) for j, bit in enumerate(Reader(live).codes(1, P.K)) if bit}
        s.S1 = {j: DecB(P, Reader(x)) for j, x in sums.items()}
        ctx, msg = r.take(r.number(1)), r.rest()
        require(set(s.S1) <= s.kept, "C5")
        require(self.approves(self.g.gid, ctx, msg), "C6")
        s.mu, s.step = fips.message_hash(self.g.pk, ctx, msg), "Sign"
        s.vw3 = H(b"view3", [s.vw2, s.mu, live, b"".join(sums.values())])
        return s.seeds[48:] + b"".join(Tag(self.key.pair[l], self.key.i, l, s.vw3) for l in s.others)

    def Sign(self, s, cm, r):
        g, P, key = self.g, self.P, self.key
        seeds, tags = split(r.take(48 * P.T), 48), r.take(32 * (P.T - 1))
        r.done()
        high = [High(g, l, sd) for l, sd in zip(s.set, seeds)]
        require(all(x[0] == pair[64:] for x, pair in zip(high, s.pairs)), "C7")
        require(tags == b"".join(Tag(key.pair[l], l, key.i, s.vw3) for l in s.others), "C9")
        s.p1, s.p2, s.flagged, rest = [x[1] for x in high], [x[2] for x in high], {}, Rest(key, s.set)
        for j in s.S1:
            (_, ctilde, c), (y, _, n) = Challenge(g, s, j), s.nonces[j]
            if (passes(c) and Admit(widths(P), s.I[j], c)
                    and Accept(ceil(exponent(P, s.I[j], times(c, rest), y, n), P.den**2), Bytes(s.tk, COIN, j, 0, 0, 12))):
                s.flagged[j] = ctilde, c
        s.step = "Respond"
        return flags([j in s.flagged for j in range(P.K)])

    def Respond(self, s, cm, r):
        P, n, key, rest = self.P, self.counts, self.key, r.rest()
        wanted = [num(x) for x in split(rest, 2)]
        slots = {j % P.ns for j in wanted}
        require(len(rest) % 2 == 0 and wanted == sorted(set(wanted)), "C0")
        n.tick(*self.now)
        require(wanted and set(wanted) <= set(s.flagged) and len(slots) == len(wanted) and slots <= n.slots[cm]
                and n.res + len(wanted) <= n.Q, "C8")
        n.res, n.slots[cm], out = n.res + len(wanted), n.slots[cm] - slots, b""
        for j in wanted:
            ctilde, c = s.flagged[j]
            n.Charge(s.I[j], ctilde)
            lb = H(b"mask", [s.vw3, le(j, 2), ctilde, pack(c, 8)])
            masks = sum((1 if l > key.i else -1) * Mask(key.pair[l], lb) for l in s.others)
            out += pack(s.nonces[j][0] + times(c, Answer(key, s.set)) + masks, 20)
        s.flagged = {j: x for j, x in s.flagged.items() if j % P.ns not in slots}
        return out


def session(parties, seed, fresh, ctx, msg, offsets=fixed.best_offsets, wanted=fixed.first_agreed, log=lambda name, value: None, change=honest):
    """An honest coordinator for these signers, in rising order, whose choices are offsets(g, v) and wanted(g, v). The seed gives
    its cues. It returns a signature or None. With no message it stops after step 3 and leaves the session open."""
    g, P, v, steps = parties[0].g, parties[0].P, Record(), {"Offline": 0, "Online": 0}
    S, cms = [x.key.i for x in parties], [g.gid] * P.T
    require(any(seed := change("session", 2, seed)), "a seed of zeros")

    def ask(phase, name, body, own={}):
        """One round. It returns the replies without their echoes. A changed request is the coordinator's own."""
        places = [i - 1 for i in S] if name == "Commit" else range(P.T)
        heads = [le(STEPS.index(name) + 1, 1) + cm + cue(seed, sum(steps.values()), a) for a, cm in zip(places, cms)]
        requests = [change(name, i, head + body + own.get(i, b"")) for i, head in zip(S, heads)]
        given = fresh if name == "Commit" else [change("set", i, code(S)) for i in S]  # The set that each caller names.
        replies = [change("reply to " + name, i, x.take(name, request, *[more] * (name in STEPS[:2])) or b"")
                   for i, x, request, more in zip(S, parties, requests, given)]
        for way, messages in ("to", requests), ("from", replies):
            for i, message in zip(S, messages):
                log(f"{phase} {steps[phase]} {way} {i}", message)
        steps[phase] += 1
        require(all(replies), "silence")
        require(all(x[:16] == echo(request) for x, request in zip(replies, requests)), "echo")
        return [x[16:] for x in replies]

    first = ask("Offline", "Commit", b"")
    sent, cms, pairs = read(S, first, fixed.committed(P)), [x[:64] for x in first], b"".join(x[:128] for x in first)
    v.cm, v.S = cms[0], [sum(x[j] for x in sent) % (16 * P.L) for j in range(P.K)]
    sums = b"".join(EncA(P, x) for x in v.S)
    v.vw, v.sd = H(b"view", [g.gid, code(S), pairs, sums]), read(S, ask("Offline", "Open", code(S) + pairs + sums), lambda r: r.take(48))
    low = [Low(g, l, sd) for l, sd in zip(S, v.sd)]
    opened(S, low, cms, "C3")
    v.p = [x[1] for x in low]
    v.e, sig = offsets(g, v), None
    v.I = {j: Places(g, v, j, x) for j, x in v.e.items()}
    named = flags([j in v.e for j in range(P.K)]) + b"".join(le(x, 2) for x in v.e.values())
    kept = read(S, ask("Offline", "Refine", b"".join(v.sd) + named), fixed.refined(P, v.e))
    v.S1 = {j: sum(x[j] for x in kept) % P.L2 for j in range(P.K) if all(j in x for x in kept)}
    if msg is None:
        return None
    if v.S1:
        body = flags([j in v.S1 for j in range(P.K)]) + b"".join(EncB(P, x) for x in v.S1.values())
        replies = read(S, ask("Online", "Reveal", body + le(len(ctx), 1) + ctx + msg), lambda r: r.take(48 + 32 * (P.T - 1)))
        tags = {l: dict(zip([i for i in S if i != l], split(x[48:], 32))) for l, x in zip(S, replies)}
        high, v.mu = [High(g, l, x[:48]) for l, x in zip(S, replies)], fips.message_hash(g.pk, ctx, msg)
        opened(S, high, [x[64:128] for x in first], "C7")
        v.p1, v.p2 = [x[1] for x in high], [x[2] for x in high]
        replies = ask("Online", "Sign", b"".join(x[:48] for x in replies), {i: b"".join(tags[l][i] for l in S if l != i) for i in S})
        flagged = read(S, replies, lambda r: fixed.within(P, r, v.S1))
        v.agreed, v.used = [j for j in v.S1 if all(j in x for x in flagged)], set()
        while not sig and (want := wanted(g, v)):
            v.used |= {j % P.ns for j in want}
            replies = ask("Online", "Respond", b"".join(le(j, 2) for j in want))
            z = sum(read(S, replies, lambda r: unpack(r.take(3200 * len(want)), 20))) % 2**20
            for j, part in zip(want, split(z - 2**20 * (z >= 2**19), N1)):
                if not sig:
                    sig = fixed.Combine(g, *Challenge(g, v, j)[:2], Offset(g, v.e[j])[0] + part)
                    sig = sig if sig and fips.verify(65, g.pk, ctx, msg, sig) else None
    for x, cm in zip(parties, cms):
        x.Expire(cm)
    return sig


def group(P, seeds, fresh, dates=(), now=(0, 0), log=lambda name, value: None, change=honest):
    """Key generation and Load for all parties, whose clocks read now = (elapsed, late). It returns the parties and their disks."""
    description, disks, parties = describe(P, [enrolment(s) for s in seeds.values()], dates), {i: change("disk", i, {"marks": []}) for i in seeds}, {}
    runs = {i: Run(change("description", i, description), seeds[i], change("fresh", i, fresh[i]), now[1], disks[i], change) for i in seeds}
    signatures = KeyGen(description, runs, log, change)
    for i, disk in disks.items():
        key = Load(seeds[i], disk["description"], change("store", i, disk["store"]), change("signatures", i, signatures))
        counts = Counts(key.g, i, change("made", i, dates[0])) if dates else Counts(key.g, i).load(change("head", i, disk["head"]), disk["matrices"])
        parties[i] = Party(key, counts, change("now", i, now))
    return parties, disks
