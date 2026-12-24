"""The clear form: responses in clear on shares that halve pieces. Only their fractions are masked, inside the nonces.

A nonce is held as twice itself, with a residue mod 2 that pair seeds fix. The residues of the signers sum to zero.
Audits, excuses and the judge are those of the open form. A dispute on a pair value ends with the pair key opened.
"""
from dataclasses import replace
from itertools import product
from math import isqrt

import numpy as np

import fips
from core import (BLUR, COIN, F, H, HK, NONCE, SEED, TAG, Reader, Record, centred, combine, dot, image, le, num, opened, pack,
                  pair_number, q, require, sample, set_code, share, share_image, split, steer, times, top_bits, unpack, xor)
from keygen import SIG, identity_sign, identity_verifies, identity_verifies_afresh, key_id
from open_form import ABSTAIN, EXCUSE, NONE, RESPOND, audited, coin_of, live, only, opening, outcome
from sign import COMMIT, REVEAL, SIGN, MOST, Session, Signer, commitment, padded_size
from sign import RESPOND as RESPOND_STEP

RESIDUE, DIGITS = 11, 12


class Dispute(Exception):
    """Two parties disagree on cell number x. sent holds the values that they sent, or None for a complaint."""

    def __init__(self, x, sent):
        self.x, self.sent = x, sent


def in_mode(g, mode):
    require(mode in (0, 1), "no such mode")
    return Record(**{**vars(g), "P": replace(g.P, K=g.P.modes[mode], drawn=g.P.modes[mode] + 4)})


def cell(purpose, counter, label): return le(purpose, 1) + le(counter, 4) + label
def cell_value(key, name): return F(key, name[0], num(name[1:5]), name[5:])[:{RESIDUE: 48, TAG: 32}[name[0]]]
def residue_label(g, S, hds): return H(g.P, b"residue-label", [g.gid, set_code(S), hds])
def others(P, i, S): return [j for j in S if j != i]


def numbered_cell(P, s, i, j, x):
    """The cells that a dispute can name: the four audited seeds, and the two tags of the pair."""
    return cell(RESIDUE, audited(P, s.aud)[x], s.rl) if x < 4 else cell(TAG, sorted((i, j))[x - 4], s.ssid)


def residue(P, i, k, rl, seeds):
    parts = [unpack(H(P, b"residue", [rl, le(pair_number(i, j), 4), le(k, 2), seed], (P.n1 + P.n2) // 8), 1) for j, seed in seeds.items()]
    return sum(parts) % 2


def nonce_of(g, i, k, seed, tk, rl, pair_seeds):
    """The digest of a nonce seed, and L times the nonce."""
    P, (digest, stream) = g.P, opening(g, i, b"nonce-seed", k, seed, 96)
    key, V, n = xor(stream, H(P, b"nonce", [tk, le(k, 2)], 96)), P.places[0].V, P.n1 + P.n2
    x = sample(P, key[:32], NONCE, key[32:], *[(4 * v - 1, 4) if P.L > 1 else (v, 1) for v in (32 * V, V)])
    if x is None or P.L == 1:
        return digest, x
    blocks = b"".join(F(key[:32], DIGITS, m, key[32:]) for m in range(-(-3 * n // 1088)))
    d = unpack(blocks, 1)[:3 * n].reshape(3, n).sum(0) - 2
    return digest, 2 * x + d + (residue(P, i, k, rl, pair_seeds) - d) % 2


def cells_of(g, y): return top_bits(g.P, image(g.P, g.rho, y % q) * pow(g.P.L, -1, q) % q)
def width(P): return 19 + P.L
def token(g, i, hd, salt, S, hds): return H(g.P, b"token", [g.gid, le(i, 2), hd, salt, set_code(S), hds])


def session_id(g, mu, S, hds, mode, aud, cms, total):
    opened_ones = b"".join(le(k, 2) for k in audited(g.P, aud))
    return H(g.P, b"session", [g.gid, mu, set_code(S), hds, le(mode, 1), opened_ones, aud, b"".join(cms), total])


def short(g, i, S, c, z, top):
    P, L, V = g.P, g.P.L, g.P.places[0].V
    Az = image(P, g.rho, np.concatenate([z % q, np.zeros(P.n2, np.int64)]))
    gap = centred((Az - times(c, share_image(P, g.images, i, S)) - L * ((2 * top + 1) * q >> 11)) % q)
    return (np.abs(z).max() <= L * isqrt(1058 * V) and np.abs(gap).max() <= L * (isqrt(529 * V // 16) + 4100)
            and 5 * dot(z, z) <= 6 * P.n1 * L * L * 32 * V and 5 * dot(gap, gap) <= 6 * P.n2 * L * L * (V + 5592406))


def claim(g, i, j, name, value): return H(g.P, b"attest", [g.gid, le(pair_number(i, j), 4), name, value])
def key_matches(g, key, i, j): return len(key) == 32 and key_id(g.P, key, g.sid, i, j) == split(g.ids[min(i, j)], 64)[abs(i - j)]
def attested(g, i, j, name, a): return HK(b"attest", [g.gid, le(i, 2), le(j, 2), name, a])


class ClearSigner(Signer):
    def __init__(self, a, seed):
        super().__init__(a)
        self.seed, self.records, self.kept = seed, {}, {}

    def offer(self, fresh, mode=0):
        g, i = in_mode(self.g, mode), self.i
        label = H(g.P, b"offer", [g.gid, le(i, 2), fresh])
        blocks = [F(self.a.key, SEED, k, label) for k in range(g.P.drawn)]
        s = Record(g=g, mode=mode, nonce_seeds=[b[:48] for b in blocks], coin_seeds=[b[48:96] for b in blocks])
        s.listed = b"".join(opening(g, i, b"nonce-seed", k, b[:48], 0)[0] + opening(g, i, b"coin-seed", k, b[48:96], 0)[0]
                            for k, b in enumerate(blocks))
        s.hd = H(g.P, b"handle", [le(mode, 1), s.listed])
        self.keep(s, COMMIT)
        return s.hd

    def pair_seeds(self, s, k):
        return {j: cell_value(self.a.pair[j], cell(RESIDUE, k, s.rl)) for j in others(self.P, self.i, s.S) if self.P.L > 1}

    def draws(self, s, ks):
        nonces = {k: nonce_of(s.g, self.i, k, s.nonce_seeds[k], s.tk, s.rl, self.pair_seeds(s, k))[1] for k in ks}
        x = sample(self.P, self.a.key, BLUR, s.tk, (2**32 - 16, 1), (2**28, 1))
        require(x is not None and all(y is not None for y in nonces.values()), "the sampler gave no value")
        return nonces, 2**12 * x[:256] + x[self.P.n1:self.P.n1 + 256]

    def commit(self, request, fresh):
        """hd, salt, S, hds, the next mode + 2 * the mode -> cm, sw, the digests of all seeds, the next hd."""
        r = Reader(request)
        s = self.take(r, COMMIT)
        hd, salt, S, hds, modes = s.hd, r.take(32), r.signers(self.P, self.i), r.take(64 * self.P.T), r.number(1)
        r.done()
        require(split(hds, 64)[S.index(self.i)] == hd, "the own handle is not listed")
        require(modes // 2 == s.mode, "the handle has another mode")
        s.S, s.hds, s.tk, s.rl = S, hds, token(s.g, self.i, hd, salt, S, hds), residue_label(s.g, S, hds)
        s.tops = [cells_of(s.g, y) for y in self.draws(s, range(s.g.P.drawn))[0].values()]
        s.sd = F(self.a.key, TAG, 2, s.tk)[:48]
        s.cm, pad = commitment(s.g, self.i, s.sd, [set_code(S)])
        following = self.offer(fresh, modes % 2)
        self.keep(s, REVEAL)
        return s.cm + pack(np.concatenate(s.tops) + pad, 10) + s.listed + following

    def reveal(self, request, approves):
        """hd, aud, cms, sum, ctx, msg -> sd, the seeds of the four audited attempts, a tag for each co-signer."""
        r = Reader(request)
        s = self.take(r, REVEAL)
        g, P = s.g, s.g.P
        aud, cms = r.take(32), split(r.take(64 * P.T), 64)
        total, ctx, message = r.take(padded_size(P, P.K)), r.take(r.number(1)), r.rest()
        require(cms[s.S.index(self.i)] == s.cm, "the own digest is not listed")
        require(approves(g.gid, s.S, ctx, message), "not approved")
        s.aud, s.cms, s.total, s.mu = aud, cms, total, fips.message_hash(g.pk, ctx, message)
        s.ssid = session_id(g, s.mu, s.S, s.hds, s.mode, aud, cms, total)
        self.keep(s, SIGN)
        self.records[s.hd] = Record(P=P, S=s.S, rl=s.rl, ssid=s.ssid, aud=aud)
        seeds = b"".join(s.nonce_seeds[k] + b"".join(self.pair_seeds(s, k).values()) for k in audited(P, aud))
        return s.sd + seeds + b"".join(self.tag_gate(s, j, self.i)[:32] for j in others(P, self.i, s.S))

    def sign(self, request):
        """hd, all sd, tags -> a complaint, or outcomes, coin seeds and, in mode 0, responses."""
        r = Reader(request)
        s = self.take(r, SIGN)
        g, P, a, i = s.g, s.g.P, self.a, self.i
        sds, tags = split(r.take(48 * P.T), 48), split(r.take(32 * (P.T - 1)), 32)
        r.done()
        opens = [commitment(g, j, sd, [set_code(s.S)]) for j, sd in zip(s.S, sds)]
        require([cm for cm, _ in opens] == s.cms, "a seed does not open its digest")  # (V15)
        for j, tag in zip(others(P, i, s.S), tags):
            if tag != self.tag_gate(s, j, j)[:32]:  # (V18)
                return b"\1" + le(j, 2)
        ks = live(P, s.aud)
        picks = [steer(g, s.mu, w) for w in opened(P, unpack(s.total, 10), [only(P, pad, ks) for _, pad in opens])]
        require(any(picks), "no attempt has a challenge")
        nonces, blur = self.draws(s, [k for k, pick in zip(ks, picks) if pick])
        place, x, codes, coins, s.z = P.places[0], share(P, a.pieces, i, s.S), [], b"", {}
        for at, (k, pick) in enumerate(zip(ks, picks)):
            code = NONE
            if pick:
                y, v = nonces[k], times(pick.c, x)
                Q = dot(v, v) + dot(v[P.n1:], v[P.n1:])
                E = 2 * (dot(y[:P.n1], v[:P.n1]) + 8 * dot(y[P.n1:], v[P.n1:])) + Q + place.lnMZ
                U, R = coin_of(g, i, k, s.coin_seeds[k], s.ssid)[1], num(F(a.key, COIN, k, s.tk)[:8])
                code, z = outcome(place, E, Q, int(blur[k]), U, R, True), y[:P.n1] + v[:P.n1]
                if code == RESPOND and not short(g, i, s.S, pick.c, z, s.tops[k]):
                    code = ABSTAIN
                if code == RESPOND:
                    s.z[at] = pack(2**(width(P) - 1) - z, width(P))
                coins += s.coin_seeds[k] * (code == EXCUSE)
            codes.append(code)
        if s.mode == 0:
            return b"\0" + pack(codes, 2) + coins + b"".join(s.z.values())
        s.calls = 0
        self.keep(s, RESPOND_STEP)
        return b"\0" + pack(codes, 2) + coins

    def respond(self, request):
        """Mode 1: hd, wanted attempts -> their responses. The first call takes four at most, and there are two calls."""
        r = Reader(request)
        s = self.take(r, RESPOND_STEP)
        wanted = [int(k) for k in np.flatnonzero(r.codes(1, s.g.P.K))]
        r.done()
        require((s.calls or len(wanted) <= MOST) and all(k in s.z for k in wanted), "these responses cannot be wanted")  # (V24)
        s.calls += 1
        out = b"".join(s.z.pop(k) for k in wanted)
        if s.calls < 2:
            self.keep(s, RESPOND_STEP)
        return out

    def claim(self, s, j, x):
        """The cell, and the hash of the own value there."""
        name = numbered_cell(s.P, s, self.i, j, x)
        return name, claim(self.g, self.i, j, name, cell_value(self.a.pair[j], name))

    def attest(self, request, fresh):
        """hd, j, x -> the hash of the own value of cell x, signed. It ends the session."""
        r = Reader(request)
        hd = r.take(64)
        require(hd in self.records, "no state for this step")
        s = self.records.pop(hd)
        self.states.pop(hd, None)
        j, x = r.number(2), r.number(1)
        r.done()
        require(j in others(s.P, self.i, s.S) and 4 * (s.P.L == 1) <= x < 6, "no such cell")  # (V25)
        sig = identity_sign(self.seed, b"attest", attested(self.g, self.i, j, *self.claim(s, j, x)), fresh)
        name, a = self.claim(s, j, x)
        require(key_matches(self.g, self.a.pair[j], self.i, j), "a fault")
        require(identity_verifies(self.g.d.keys[self.i], b"attest", attested(self.g, self.i, j, name, a), sig), "a fault")
        self.kept[hd] = s, j, x
        return a + sig

    def accuse(self, request):
        """hd, the hash that the partner signed, its signature -> the pair key, if that hash is false."""
        r = Reader(request)
        hd = r.take(64)
        require(hd in self.kept, "no state for this step")
        s, j, x = self.kept.pop(hd)
        a, sig = r.take(64), r.take(SIG)
        r.done()
        key = self.a.pair[j]
        for _ in range(2):  # (V26)
            name, own = self.claim(s, j, x)
            signed = identity_verifies_afresh(self.g.d.keys[j], b"attest", attested(self.g, j, self.i, name, a), sig)
            require(signed and a != own, "no evidence")
            require(key_matches(self.g, self.a.pair[j], self.i, j), "a fault")
        require(key_matches(self.g, key, self.i, j), "a fault")
        return key


class ClearSession(Session):
    """An Abort names a convicted party. A Dispute goes to settle."""

    def __init__(self, g, handles, mode=0):
        super().__init__(in_mode(g, mode), handles)
        self.mode, self.hds = mode, b"".join(m.hd for m in self.m.values())
        self.rl = residue_label(g, self.S, self.hds)

    def commit_requests(self, salts, next_mode=0):
        for i, m in self.m.items():
            m.salt = salts[i]
        return self.ask(lambda i: salts[i] + set_code(self.S) + self.hds + le(next_mode + 2 * self.mode, 1))

    def take_commitments(self, values):
        P = self.P

        def reader(i, m, r):
            m.cm, m.sw = r.take(64), unpack(r.take(padded_size(P, P.drawn)), 10)
            listed, m.next = r.take(128 * P.drawn), r.take(64)
            require(H(P, b"handle", [le(self.mode, 1), listed]) == m.hd, "the digests do not give the handle")
            m.listed = split(listed, 64)
        self.read(values, reader)
        return {i: m.next for i, m in self.m.items()}

    def reveal_requests(self, ctx, message, aud):
        """aud must be drawn after all commitments and the message."""
        P, cms = self.P, [m.cm for m in self.m.values()]
        self.ctx, self.message, self.mu = ctx, message, fips.message_hash(self.g.pk, ctx, message)
        self.aud, self.live = aud, live(P, aud)
        self.total = sum(only(P, m.sw, self.live) for m in self.m.values()) % 1024
        self.ssid = session_id(self.g, self.mu, self.S, self.hds, self.mode, aud, cms, pack(self.total, 10))
        return self.ask(aud + b"".join(cms) + pack(self.total, 10) + le(len(ctx), 1) + ctx + message)

    def read_reveal(self, i, m, r):
        g, P = self.g, self.P
        m.sd, m.seeds = r.take(48), {}
        cm, m.pad = commitment(g, i, m.sd, [set_code(self.S)])
        require(cm == m.cm, "opening")
        m.tops = split((m.sw - m.pad) % 1024, P.n2)
        for k in audited(P, self.aud):
            seed, m.seeds[k] = r.take(48), {j: r.take(48) for j in others(P, i, self.S) if P.L > 1}
            digest, y = nonce_of(g, i, k, seed, token(g, i, m.hd, m.salt, self.S, self.hds), self.rl, m.seeds[k])
            require(digest == m.listed[2 * k] and y is not None and (cells_of(g, y) == m.tops[k]).all(), "audit")
        m.tags = {j: r.take(32) for j in others(P, i, self.S)}

    def sign_requests(self, values):
        g, P = self.g, self.P
        require(all(values[i] == v for i, v in self.local.items()), "another local value")
        self.read(values, self.read_reveal, disputes=True)
        heard = [i for i in self.S if i not in self.quiet]
        for i, j, (x, k) in product(heard, heard, enumerate(audited(P, self.aud))):
            if self.m[i].seeds[k].get(j) != self.m[j].seeds[k].get(i):
                raise Dispute(x, {i: self.m[i].seeds[k][j], j: self.m[j].seeds[k][i]})
        require(not self.quiet, "silence")
        self.picks = [steer(g, self.mu, w) for w in opened(P, self.total, [only(P, m.pad, self.live) for m in self.m.values()])]
        require(any(self.picks), "no attempt has a challenge")
        sds = b"".join(m.sd for m in self.m.values())
        return self.ask(lambda i: sds + b"".join(self.m[j].tags[i] for j in others(P, i, self.S)))

    def read_responses(self, i, m, r, wanted):
        bits = width(self.P)
        for at in wanted:
            m.z[at] = 2**(bits - 1) - unpack(r.take(bits * self.P.n1 // 8), bits)
            require(short(self.g, i, self.S, self.picks[at].c, m.z[at], m.tops[self.live[at]]), "a response is long")

    def take_outcomes(self, values):
        """The judge of Sign."""
        def reader(i, m, r):
            kind, m.complaint = r.number(1), 0
            if kind == 1:
                m.complaint = r.number(2)
                return require(m.complaint in others(self.P, i, self.S), "a complaint about nobody")
            require(kind == 0, "no such reply")
            m.codes, m.z = r.codes(2, self.P.K), {}
            for k, pick, code in zip(self.live, self.picks, m.codes):
                require((code != NONE) == bool(pick), "an outcome does not fit its attempt")
                if code == EXCUSE:
                    digest, U = coin_of(self.g, i, k, r.take(48), self.ssid)
                    require(digest == m.listed[2 * k + 1] and U >= self.P.places[0].phi, "a false excuse")
            if self.mode == 0:
                self.read_responses(i, m, r, map(int, np.flatnonzero(m.codes == RESPOND)))
        self.read(values, reader, disputes=True)
        for i, m in self.m.items():
            if i not in self.quiet and (j := m.complaint):
                raise Dispute(4 + (j > i), {i: None, j: self.m[j].tags[i]})
        require(not self.quiet, "silence")
        self.ready = [at for at in range(self.P.K) if all(m.codes[at] == RESPOND for m in self.m.values())]

    def respond_requests(self, first):
        """Mode 1: four attempts to which all respond, then all others; None if there are none."""
        self.wanted = self.ready[:MOST] if first else self.ready[MOST:]
        return self.ask(pack(np.isin(np.arange(self.P.K), self.wanted).astype(np.int64), 1)) if self.wanted else None

    def take_wanted(self, values): self.read(values, lambda i, m, r: self.read_responses(i, m, r, self.wanted))

    def signature(self):
        g = self.g
        for at in self.ready if self.mode == 0 else self.wanted:
            pick = self.picks[at]
            sig = combine(g, pick, (pick.offset + sum(m.z[at] for m in self.m.values()) % q * pow(self.P.L, -1, q)) % q)
            if sig and fips.verify(self.P.suite.level, g.pk, self.ctx, self.message, sig):
                return sig

    def suspects(self):
        if self.quiet:
            return self.quiet
        counts = {i: int((m.codes == ABSTAIN).sum()) for i, m in self.m.items()}
        return [i for i in counts if counts[i] == max(counts.values()) > 0]


def settle(co, dispute, attest, accuse):
    """The convicted parties and the suspects. attest and accuse carry a request to a party, and give None or nothing for silence."""
    g, (i, j) = co.g, dispute.sent
    name, partner = numbered_cell(co.P, co, i, j, dispute.x), {i: j, j: i}
    said = {x: attest(x, co.m[x].hd + le(partner[x], 2) + le(dispute.x, 1)) or None for x in partner}
    bad = [x for x, b in said.items() if b is not None and not (len(b) == 64 + SIG and identity_verifies(
        g.d.keys[x], b"attest", attested(g, x, partner[x], name, b[:64]), b[64:]))]
    if bad or None in said.values():
        return bad, [x for x in said if said[x] is None and not bad]
    if said[i][:64] == said[j][:64]:
        wrong = [x for x, v in dispute.sent.items() if v is not None and claim(g, i, j, name, v) != said[x][:64]]
        return wrong or [x for x, v in dispute.sent.items() if v is None], []
    keys = {x: accuse(x, co.m[x].hd + said[partner[x]]) or None for x in partner}
    bad = {x for x, key in keys.items() if key is not None and not key_matches(g, key, i, j)}
    for key in keys.values():
        if key is not None and key_matches(g, key, i, j):
            bad |= {y for y in said if said[y][:64] != claim(g, i, j, name, cell_value(key, name))}
    return sorted(bad), [x for x in keys if keys[x] is None and not bad]


def convicts(g, i, j, name, said, key):
    """The judge of an outsider that trusts g: i signed a hash for this cell of its pair with j that is wrong under a matching key."""
    return (i != j and i in g.d.keys and j in g.d.keys and len(name) == 69 and name[0] in (RESIDUE, TAG) and len(said) == 64 + SIG
            and identity_verifies(g.d.keys[i], b"attest", attested(g, i, j, name, said[:64]), said[64:])
            and key_matches(g, key, i, j) and said[:64] != claim(g, i, j, name, cell_value(key, name)))
