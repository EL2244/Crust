"""The open form: responses in clear, which an honest coordinator tests one by one.

Each piece goes whole to its least holder in the signer set. Nonces and coins come from committed seeds. The
coordinator audits four nonces. On each other attempt a signer responds, excuses itself by opening its coin, or abstains.
"""
from math import isqrt

import numpy as np

import fips
from core import (BLUR, COIN, F, H, HK, NONCE, SEED, TAG, Reader, Record, centred, conj, dot, exponent, image, le, num, opened,
                  pack, pad_bits, powers, q, require, sample, set_code, share, share_image, split, steer, suite_head,
                  times, top_bits, unpack, xor)
from keygen import SIG
from sign import COMMIT, REVEAL, SIGN, Session, Signer, commitment, padded_size, session_id

NONE, RESPOND, EXCUSE, ABSTAIN = 0, 1, 2, 3


def live(P, aud):
    """The K attempts that the 32 bytes aud leave for signing. The other four are audited."""
    ks = list(range(P.drawn))
    for m in range(P.drawn - P.K):
        ks.pop(num(aud[4 * m:4 * m + 4]) % len(ks))
    return ks


def audited(P, aud): return [k for k in range(P.drawn) if k not in live(P, aud)]
def only(P, v, ks): return np.concatenate([split(v, P.n2)[k] for k in ks])


def opening(g, i, tag, k, seed, size):
    out = H(g.P, tag, [g.gid, le(i, 2), le(k, 2), seed], 64 + size)
    return out[:64], out[64:]


def nonce_of(g, i, k, seed, tk, place):
    """The digest of a nonce seed, and the nonce that it gives with the token."""
    digest, stream = opening(g, i, b"nonce-seed", k, seed, 96)
    key = xor(stream, H(g.P, b"nonce", [tk, le(k, 2)], 96))
    return digest, sample(g.P, key[:32], NONCE, key[32:], (32 * place.V, 1), (place.V, 1))


def coin_of(g, i, k, seed, ssid):
    """The digest of a coin seed, and the 64-bit coin that it gives in this session."""
    digest, stream = opening(g, i, b"coin-seed", k, seed, 8)
    return digest, num(xor(stream, H(g.P, b"excuse", [ssid, le(i, 2), le(k, 2)], 8)))


def session_context(P): return suite_head(P.suite, b"session")
def session_verifies(g, j, ssid, sig): return fips.verify(87, g.ids[j][64:], session_context(g.P), g.gid + le(j, 2) + ssid, sig)


# The three-way rule. Let a be the chance of the accept test, and blurred a copy of it whose logarithm has one variance
# for every share and challenge. Below the bound on the coin the signer has no excuse: it responds or abstains.

def decay(thresholds, x):
    x, a = min(max(x, 0), 2**80 - 1), 2**96
    for j in range(80):
        if x >> j & 1:
            a = a * thresholds[j] >> 96
    return a


def outcome(place, E, Q, blur, U, R, halved=False):
    """U is the committed coin, R a private one, and blur a private Gaussian of variance 2^56."""
    thresholds, bound, room = powers(2**32 * place.Z, 80, 160), place.phi, place.ceiling - Q
    r, floor = isqrt(2**(65 - 2 * halved) * max(room, 0) * place.Z) << halved, 2**32 * bound
    a, blurred = decay(thresholds, 2**32 * E), decay(thresholds, 2**32 * (E + room) + (r * blur >> 28) + 1)
    if U < bound:
        return RESPOND if bound * (R + 1) <= 2**32 * blurred else ABSTAIN
    gap = a - min(floor, blurred) if a >= floor else max(blurred - floor, 0)
    return RESPOND if (2**64 - bound) * (R + 1) <= 2**32 * gap else EXCUSE


def blurs(P, key, tk):
    x = sample(P, key, BLUR, tk, (2**32 - 16, 1), (2**28, 1))
    return None if x is None else 2**12 * x[:1280] + x[1280:2560]


# The public tests on a response z: z and its residue must be short, alone and summed against the challenges.

def residue(g, i, S, c, z, top):
    Az = image(g.P, g.rho, np.concatenate([z, np.zeros(g.P.n2, np.int64)]))
    return centred((Az - times(c, share_image(g.P, g.images, i, S)) - (top * 2**13 + 2**12)) % q)


def short(place, z, res): return np.abs(z).max() <= isqrt(1058 * place.V) and np.abs(res).max() <= isqrt(529 * place.V // 16) + 2**12


def aligned(place, answers):
    """Whether the responses, summed against their challenges, point along a secret."""
    u = sum([times(conj(c), np.concatenate([z, res])) for c, z, res in answers], np.zeros(2816, np.int64))
    count, V = len(answers), place.V
    return dot(u[:1280], u[:1280]) > 75264 * count * 32 * V or dot(u[1280:], u[1280:]) > 90317 * count * (V + 5592406)


def reply_head(g, l, step, request): return HK(b"reply", [g.gid, le(l, 2), le(step, 2), request])
def frame(g, l, step, request, reply): return reply_head(g, l, step, request) + reply
def heard(g, l, step, request, b): return b[64:] if b[:64] == reply_head(g, l, step, request) else b""


class OpenSigner(Signer):
    def offer(self, fresh):
        """The handle hashes the digests of a nonce seed and a coin seed for each attempt."""
        g, P, i = self.g, self.P, self.i
        label = H(P, b"offer", [g.gid, le(i, 2), fresh])
        blocks = [F(self.a.key, SEED, k, label) for k in range(P.drawn)]
        s = Record(nonce_seeds=[b[:48] for b in blocks], coin_seeds=[b[48:96] for b in blocks])
        s.listed = b"".join(opening(g, i, b"nonce-seed", k, b[:48], 0)[0] + opening(g, i, b"coin-seed", k, b[48:96], 0)[0]
                            for k, b in enumerate(blocks))
        s.hd = H(P, b"handle", [s.listed])
        self.keep(s, COMMIT)
        return s.hd

    def draws(self, s, ks):
        nonces = {k: nonce_of(self.g, self.i, k, s.nonce_seeds[k], s.tk, self.P.place(self.i, s.S))[1] for k in ks}
        blur = blurs(self.P, self.a.key, s.tk)
        require(blur is not None and all(y is not None for y in nonces.values()), "the sampler gave no value")
        return nonces, blur

    def commit(self, request, fresh):
        """hd, salt, S -> cm, sw, the digests of all seeds, the next hd."""
        g, P, r = self.g, self.P, Reader(request)
        s, salt, S = self.take(r, COMMIT), r.take(32), r.signers(P, self.i)
        r.done()
        s.S, s.tk = S, H(P, b"token", [g.gid, le(self.i, 2), s.hd, salt, set_code(S)])
        s.tops = [top_bits(P, image(P, g.rho, y)) for y in self.draws(s, range(P.drawn))[0].values()]
        s.sd = F(self.a.key, TAG, 2, s.tk)[:48]
        s.cm, pad = commitment(g, self.i, s.sd, [set_code(S)])
        self.keep(s, REVEAL)
        return s.cm + pack(np.concatenate(s.tops) + pad, pad_bits(P)) + s.listed + self.offer(fresh)

    def reveal(self, request, approves):
        """hd, aud, cms, sum, ctx, msg -> sd, the four audited nonce seeds, a signature on the session."""
        g, P, a, r = self.g, self.P, self.a, Reader(request)
        s, aud, cms = self.take(r, REVEAL), r.take(32), split(r.take(64 * P.T), 64)
        total, ctx, message = r.take(padded_size(P, P.K)), r.take(r.number(1)), r.rest()
        require(cms[s.S.index(self.i)] == s.cm, "the own digest is not listed")
        require(approves(g.gid, s.S, ctx, message), "not approved")
        s.aud, s.cms, s.total, s.mu = aud, cms, total, fips.message_hash(g.pk, ctx, message)
        s.ssid = session_id(g, s.mu, s.S, cms, total, [aud])
        sig = fips.sign(fips.keygen(87, a.session_seed)[1], session_context(P), g.gid + le(self.i, 2) + s.ssid, F(a.key, TAG, 3, s.tk)[:32])
        require(sig, "the session signature did not finish")
        self.keep(s, SIGN)
        return s.sd + b"".join(s.nonce_seeds[k] for k in audited(P, aud)) + sig

    def sign(self, request):
        """hd, all sd, the other signers' signatures -> outcomes, then a response or a coin seed where the outcome has one."""
        g, P, a, i, r = self.g, self.P, self.a, self.i, Reader(request)
        s, sds, sigs = self.take(r, SIGN), split(r.take(48 * P.T), 48), split(r.take(SIG * (P.T - 1)), SIG)
        r.done()
        opens = [commitment(g, j, sd, [set_code(s.S)]) for j, sd in zip(s.S, sds)]
        require([cm for cm, _ in opens] == s.cms, "a seed does not open its digest")
        require(all(session_verifies(g, j, s.ssid, sig) for j, sig in zip([j for j in s.S if j != i], sigs)), "session signature")  # (V20)
        ks = live(P, s.aud)
        picks = [steer(g, s.mu, w) for w in opened(P, unpack(s.total, pad_bits(P)), [only(P, pad, ks) for _, pad in opens])]
        require(any(picks), "no attempt has a challenge")
        nonces, blur = self.draws(s, [k for k, pick in zip(ks, picks) if pick])
        place, x, codes, out, answers = P.place(i, s.S), share(P, a.pieces, i, s.S), [], b"", []
        for k, pick in zip(ks, picks):
            code = NONE
            if pick:
                U, R = coin_of(g, i, k, s.coin_seeds[k], s.ssid)[1], num(F(a.key, COIN, k, s.tk)[:8])
                code = outcome(place, *exponent(P, place, pick.c, x, nonces[k]), int(blur[k]), U, R)
                z = nonces[k][:P.n1] + times(pick.c, x[:P.n1])
                res = residue(g, i, s.S, pick.c, z, s.tops[k])
                if code == RESPOND and not short(place, z, res):
                    code = ABSTAIN
                if code == RESPOND:
                    answers.append((pick.c, z, res))
                out += {RESPOND: pack(2**19 - z, 20), EXCUSE: s.coin_seeds[k], ABSTAIN: b""}[code]
            codes.append(code)
        require(not aligned(place, answers), "the responses are aligned")  # (V21)
        return pack(codes, 2) + out


class OpenSession(Session):
    """An Abort names a party whose value failed. With no name, suspects gives the silent signers, else those who abstained most."""

    def commit_requests(self, salts): return {i: b + set_code(self.S) for i, b in super().commit_requests(salts).items()}

    def take_commitments(self, values):
        P = self.P

        def reader(i, m, r):
            m.cm, m.sw = r.take(64), unpack(r.take(padded_size(P, P.drawn)), pad_bits(P))
            listed, m.next = r.take(128 * P.drawn), r.take(64)
            require(H(P, b"handle", [listed]) == m.hd, "the digests do not give the handle")
            m.listed = split(listed, 64)
        self.read(values, reader)
        return {i: m.next for i, m in self.m.items()}

    def reveal_requests(self, ctx, message, aud):
        """aud must be drawn after all commitments and the message."""
        P, cms = self.P, [m.cm for m in self.m.values()]
        self.ctx, self.message, self.mu = ctx, message, fips.message_hash(self.g.pk, ctx, message)
        self.aud, self.live = aud, live(P, aud)
        self.total = sum(only(P, m.sw, self.live) for m in self.m.values()) % 2**pad_bits(P)
        total = pack(self.total, pad_bits(P))
        self.ssid = session_id(self.g, self.mu, self.S, cms, total, [aud])
        return self.ask(aud + b"".join(cms) + total + le(len(ctx), 1) + ctx + message)

    def read_reveal(self, i, m, r):
        g, P = self.g, self.P
        m.sd, seeds, m.sig = r.take(48), split(r.take(48 * 4), 48), r.take(SIG)
        cm, m.pad = commitment(g, i, m.sd, [set_code(self.S)])
        m.tops = split((m.sw - m.pad) % 2**pad_bits(P), P.n2)
        require(cm == m.cm and all((top < 1024).all() for top in m.tops), "opening")
        require(session_verifies(g, i, self.ssid, m.sig), "session signature")
        tk = H(P, b"token", [g.gid, le(i, 2), m.hd, m.salt, set_code(self.S)])
        for k, seed in zip(audited(P, self.aud), seeds):
            digest, y = nonce_of(g, i, k, seed, tk, P.place(i, self.S))
            require(digest == m.listed[2 * k] and y is not None and (top_bits(P, image(P, g.rho, y)) == m.tops[k]).all(), "audit")

    def sign_requests(self, values):
        g, P = self.g, self.P
        self.read(values, self.read_reveal)
        self.picks = [steer(g, self.mu, w) for w in opened(P, self.total, [only(P, m.pad, self.live) for m in self.m.values()])]
        require(any(self.picks), "no attempt has a challenge")
        sds = b"".join(m.sd for m in self.m.values())
        return self.ask(lambda i: sds + b"".join(m.sig for j, m in self.m.items() if j != i))

    def take_responses(self, i, m, r):
        """The judge."""
        g, P = self.g, self.P
        place, codes, tested, m.z = P.place(i, self.S), r.codes(2, P.K), [], {}
        for a, (k, pick, code) in enumerate(zip(self.live, self.picks, codes)):
            require((code != NONE) == bool(pick), "an outcome does not fit its attempt")
            if code == RESPOND:
                m.z[a] = 2**19 - unpack(r.take(20 * P.n1 // 8), 20)
                tested.append((pick.c, m.z[a], residue(g, i, self.S, pick.c, m.z[a], m.tops[k])))
                require(short(place, *tested[-1][1:]), "a response is long")
            if code == EXCUSE:
                digest, U = coin_of(g, i, k, r.take(48), self.ssid)
                require(digest == m.listed[2 * k + 1] and U >= place.phi, "a false excuse")
        require(not aligned(place, tested), "the responses are aligned")
        m.abstentions = int((codes == ABSTAIN).sum())

    def suspects(self):
        if self.quiet:
            return self.quiet
        most = max(m.abstentions for m in self.m.values())
        return [i for i, m in self.m.items() if m.abstentions == most > 0]
