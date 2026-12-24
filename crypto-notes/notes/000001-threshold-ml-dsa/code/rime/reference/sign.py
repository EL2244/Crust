"""Signing with masked responses, and with accept bits first. The other forms extend these two classes.

A session is Commit (ahead of the message), Reveal and Sign, and in the flags form Respond. Each call maps the bytes
of a request to the bytes of a value, or raises Abort.
"""
import numpy as np

import fips
from core import (COIN, F, H, NONCE, TAG, Abort, Reader, Record, accept, combine, image, le, mask, num, opened,
                  pack, pack_mod_q, pad_bits, q, require, residual, sample, set_code, share, split, steer, times, top_bits,
                  unpack, xor)

COMMIT, REVEAL, SIGN, RESPOND = 2, 3, 4, 5
MOST = 4  # flags form: the most responses that one Respond gives


def padded_size(P, count): return P.n2 // 8 * pad_bits(P) * count


def commitment(g, i, seed, bound=()):
    """The digest that commits to a pad's seed, and the pad."""
    out = H(g.P, b"commit", [g.gid, le(i, 2), *bound, seed], 64 + padded_size(g.P, g.P.drawn))
    return out[:64], unpack(out[64:], pad_bits(g.P))


def session_id(g, mu, S, cms, total, aud=(), hds=()):
    return H(g.P, b"session", [g.gid, mu, set_code(S), *aud, b"".join(cms), total, *hds])



class Signer:
    """A party's share and its states, which serve this group and party alone. A state lives in memory under its
    handle, and each step uses it up."""

    def __init__(self, a):
        self.a, self.g, self.P, self.i, self.states = a, a.g, a.g.P, a.i, {}

    def keep(self, s, step): s.step, self.states[s.hd] = step, s

    def take(self, r, step):
        """Reads a handle and takes the state that waits for this step. It is gone whatever follows."""
        hd = r.take(64)
        require(hd in self.states and self.states[hd].step == step, "no state for this step")  # (V11)
        return self.states.pop(hd)

    def offer(self, fresh):
        """A handle from 48 fresh bytes. It names the state of one session."""
        s = Record(hd=H(self.P, b"handle", [fresh]))
        self.keep(s, COMMIT)
        return s.hd

    def nonce(self, s, k, variances=None):
        V = self.P.places[0].V
        v1, v2 = variances or (32 * V, V)
        y = sample(self.P, self.a.key, NONCE, H(self.P, b"nonce", [s.tk, le(k, 2)]), (v1, 1), (v2, 1))
        require(y is not None, "the sampler gave no value")
        return y

    def commit(self, request, fresh):
        """hd, salt (bound: and S with its handles) -> cm, the padded cells sw of K commitments, the next hd."""
        g, P, r = self.g, self.P, Reader(request)
        s, salt = self.take(r, COMMIT), r.take(32)
        S, hds = (r.signers(P, self.i), r.take(64 * P.T)) if P.bound else (None, None)  # (V12)
        r.done()
        require(not P.bound or split(hds, 64)[S.index(self.i)] == s.hd, "the own handle is not listed")
        s.S, s.hds = S, [hds] * P.bound
        s.tk = H(P, b"token", [g.gid, le(self.i, 2), s.hd, salt] + ([set_code(S), hds, fresh] if P.bound else []))
        tops = np.concatenate([top_bits(P, image(P, g.rho, self.nonce(s, k))) for k in range(P.K)])
        s.sd = F(self.a.key, TAG, 2, s.tk)[:48]
        s.cm, pad = commitment(g, self.i, s.sd)
        self.keep(s, REVEAL)
        return s.cm + pack(tops + pad, pad_bits(P)) + self.offer(fresh)

    def reveal(self, request, approves):
        """hd, S, cms, sum, ctx, msg -> sd, the seed of the pad, if the application approves.
        Bound: sd under the co-signers' gates, then a tag and a gate for each co-signer."""
        g, P, r = self.g, self.P, Reader(request)
        s, S = self.take(r, REVEAL), r.signers(P, self.i)  # (V12)
        cms, total, ctx = split(r.take(64 * P.T), 64), r.take(padded_size(P, P.K)), r.take(r.number(1))
        message = r.rest()
        require(s.S in (None, S), "another signer set")  # (V12)
        require(cms[S.index(self.i)] == s.cm, "the own digest is not listed")  # (V13)
        require(approves(g.gid, S, ctx, message), "not approved")  # (V14)
        s.S, s.cms, s.total, s.mu = S, cms, total, fips.message_hash(g.pk, ctx, message)
        s.ssid = session_id(g, s.mu, S, cms, total, hds=s.hds)
        self.keep(s, SIGN)
        others = [j for j in S if j != self.i and P.bound]
        return xor(s.sd, *[self.tag_gate(s, j, j)[32:] for j in others]) + b"".join(self.tag_gate(s, j, self.i) for j in others)

    def tag_gate(self, s, j, maker): return F(self.a.pair[j], TAG, maker, s.ssid)[:80]

    def sign(self, request):
        """hd, all sd (options: the co-signers' tags; want) -> flags and, in the masked form, a response for each set flag."""
        g, P, r = self.g, self.P, Reader(request)
        s, sds, tags = self.take(r, SIGN), split(r.take(48 * P.T), 48), split(r.take(32 * (P.T - 1) * P.bound), 32)
        want = r.codes(1, P.K) if P.wanted else np.ones(P.K)  # (V23)
        r.done()
        opens = [commitment(g, j, sd) for j, sd in zip(s.S, sds)]
        require([digest for digest, _ in opens] == s.cms, "a seed does not open its digest")  # (V15)
        for j, tag in zip([j for j in s.S if j != self.i], tags):
            require(tag == self.tag_gate(s, j, j)[:32], "tag")  # (V18)
        s.picks = [steer(g, s.mu, w) for w in opened(P, unpack(s.total, pad_bits(P)), [pad for _, pad in opens])]
        require(any(s.picks), "no attempt has a challenge")
        nonces = {k: self.nonce(s, k) for k, pick in enumerate(s.picks) if pick and want[k]}
        bits = self.set_flags(s, nonces)
        if P.form != "flags":
            return bits + self.responses(s, nonces, s.flags)
        self.keep(s, RESPOND)
        return bits

    def respond(self, request):
        """Flags form: hd, wanted attempts -> a response for each that is wanted and was accepted."""
        r = Reader(request)
        s, wanted = self.take(r, RESPOND), r.codes(1, self.P.K)
        r.done()
        require(wanted.sum() <= MOST, "too many responses wanted")  # (V17)
        wanted = wanted & s.flags
        return self.responses(s, {k: self.nonce(s, k) for k in map(int, np.flatnonzero(wanted))}, wanted)

    def set_flags(self, s, nonces):
        P, a = self.P, self.a
        s.lb = H(P, b"challenges", [s.ssid, b"".join(p.ctilde if p else bytes(P.dsa.ctilde) for p in s.picks)])
        tested, s.flags = residual(P, a.pieces, a.estimates, self.i, s.S), np.zeros(P.K, np.int64)
        for k, y in nonces.items():
            label = H(P, b"coin", [s.tk, s.lb, le(k, 2)])
            s.flags[k] = accept(P, s.picks[k].c, tested, y, [num(F(a.key, COIN, j, label)[:8]) for j in range(64)])  # (V16)
        return pack(s.flags, 1)

    def responses(self, s, nonces, wanted):
        """y + c s1 mod q, under masks that cancel in the sum over the signers."""
        P, a, out = self.P, self.a, b""
        s1 = share(P, a.pieces, self.i, s.S)[:P.n1]
        for k in map(int, np.flatnonzero(wanted)):
            z = nonces[k][:P.n1] + times(s.picks[k].c, s1) * pow(P.L, -1, q)
            for j in s.S:
                if j != self.i:
                    z = z + (1 if j > self.i else -1) * mask(P, a.pair[j], self.i, j, H(P, b"mask", [s.lb, le(k, 2)]))
            out += pack_mod_q(z % q)
        return out


class Session:
    """The coordinator's side of one session. It holds no secret. A value that fails a test raises Abort with its sender."""

    def __init__(self, g, handles):
        self.g, self.P, self.S, self.stamp = g, g.P, tuple(sorted(handles)), b""
        self.quiet, self.local = [i for i in self.S if not handles[i]], {}
        require(self.P.form in ("open", "clear") or not self.quiet, "silence")
        for i in self.S:
            require(len(handles[i]) == 64 or i in self.quiet, "handle", i)
        require(not self.quiet, "silence")
        self.m = {i: Record(hd=handles[i]) for i in self.S}
        self.live = range(self.P.K)

    def ask(self, body): return {i: m.hd + (body(i) if callable(body) else body) for i, m in self.m.items()}

    def read(self, values, reader, parties=None, disputes=False):
        self.quiet = [i for i in parties or self.S if not values[i]]  # An empty value is silence.
        require(self.P.form in ("open", "clear") or not self.quiet, "silence")  # Forms with a judge read the others first.
        for i in parties or self.S:
            if i in self.quiet:
                continue
            r = Reader(values[i])
            try:
                reader(i, self.m[i], r)
                r.done()
            except Abort as e:
                raise Abort(str(e), i)
        require(disputes or not self.quiet, "silence")  # A caller that looks for disputes tests this after them.

    def commit_requests(self, salts):
        """The salts must be drawn after the signers and their handles are fixed."""
        for i, m in self.m.items():
            m.salt = salts[i]
        bound = set_code(self.S) + b"".join(m.hd for m in self.m.values()) if self.P.bound else b""
        return self.ask(lambda i: salts[i] + bound)

    def take_commitments(self, values):
        """Gives the signers' next handles."""
        def reader(i, m, r): m.cm, m.sw, m.next = r.take(64), unpack(r.take(padded_size(self.P, self.P.K)), pad_bits(self.P)), r.take(64)
        self.read(values, reader)
        return {i: m.next for i, m in self.m.items()}

    def reveal_requests(self, ctx, message):
        P, ms = self.P, self.m.values()
        self.ctx, self.message, self.mu = ctx, message, fips.message_hash(self.g.pk, ctx, message)
        self.total = sum(m.sw for m in ms) % 2**pad_bits(P)
        return self.ask(set_code(self.S) + b"".join(m.cm for m in ms) + pack(self.total, pad_bits(P)) + le(len(ctx), 1) + ctx + message)

    def read_reveal(self, i, m, r):
        """The tests on one Reveal value alone. In a bound session the seed is gated, so only the length is tested here."""
        m.sd, m.to = r.take(48), {j: r.take(80) for j in self.S if j != i and self.P.bound}
        require(self.P.bound or commitment(self.g, i, m.sd)[0] == m.cm, "opening")

    def sign_requests(self, values):
        self.read(values, self.read_reveal)
        for i, m in self.m.items():
            m.sd = xor(m.sd, *[other.to[i][32:] for other in self.m.values() if i in other.to])
            digest, m.pad = commitment(self.g, i, m.sd)
            require(digest == m.cm, "opening")  # A false gate can be a co-signer's.
        self.picks = [steer(self.g, self.mu, w) for w in opened(self.P, self.total, [m.pad for m in self.m.values()])]
        require(any(self.picks), "no attempt has a challenge")
        sds = b"".join(m.sd for m in self.m.values())
        return self.ask(lambda i: sds + b"".join(m.to.get(i, b"")[:32] for m in self.m.values()))

    def want(self, local_value=None):
        """Option of wanted attempts: the end of a Sign request. The local signer gets all bits. The others get its
        flags, and may set no other."""
        if local_value:
            flags = Reader(local_value).codes(1, self.P.K)
            self.picks = [pick if flag else None for pick, flag in zip(self.picks, flags)]
        return pack([local_value is None or pick is not None for pick in self.picks], 1)

    def read_flags(self, m, r):
        m.flags = r.codes(1, self.P.K)
        require(all(pick or not bit for pick, bit in zip(self.picks, m.flags)), "a bit is set where there is no challenge")

    def respond_requests(self, values):
        """Flags form: the first four attempts that all accepted, or None."""
        self.read(values, lambda i, m, r: self.read_flags(m, r))
        wanted = [k for k in self.live if all(m.flags[k] for m in self.m.values())][:MOST]
        self.wanted = np.isin(np.arange(self.P.K), wanted).astype(np.int64)
        return self.ask(pack(self.wanted, 1)) if wanted else None

    def take_responses(self, i, m, r):
        if self.P.form == "flags":
            m.flags = self.wanted
        else:
            self.read_flags(m, r)
        m.z = {k: r.mod_q(self.P.n1) for k in map(int, np.flatnonzero(m.flags))}

    def finish(self, values):
        """The signature of the first attempt that all answered and that combines, or None."""
        g = self.g
        self.read(values, self.take_responses)
        for k, pick in enumerate(self.picks):
            if all(k in m.z for m in self.m.values()):
                sig = combine(g, pick, (pick.offset + sum(m.z[k] for m in self.m.values())) % q)
                if sig and fips.verify(self.P.suite.level, g.pk, self.stamp + self.ctx, self.message, sig):
                    return self.stamp + sig
