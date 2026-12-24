"""One round after the message, for the ML-DSA-87 verifier.

Commit and Bind run ahead of the message and fix a batch. The batch's digest and a counter form a stamp of 66 bytes,
which heads the context string. Stamp and message give small digits, which mix committed columns into each nonce.
"""
from functools import cache
from math import isqrt

import numpy as np

import fips
from core import (F, H, ONE, TAG, Reader, Record, image, le, mul, num, pack, q, require, set_code, split, steer, times, unpack)
from sign import COMMIT, REVEAL as BIND, SIGN, Session, Signer

FREE, COLUMN = 4096, 8193  # the first labels of free parts and of columns


def tops_size(P): return 10 * P.n2 // 8 * P.K + 18 * P.n2 // 8 * len(P.bases)
def pack_tops(nonces, columns): return pack(nonces, 10) + pack(columns, 18)
def unpack_tops(P, b): return unpack(b[:10 * P.n2 // 8 * P.K], 10), unpack(b[10 * P.n2 // 8 * P.K:], 18)
def committed_seed(g, i, sd): return split(H(g.P, b"commit", [g.gid, le(i, 2), sd], 128), 64)
def batch_digest(g, S, cms, total, pads): return H(g.P, b"batch", [g.gid, set_code(S), b"".join(cms) + total, b"".join(pads)])
def stream(P, c, use, k, size): return H(P, b"content", [c.digest, c.bind + le(use, 1) + le(k, 2)], size)


def digits(P, c, k):
    """One polynomial of centred digits for each column."""
    m, top = len(P.bases), min(256 // b * b for b in P.bases)
    data = np.frombuffer(stream(P, c, 1, k, 280 * m), np.uint8).astype(np.int64)
    kept = np.concatenate([data[data < top], np.zeros(256 * m, np.int64)])[:256 * m]
    return [x % b - b // 2 for x, b in zip(split(kept, 256), P.bases)]


def fresh_offset(P, c, k):
    """A public vector with 80 entries of 1 or -1, which makes each commitment fresh."""
    b, y = stream(P, c, 2, k, 816), np.zeros(P.n1, np.int64)
    places = [num(x) % 2048 for x in split(b[10:], 2)]
    for e in range(80):
        last = P.n1 - 80 + e
        while places and places[0] > last:
            places.pop(0)
        j = places.pop(0) if places else last
        y[last] = y[j]
        y[j] = 1 - 2 * (num(b[:10]) >> e & 1)
    return y


@cache
def cosines():
    """2^14 cos(pi e / 256), rounded, for e in [0, 512)."""
    c = 0
    for _ in range(7):
        c = isqrt((ONE + c) * ONE // 2)
    v = [ONE, c]
    for _ in range(510):
        v.append(2 * mul(c, v[-1]) - v[-2])
    return np.array([x * 2**14 + ONE // 2 >> 256 for x in v], np.int64)


def narrow(P, u):
    """Whether the squared largest singular value of the K by m matrix of digits stays below the bound at each of
    128 roots of X^256 + 1: a Cholesky test, in fixed point, that bound * I - u u* is positive definite."""
    at = np.arange(256).reshape(-1, 1) * (2 * np.arange(128) + 1)
    re, im = [(np.array(u) @ cosines()[(at + turn) % 512]).transpose(2, 0, 1) for turn in (0, 384)]
    inner = lambda x, y: np.einsum("sia,sla->sil", x, y)
    A = 2**28 * P.tilt * np.eye(P.K, dtype=np.int64) - inner(re, re) - inner(im, im) >> 17
    B = inner(re, im) - inner(im, re) >> 17
    for p in range(P.K):
        d, x, y = A[:, p, p:p + 1], A[:, p, p + 1:], B[:, p, p + 1:]
        below = np.diagonal(A, axis1=1, axis2=2)[:, p + 1:]
        if (d <= 0).any() or (below <= 0).any() or (np.maximum(abs(x), abs(y)) > 2**11 * P.tilt).any() or (x * x + y * y > d * below).any():
            return False
        a, b = ((x << 30) // d)[:, :, None], (-(y << 30) // d)[:, :, None]
        x, y = x[:, None, :], y[:, None, :]
        A[:, p + 1:, p + 1:] -= a * x - b * y >> 30  # only the upper triangles are read
        B[:, p + 1:, p + 1:] -= a * y + b * x >> 30
    return True


def content(g, digest, counter, ctx, message):
    """What a stamp and a message fix. It passes if one byte of its identifier is zero and its digits are narrow."""
    c = Record(digest=digest, stamp=digest + le(counter, 2))
    c.mu = c.bind = fips.message_hash(g.pk, c.stamp + ctx, message)
    c.ssid = stream(g.P, c, 0, 0, 64)
    c.u = [digits(g.P, c, k) for k in range(g.P.K) if c.ssid[0] == 0]
    c.passes = c.ssid[0] == 0 and narrow(g.P, c.u)
    return c


def picks_of(g, total, c):
    P, (nonces, columns) = g.P, unpack_tops(g.P, total)
    nonces, columns = split((nonces * 2**13 + P.T * 4095) % q, P.n2), split((columns * 2**5 + P.T * 15) % q, P.n2)
    picks = []
    for k, u in enumerate(c.u):
        y = fresh_offset(P, c, k)
        pick = steer(g, c.mu, (image(P, g.rho, np.concatenate([y, nonces[k]])) + sum(map(times, u, columns))) % q)
        if pick:
            pick.offset = pick.offset + y
        picks.append(pick)
    return picks


def verify_stamped(pk, ctx, message, sig):
    """The verifier supplies ctx. The key must serve no use that gives a context of 66 bytes or more another meaning."""
    return len(sig) == 66 + 4627 and len(ctx) <= 189 and fips.verify(87, pk, sig[:66] + ctx, message, sig[66:])


class StampedSigner(Signer):
    def draws(self, s):
        """The cores of the nonces, which the accept test reads, their free parts, and the columns."""
        P = self.P
        return ([self.nonce(s, k) for k in range(P.K)], [self.nonce(s, FREE + k, P.free) for k in range(P.K)],
                [self.nonce(s, COLUMN + m, P.column) for m in range(len(P.bases))])

    def commit(self, request, fresh):
        """hd, salt, S -> cm, top bits of nonces and columns in clear, the next hd."""
        g, P, r = self.g, self.P, Reader(request)
        s, salt, S = self.take(r, COMMIT), r.take(32), r.signers(P, self.i)
        r.done()
        s.S, s.tk = S, H(P, b"token", [g.gid, le(self.i, 2), s.hd, salt, set_code(S)])
        cores, free, columns = self.draws(s)
        s.sd = F(self.a.key, TAG, 3, s.tk)[:48]
        s.cm = committed_seed(g, self.i, s.sd)[0]
        self.keep(s, BIND)
        tops = pack_tops(np.concatenate([image(P, g.rho, x + f) >> 13 for x, f in zip(cores, free)]),
                         np.concatenate([image(P, g.rho, x) >> 5 for x in columns]))
        return s.cm + tops + self.offer(fresh)

    def bind(self, request):
        """hd, cms, the sum of top bits -> sd."""
        r = Reader(request)
        s, cms, total = self.take(r, BIND), split(r.take(64 * self.P.T), 64), r.take(tops_size(self.P))
        r.done()
        require(cms[s.S.index(self.i)] == s.cm, "the own digest is not listed")
        s.cms, s.total = cms, total
        self.keep(s, SIGN)
        return s.sd

    def sign(self, request, approves):
        """hd, all sd, counter, ctx, msg -> flags and masked responses."""
        g, P, r = self.g, self.P, Reader(request)
        s, sds, counter, ctx = self.take(r, SIGN), split(r.take(48 * P.T), 48), r.number(2), r.take(r.number(1))
        message = r.rest()
        require(len(ctx) <= 189, "the context is too long")
        opens = [committed_seed(g, j, sd) for j, sd in zip(s.S, sds)]
        require([cm for cm, _ in opens] == s.cms, "a seed does not open its digest")
        c = content(g, batch_digest(g, s.S, s.cms, s.total, [pad for _, pad in opens]), counter, ctx, message)
        require(c.passes and approves(g.gid, s.S, ctx, message), "not narrow, or not approved")  # (V22), (V14)
        return self.mixed_responses(s, c)

    def mixed_responses(self, s, c):
        g, P = self.g, self.P
        if num(F(self.a.key, TAG, 2, s.tk)[:2]) % 4096 == 0:  # The proof needs that one token in 4,096 gives nothing.
            return bytes((P.K + 7) // 8)
        (cores, free, columns), s.ssid, s.picks = self.draws(s), c.ssid, picks_of(g, s.total, c)
        flags = self.set_flags(s, {k: y for k, y in enumerate(cores) if s.picks[k]})
        mixed = {k: cores[k] + free[k] + sum(map(times, c.u[k], columns)) for k in range(P.K) if s.flags[k]}
        return flags + self.responses(s, mixed, s.flags)


class StampedSession(Session):
    def commit_requests(self, salts): return {i: b + set_code(self.S) for i, b in super().commit_requests(salts).items()}

    def take_commitments(self, values):
        def reader(i, m, r): m.cm, m.tops, m.next = r.take(64), unpack_tops(self.P, r.take(tops_size(self.P))), r.take(64)
        self.read(values, reader)
        return {i: m.next for i, m in self.m.items()}

    def bind_requests(self):
        ms = self.m.values()
        self.total = pack_tops(sum(m.tops[0] for m in ms) % (q - 1 >> 13), sum(m.tops[1] for m in ms) % (q - 1 >> 5))
        return self.ask(b"".join(m.cm for m in ms) + self.total)

    def take_bindings(self, values):
        def reader(i, m, r):
            m.sd = r.take(48)
            cm, m.pad = committed_seed(self.g, i, m.sd)
            require(cm == m.cm, "opening")
        self.read(values, reader)

    def sign_requests(self, ctx, message):
        """Searches the counter: about 500 hashes of the message."""
        g, ms = self.g, self.m.values()
        require(len(ctx) <= 189, "the context is too long")
        digest = batch_digest(g, self.S, [m.cm for m in ms], self.total, [m.pad for m in ms])
        counter = next((n for n in range(2**16) if content(g, digest, n, ctx, message).passes), None)
        require(counter is not None, "no counter passes")
        c = content(g, digest, counter, ctx, message)
        self.ctx, self.message, self.stamp, self.picks = ctx, message, c.stamp, picks_of(g, self.total, c)
        return self.ask(b"".join(m.sd for m in ms) + le(counter, 2) + le(len(ctx), 1) + ctx + message)
