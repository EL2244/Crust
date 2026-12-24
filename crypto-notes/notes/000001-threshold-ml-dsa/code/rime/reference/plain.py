"""One round after the message with no stamp. The coordinator searches a salt, and the signature is an ordinary one."""
import fips
from core import H, Reader, Record, le, num, require, set_code, split
from sign import REVEAL
from stamped import StampedSession, StampedSigner, digits, narrow, picks_of, stream, tops_size


def batch(g, S, cms, total, ctx, message):
    mu = fips.message_hash(g.pk, ctx, message)
    return Record(mu=mu, digest=H(g.P, b"batch", [g.gid, set_code(S), b"".join(cms) + total, mu]))


def passes(P, c, salt):
    """Sets the content of this salt. It passes if 17 bits of its identifier are zero and its digits are narrow."""
    c.bind = salt
    c.ssid = stream(P, c, 0, 0, 64)
    if num(c.ssid[:4]) % 2**17:
        return False
    c.u = [digits(P, c, k) for k in range(P.K)]
    return narrow(P, c.u)


class PlainSigner(StampedSigner):
    def sign(self, request, approves):
        """hd, cms, the sum of top bits, salt, ctx, msg -> flags and masked responses."""
        g, P, r = self.g, self.P, Reader(request)
        s = self.take(r, REVEAL)  # the state that Commit left
        cms, total, salt = split(r.take(64 * P.T), 64), r.take(tops_size(P)), r.take(32)
        ctx, message = r.take(r.number(1)), r.rest()
        require(cms[s.S.index(self.i)] == s.cm, "the own digest is not listed")  # (V13)
        s.total, c = total, batch(g, s.S, cms, total, ctx, message)
        require(passes(P, c, salt) and approves(g.gid, s.S, ctx, message), "not narrow, or not approved")  # (V22), (V14)
        return self.mixed_responses(s, c)


class PlainSession(StampedSession):
    def sign_requests(self, ctx, message, fresh):
        """Counts the last eight of 32 fresh bytes up until the content passes: about 2^17 short hashes."""
        g, cms = self.g, [m.cm for m in self.m.values()]
        self.bind_requests()
        c, salt = batch(g, self.S, cms, self.total, ctx, message), fresh
        while not passes(g.P, c, salt):
            salt = salt[:24] + le((num(salt[24:]) + 1) % 2**64, 8)
        self.ctx, self.message, self.picks = ctx, message, picks_of(g, self.total, c)
        return self.ask(b"".join(cms) + self.total + salt + le(len(ctx), 1) + ctx + message)
