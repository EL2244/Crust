"""Sections 6.1 and 6.3 of moulin-unaided.md: Deal and the steps of share conversion."""
import numpy as np
from . import signing
from .channel import Field
from .encoding import G, Hash, pack
from .field import P, q, mul, centred, degree_below, Y_POWERS
from .rows import Claim

NK = 5895
C9 = 6          # the number of values in check C9


def _values_at(const, coef, j, m):
    """coef has the highest degree first."""
    acc = np.zeros_like(const)
    for c in coef:
        acc = (acc + c) * j % m
    return (acc + const) % m


def wide_integers(run):
    """wm, then wb, as one vector of 1,301."""
    dk = run.draw("early", "wide", 0).read(64)
    return signing.chain_vector([G("draw", dk, "wide", k) for k in range(4)], 1301, 13)


class Deal:
    """receivers maps an index in hash inputs to the point on the polynomials."""

    def __init__(self, run, T, receivers):
        self.run, self.T, self.receivers = run, T, receivers
        self.receives = run.idx in receivers

    def send(self, R, bl):
        """Steps 1 and 2. Returns the field of dealt values."""
        run, out = self.run, {}
        self.wide = np.zeros(1301, dtype=np.int64)
        if run.computes:
            self.wide = wide_integers(run)
            cp = run.draw("early", "deal", 0).uniform((self.T - 1) * (NK + C9), P).reshape(self.T - 1, -1)
            cq = run.draw("early", "deal", 1).uniform((self.T - 1) * 1301, q).reshape(self.T - 1, -1)
            for j, pt in self.receivers.items():
                vp = _values_at(np.concatenate([R, bl]), cp, pt, P)
                vq = _values_at(self.wide % q, cq, pt, q)
                if j == run.idx:
                    self.own = vp, vq
                else:
                    out[j] = run.Encrypt(j, vp, vq)
        return Field("hand", "dealt", run.S, [(P, NK + C9), (q, 1301)], out, {i: list(self.receivers) for i in run.S})

    def take(self, got):
        """The sums of step 3."""
        if self.receives:
            parts = [self.run.Decrypt(i, *c) for i, c in got.items()] + ([self.own] if self.run.computes else [])
            fp, fq = sum(p[0] for p in parts) % P, sum(p[1] for p in parts) % q
            self.f, self.fb, self.fq, self.fbq = fp[:NK], fp[NK:], fq[:1280], fq[1280:]

    def tossed(self, total):
        """Prepares step 4. The program opens the sums."""
        self.cv = cv = np.array([G("toss", self.run.sid, 4, total, n, 0).uniform(NK, P) for n in range(1, C9 + 1)])
        assert ((0 <= cv) & (cv < P)).all()
        self.run.dg = Hash("vectors", self.run.dg, *[pack(v, P) for v in cv])
        val = pack((self.fb + mul(cv, self.f).sum(axis=1)) % P, P) if self.receives else None
        self.listed = Field("list", "c9/points", self.receivers, [(P, C9)], val, for_new=True)

    def check(self, got):
        self.run.need(degree_below([got["c9/open"]] + got["c9/points"], self.T, P), "C9")

    # 6.3
    def conversion_share(self, conv):
        s1 = conv.m[0, :1280] + (conv.tie[0, :1280] if self.run.lead else 0)
        x = (np.concatenate([s1, conv.m[:, 1280:].ravel()]) - self.wide) % P
        self.wide = None
        return x

    def weights(self, sd):
        run = self.run
        raw = [G("weights", run.sid, pack(sd, P), j).read(1280) for j in range(21)]
        self.cw = np.array([np.frombuffer(r, np.uint8) for r in raw]).astype(np.int64) - 128
        assert ((-128 <= self.cw) & (self.cw < 128)).all()
        run.dg = Hash("weights", run.dg, *[(c + 128).astype(np.uint8).tobytes() for c in self.cw])

    def xi_claim(self, conv, db, added=0):
        a = np.concatenate([self.cw.reshape(7, 3, 1280).transpose(0, 2, 1) % P, np.broadcast_to(Y_POWERS, (7, 3, 3))], axis=1)
        return Claim(conv, a, ((added - db) % P).reshape(7, 3))

    def c11_field(self):
        val = pack((self.cw @ self.fq + self.fbq) % q, q) if self.receives else None
        return Field("list", "c11/points", self.receivers, [(q, 21)], val, for_new=True)

    def check_c11(self, xi, dq, points):
        at0 = (centred(xi, P) - self.cw @ (dq % q)) % q
        self.run.need(degree_below([at0] + points, self.T, q), "C11")


def conversion_rows(mpc, out):
    return mpc.rows(out["conv"], [(np.s_[:, :1280], out["ties"]["conv"])]), mpc.rows(out["sd"])


def sd_claim(rows):
    return Claim(rows, Y_POWERS, np.zeros((4, 3), dtype=np.int64))
