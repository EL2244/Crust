"""Section 5 of moulin-unaided.md: one-time MAC rows, Reveal and AssertZero."""
import numpy as np
from .channel import Field, RAW
from .encoding import pack, unpack
from .field import P, mul, fmul


class Rows:
    """n rows of the same width: key (n, 3), masks (n, w), products (n, w, 3), public ties (n, w)."""

    def pick(self, where):
        r = Rows()
        r.key, r.m, r.prod, r.tie = self.key[where], self.m[where], self.prod[where], self.tie[where]
        return r


class Claim:
    """y = const + sum a (mask + tie) on each row. a has shape (n, w, 3), const (n, 3)."""

    def __init__(self, rows, a, const):
        self.rows, self.a = rows, np.broadcast_to(a, rows.prod.shape)
        self.y0 = (const + mul(self.a, rows.tie[:, :, None]).sum(axis=1)) % P

    def share(self, lead):
        return (mul(self.a, self.rows.m[:, :, None]).sum(axis=1) + (self.y0 if lead else 0)) % P

    def check_shares(self, y):
        """One element of F for each row."""
        return (fmul(self.a, self.rows.prod).sum(axis=1) - fmul((y - self.y0) % P, self.rows.key)) % P


def check_commitment(run, name, reveal, ys, zero):
    """Step 2 of Reveal: the commitment to the padded check share, and its opening."""
    delta = sum(c.check_shares(y).sum(axis=0) for c, y in zip(reveal, ys))
    delta = delta + sum(c.check_shares(0).sum(axis=0) for c in zero)
    x = pack((delta + run.zs(3, P, "check", run.dg)) % P, P)
    rnd = run.draw("check", "check-rnd", 0, run.dg, x).read(64)
    return run.commit(name + "-open", x, rnd), rnd


def mac_call(run, name, reveal=(), zero=(), for_new=False, first=(), after_first=None, last=None):
    """Reveal on some claims and AssertZero on others. A new party holds no claims, and reveal then
    gives the row counts. Returns the revealed values and the other fields that were read."""
    ys, extra = [], {}
    if reveal:
        sizes = [c if run.new else len(c.y0) for c in reveal]
        y = np.zeros((sum(sizes), 3), dtype=np.int64) if run.new else np.concatenate([c.share(run.lead) for c in reveal])
        got = yield from run.round(*run.padded_sums([(name + "/y", y, for_new)], "reveal", run.dg), *first)
        extra.update(got)
        ys = np.split(got[name + "/y"].reshape(-1, 3), np.cumsum(sizes)[:-1])
        if after_first:
            after_first(ys)
    com = rnd = None
    if run.computes:
        com, rnd = check_commitment(run, name, reveal, ys, zero)
    got = yield from run.round(Field("echo", name + "-commit", run.S, [(RAW, 81)], com, run.S))
    coms = got.get(name + "-commit")
    got = yield from run.round(Field("echo", name + "-open", run.S, [(RAW, 64)], rnd, run.S), *(last(ys) if last else ()))
    extra.update(got)
    if not run.new:
        opened = [unpack(run.uncommit(j, name + "-open", c, r), 3, P, "C5")
                  for j, c, r in zip(run.S, coms, got[name + "-open"])]
        run.need(not (sum(opened) % P).any(), "C6", name)
    return ys, extra


Reveal = mac_call


def AssertZero(run, name, claims):
    return mac_call(run, name, zero=claims)
