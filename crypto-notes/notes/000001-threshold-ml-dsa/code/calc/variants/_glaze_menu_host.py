"""A host that tests its own nonces first (proofs/glaze-menu.md, the host). hosted(r, share, leaves) turns a Sized or Menu row into a Hosted row:
the host's nonce has the covariance of a remote signer's divided by share, it binds leaves nonces for an attempt, and the sum has one score fewer.
All programs of _glaze_menu.py (fit, settle, cells_of) then price a remote signer that checks the host's proof. host_bytes gives the host's own call."""
import _glaze_menu as menu
import _lasting_samples as smp
from _glaze_menu import *
from _lasting_samples_relation import counts

STEP_V, RHO, LIMBS, D0, PART, SKIP = 2.0 ** -20, 320, 12, 2.0 ** -58, 0.05, 2.0 ** -11
BAND = 2 * RHO * STEP_V


def clipped(nu, zeta, big):
    """The clipped mass of Rime's Lemma 8 at the shift nu, the share zeta and M = big, with the cut at 6."""
    s, m = nu / sqrt(1 - zeta), nu * nu / 2 - log(big)
    return s * exp(-m * m / (2 * s * s)) / sqrt(2 * math.pi) + m * float(ndtr(m / s)) + big * D0 + 4 * big * exp(-(6 - nu * nu) ** 2 / (2 * s * s))


def host_cost(nu, zeta, big):
    """Z - 1 for the tests of an honest host in one attempt."""
    low = big * exp(-BAND)
    return (clipped(nu, zeta, big) / big + clipped(nu, zeta, low) / low) * low * 1.0001


class Hosted(namedtuple("Hosted", Menu._fields + ("share", "leaves")), Menu):
    __slots__ = ()
    scores = property(lambda r: r.signers - 1)
    name = property(lambda r: Menu.name.fget(r) + ", host 1/%g, %d leaves" % (r.share, r.leaves))
    nu = property(lambda r: sqrt(r.share * r.big_b ** 2 * (1 - float(r.omega2)) / (1 + r.wide)))
    zeta = property(lambda r: r.share * float(r.omega2))
    room = property(lambda r: r.opt.mu * (1 if r.signers == r.t else PART) * r.honest[0] / r.units)

    @property
    def variances(r):
        cut = Fraction(4092 ** 2, 12) + 256 if r.opt.noise is None else Fraction(r.opt.noise)
        n = r.signers - 1 + 1 / Fraction(r.share)
        return tuple((d * d - r.signers * c) / n for d, c in ((r.dev1, 256), (r.dev2, cut), (r.dev0, cut)))

    @property
    def big(r):
        """The least M, in steps of 0.01, whose cost keeps the room."""
        return _big(r.nu, r.zeta, r.room)

    yes = property(lambda r: exp(BAND) / r.big)
    keep = property(lambda r: exp(-BAND) * (1 - (1 - (r.leaves - 1) * SKIP) * (1 - r.yes) ** r.leaves - SKIP * sum((1 - r.yes) ** j for j in range(1, r.leaves))))
    tried = property(lambda r: 1 / r.yes - r.leaves * (1 - r.yes) ** r.leaves / (1 - (1 - r.yes) ** r.leaves))


@functools.cache
def _big(nu, zeta, room):
    return least(101, 4000, lambda x: host_cost(nu, zeta, x / 100) <= room) / 100


def hosted(r, share=1, leaves=10, **levers):
    return Hosted(*lift(r, **levers)[:len(Menu._fields)], share, leaves)


def host_bytes(r):
    """What a call adds: cells of refused leaves for all, and the host's proof, listed and handed to one verifier."""
    listed, handed = smp.proof(133 + r.tried * (257 + LIMBS), 4)
    depth = ceil(log2(r.leaves))
    return (r.tried - 1) * (r.cells + 32) + 48 * (depth + 1), listed + 32 * (1 + r.tried) + 48 * depth, handed


class Level(menu.Level):
    def __init__(self, r, **k):
        super().__init__(r, **k)
        self.host = host_cost(r.nu, r.zeta, r.big) if isinstance(r, Hosted) else None

    def total(self, level, n, hs):
        if self.host is None:
            return super().total(level, n, hs)
        bad = [sum(self.parts(level, n, h)) for h in hs if h <= self.s]
        good = [(sum(self.parts(level, n, h - 1)) * (h - 1) if h > 1 else 0) / h + self.host * self.units / h for h in hs]
        return (1 + 1e-5) * max(bad + good)


_classes, _parts, _rippled, _goal = menu.classes, menu.parts, sized.rippled, sized.goal_f


@functools.cache
def classes(r, k, rule):
    return _classes(r._replace(level=r.level - 1000 * log(r.keep)) if isinstance(r, Hosted) else r, k, rule)


def parts(r, k, toss, proof):
    each, (c, d) = _parts(r, k, toss, proof)
    if not isinstance(r, Hosted):
        return each, (c, d)
    cells, listed, handed = host_bytes(r)
    return each, (c, d - proof + cells + listed + handed)


sized.Level = Level
menu.classes = lasting.classes = samples.classes = classes
menu.parts = lasting.parts = samples.parts = parts
sized.rippled = lambda r, h=None: _rippled(r, h or (max(1, r.honest[0] - 1) if isinstance(r, Hosted) else None))
sized.goal_f = lambda r: _goal(r) - (log2(r.leaves) if isinstance(r, Hosted) else 0)
