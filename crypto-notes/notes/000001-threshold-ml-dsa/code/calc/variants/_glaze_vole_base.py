"""Fields, sizes and records that the parts of glaze_vole_inputs.py share (proofs/glaze-vole.md, Tables A to E)."""
from types import SimpleNamespace as NS

from _inputs_kit import *

P, E, BITS = PRIME, 2, 15                    # K = F_P[X]/(X^2 + 1); a key has E * BITS bits
I8 = np.int64


def kmul(a, b):
    a, b = np.asarray(a, I8), np.asarray(b, I8)
    return np.stack([(a[..., 0] * b[..., 0] - a[..., 1] * b[..., 1]) % P, (a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0]) % P], -1)


def kinv(a):
    t = pow(int(a[0] ** 2 + a[1] ** 2) % P, -1, P)
    return np.array([a[0] * t % P, -a[1] * t % P], I8)


def scal(x, a): return np.asarray(x, I8)[..., None] * np.asarray(a, I8) % P
def pack(x): return (x[..., 0, :] + kmul(x[..., 1, :], [0, 1])) % P      # sum of X^b x_b over E values of K


def below(count, *name):
    """Uniform residues by rejection, and the count of rejected values."""
    size = 2 * count + 64
    while True:
        x = np.frombuffer(flow(2 * size, "below", name), np.uint16).astype(I8) % 2 ** BITS
        at = np.flatnonzero(x < P)
        if len(at) >= count:
            return x[at[:count]], int(at[count - 1]) + 1 - count if count else 0
        size *= 2


def residues(x, shape): return isinstance(x, np.ndarray) and x.shape == shape and x.dtype == I8 and bool(((0 <= x) & (x < P)).all())


# Records. A party holds chains[j], the live chain with partner j, and shared[name], its shared batches as a prover.
def chain(sid): return NS(sid=sid, dead=False, mine={}, theirs={}, names={})      # mine, theirs: stores by the number of their start; names: name of a shared batch -> (number, store)
def own_store(): return NS(steps={})
def their_store(delta): return NS(delta=delta, steps={})
def own_step(kind, u, m): return NS(kind=kind, ended=False, u=u, m=m, next=0)      # kind: start, batch or shared; next: the counter of S3
def their_step(kind, k): return NS(kind=kind, ended=False, k=k, tree=set(), named=set())
def shared_batch(u): return NS(u=u, next=0, closed=False, dropped=False, toward={})      # toward[j] = NS(sid, store, number, m, sent, opened)


class Base(Party):
    """What both layers read: rules on forming values, lies of cheaters, and the end of a chain."""

    def __init__(s, net, name, corrupt=False):
        super().__init__(net, name, corrupt)
        s.chains, s.shared, s.pools, s.lie, s.key, s.calls = {}, {}, {}, {}, None, 0

    def forms(s, rule):
        """For a rule on how a value is formed, which cheaters follow to stay in step."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def bend(s, at, value, *more): return s.lie[at](value, *more) if at in s.lie else value

    def fresh(s, size=32):
        if s.corrupt or s.keeps("unseen bytes"):
            return super().fresh(size)
        s.calls += 1                                            # a count beside bytes that all know
        return flow(size, "known", s.name, s.calls)

    def end(s, j, rule=None):
        """Ends the chain with j, its stores and the pools that name it."""
        c = s.chains.get(j)
        if c and (rule is None or s.keeps(rule)):
            c.dead = True
            del s.chains[j]
            s.pools = {a: p for a, p in s.pools.items() if c.sid not in p.sids}
