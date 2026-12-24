"""Attacks on balance. A win is an accepted close whose extracted values do not sum to the public balance."""
from fractions import Fraction

import numpy as np
from flint import fmpz_mat

from attacks_on_hiding import proof_of, setup, solve
from core import H, absorb, gauss, ints, mul, seed
from party import Party, balance, others, ranked, roster, session, sums
from scheme import EARLY, Scheme
from sets import TIES

GAIN = 2 ** 62
TRIES = []  # the number of hashes that each successful search took


def mint(p, close):
    return p.ver(close) and sums(EARLY[proof] for proof in close['early']) != close['V']


# ---- honest keys

def nobody(p, r):
    return mint(p, dict(R=[], V=GAIN + r, msg='m', tags=[], early=[], parts=[], edges={}))


def alone(p, r):
    lax = Scheme(p.name, {'k'})
    return mint(p, session(lax, roster(lax, 1, r), GAIN, 'm').close)


def surplus(p, r):
    ps, V, _, _ = setup(p, 3, r)
    close = session(p, ps, V + GAIN, 'm').close
    close['parts'][2]['Z'].append(p.F(GAIN))
    return mint(p, close)


def sums_after_x(p, r):
    ps, V, R, _ = setup(p, 2, r)
    s = session(p, ps, V + GAIN, 'm')
    _, U, Y = s.close['edges'][0, 1]
    x = p.x(p.edge_string(R, p.label(R, V + GAIN), 0, 1, s.posts[0][1][0], s.posts[1][0][0], None, U, V + GAIN, None))
    s.close['edges'][0, 1] = [None, U - x * GAIN, Y]
    return mint(p, s.close)


# ---- digits

class Inflated(Party):
    """Adds GAIN to Z, and sends the traces T_b that make the verifier's trace check hold, if there is one."""

    def shown(self, gamma):
        return self.p.F(self.v + GAIN)

    def mask_traces(self, T, h, totals):
        return T if 'trace check' in self.p.off else [self.p.F.trace(y) - total for y, total in zip(h, totals)]


def inflated(p, r):
    ps, V, _, _ = setup(p, 4, r)
    return mint(p, session(p, [Inflated(p, *ps[0].args)] + ps[1:], V + GAIN, 'm').close)


def targets_after_gamma(p, r, k=4):
    """The values Z and Y are changed after the coefficients gamma are known, so that every sum of gamma U stays."""
    ps, V, R, _ = setup(p, k, r)
    close = session(p, ps, V + GAIN, 'm').close
    F, edges = p.F, sorted(close['edges'])

    def first_digits(c):
        return [h.a for st in p.statements(c)[1] for h in st.U[-2:]]

    def moved(change):
        """change[0] is added to Z_0, and the rest to the digits of the values Y."""
        c = dict(close, edges={e: close['edges'][e][:2] + [close['edges'][e][2] + a + b * F.theta]
                               for e, a, b in zip(edges, change[1::2], change[2::2])})
        c['parts'] = [dict(close['parts'][0], Z=[close['parts'][0]['Z'][0] + change[0]])] + close['parts'][1:]
        return c

    n, base = 1 + 2 * len(edges), first_digits(close)
    effect = [[x - y for x, y in zip(first_digits(moved([int(t == u) for u in range(n)])), base)] for t in range(n)]
    change = [GAIN] + [0] * (n - 1)
    for row in solve(F, [[effect[t][e] for t in range(1, n)] + [-GAIN * effect[0][e]] for e in range(2 * k)]):
        pivot = next(t for t, x in enumerate(row) if x)
        if pivot < n - 1:
            change[1 + pivot] = row[-1]
    return mint(p, moved(change))


# ---- hidden assets

def swapped(p, r, kind):
    """One party holds asset 1 and closes as if it held asset 9."""
    ps = ranked([kind(p, r, 1000 + r, 'note', 1)] + roster(p, p.K - 1, r))
    V = sums((a.v, 9 if isinstance(a, kind) else a.asset) for a in ps)
    return ps, session(p, ps, V, 'm').close


class OtherFraction(Party):
    def shown(self, gamma):
        return self.v / (gamma - 9)


class OtherRow(Party):
    def row_asset(self):
        return 9


def other_fraction(p, r):
    return mint(p, swapped(p, r, OtherFraction)[1])


def other_row(p, r):
    return mint(p, swapped(p, r, OtherRow)[1])


def offset_after_c(p, r):
    ps, close = swapped(p, r, OtherFraction)
    i = next(i for i, a in enumerate(ps) if isinstance(a, OtherFraction))
    gamma, c = p.gamma(close['R'], close['V']), p.F.phi(proof_of(p, close, i)[1][0])
    close['parts'][i]['sent'][0] += c * (ps[i].shown(gamma) * (gamma - 1) - ps[i].v)
    return mint(p, close)


def cancelling(p, gamma, indices):
    """Short integers x, not all 0, with sum x_a / (gamma - a) = 0."""
    c, n = [int((gamma - indices[0]) / (gamma - a)) for a in indices], len(indices)
    basis = [[p.F.N] + [0] * (n - 1)] + [[-c[t]] + [int(t == u) for u in range(1, n)] for t in range(1, n)]
    return [int(x) for x in fmpz_mat(basis).lll().table()[0]]


def balance_after_gamma(p, r):
    ps, V, R, _ = setup(p, p.K, r)
    V = V + list(zip((11, 12, 13), cancelling(p, p.gamma(R, V), (11, 12, 13))))
    return mint(p, session(p, ps, V, 'm').close)


def values_after_gamma(p, r):
    indices = list(range(1, p.K + 1))
    values = cancelling(p, p.gamma([a.adv for a in roster(p, p.K, r)], []), indices)
    return mint(p, session(p, ranked(Party(p, r, v, 'note', a) for v, a in zip(values, indices)), [], 'm').close)


# ---- a zero key. The rows (D - 1) b with b binary have the words phi(b), and the row 0 has the word 0.

class Near:
    """Nearest-plane rounding in gR."""

    def __init__(self, p):
        self.p, self.basis = p, p.F.times_g(np.eye(p.d, dtype=np.int64))
        self.Q, self.R = np.linalg.qr(self.basis.T.astype(float))
        self.limbs = np.stack([p.F.rep(p.F(2 ** (16 * j))) for j in range(9)])

    def __call__(self, words, centre):
        x = ints([[int(y) >> 16 * j & 65535 for j in range(9)] for y in words]) @ self.limbs
        t = ((x - centre) @ self.Q).T.copy()
        k = np.zeros_like(t)
        for i in range(self.p.d - 1, -1, -1):
            k[i] = np.round(t[i] / self.R[i, i])
            t[:i] -= self.R[:i, i, None] * k[i]
        return x - np.round(k.T @ self.basis).astype(np.int64)

    def search(self, f):
        """The first t such that the word f(t) has a binary lift, and that lift."""
        for t in range(0, 2 ** 21 if self.p.d == 128 else 2 ** 18, 1024):
            b = self([f(u) for u in range(t, t + 1024)], .5)
            hits = np.flatnonzero(((b == 0) | (b == 1)).all(1))
            if len(hits):
                TRIES.append(t + int(hits[0]) + 1)
                return self.p.F(t + int(hits[0])), b[hits[0]]


def blank(p, count):
    return np.zeros((count, p.d), np.int64)


class Zero:
    def __init__(self, p, r, v, rows=None):
        self.sd = next(sd for sd in (H(r, i, n=24) for i in range(99)) if p.generator(sd)[1] < p.F.N)
        cw, w = p.commit(self.sd, v, None)
        self.p, self.v, self.w = p, v, p.F.decode(w)
        self.adv = [blank(p, p.M), blank(p, rows or len(p.t2)), [p.F(v), self.w], cw, H('any')]

    @property
    def id(self):
        return self.p.identifier(self.adv)


def zeros(p, k, r):
    ps = ranked(Zero(p, [r, i], i + 1) for i in range(k))
    return ps, [a.adv for a in ps], sum(a.v for a in ps) + GAIN


def zero_close(p, ps, V, parts, edges, shift=None):
    """Proofs with z_1 = 0, W = 0 and eta = 0. The message is varied until every z_0 is short enough.
    shift is a word claimed for the last row of rank 1, and reached by long hints."""
    R, near = [a.adv for a in ps], Near(p)
    tags = [p.tag(a.adv, a.v, a.w, None) for a in ps]
    parts = [dict(dict(late=blank(p, 0), ties=[], Z=[], sent=[], nonce=''), **y) for y in parts]
    close = dict(R=R, V=V, tags=tags, parts=parts, edges=edges,
                 early=[p.early(a.adv, t, a.sd, a.v) for a, t in zip(ps, tags)])
    for close['msg'] in range(40):
        ctx, statements = p.statements(close)
        for i, st in enumerate(statements):
            c = p.challenge(p.prefix(ctx, st), 0 * st.u, [0] * len(st.L), None)
            z0, z1, m = near([c], 0)[0], blank(p, p.n), p.columns(st.types)[1]
            h = -m * mul(st.u > 0, z0)
            if shift and i == 1:
                seed(close['msg'])
                h[-1] += m[-1] * (p.F.rep(-c * shift) + p.F.times_g(gauss(p.d, Fraction(10 ** 6))))
            k, t, _ = p.estimate(st, z0, z1)
            parts[i]['proof'] = z0, z1, h - m * k - t
        if p.ver(close):
            break
    return mint(p, close)


def pair(p, ps, V, claim, nu=(0, 0), rows=None, U=None, long_hints=False):
    """A two-party close in which rank 0 claims the word claim for its value."""
    R, rows = [a.adv for a in ps], rows or [blank(p, 1), blank(p, 1)]
    U = p.F(sum(nu)) if U is None else U
    x = p.x(p.edge_string(R, p.label(R, V), 0, 1, *rows, None, U, V, None))
    return zero_close(p, ps, V, [dict(rows=[u]) for u in rows], {(0, 1): [None, U, nu[0] + x * claim]},
                      long_hints and x * GAIN)


def x_of_sum(p, R, V, ui, uj, P):
    """The challenge of the edge (0, 1) as a function of Upsilon."""
    state = absorb('x', *p.edge_string(R, p.label(R, V), 0, 1, ui, uj, P, None, V, None)[:-1])
    return lambda U: p.F.words(absorb([P, U], state=state), 1)[0]


def with_and_without(p, attack):
    """Runs the last step of an attack with the rule off, and then with every rule on."""
    forms = p.off & {'ties at 3'}
    out = []
    for p.off in p.off, forms:
        out.append(attack())
    return out


def wrap(p, r):
    ps, R, V = zeros(p, 2, r)
    return pair(p, ps, V, ps[0].v, long_hints=True)


def empty(p, r):
    """Rank 0 has no rows on its first edge and four on its second."""
    ps, R, V = zeros(p, 3, r)
    P, zero = p.F(-GAIN), p.F(0)
    x = x_of_sum(p, R, V, blank(p, 0), blank(p, 2), P)
    found = Near(p).search(lambda U: U + P * x(U))
    if found is None:
        return False, False
    U, b = found
    parts = [dict(rows=[blank(p, 2), blank(p, 2)], Z=[p.F(a.v)]) for a in ps]
    parts[0]['rows'] = [blank(p, 0), blank(p, 4)]
    parts[0]['rows'][1][1] = (p.types['pad'].D - 1) * b
    edges = {(0, 1): [P, U, U + P * x(U)], (0, 2): [zero] * 3, (1, 2): [zero] * 3}
    return with_and_without(p, lambda: zero_close(p, ps, V, parts, edges))


def row_after_x(p, r):
    ps, R, V = zeros(p, 2, r)
    x = x_of_sum(p, R, V, blank(p, 1), blank(p, 1), None)
    found = Near(p).search(lambda U: U + GAIN * x(U))
    if found is None:
        return False, False
    U, b = found
    return with_and_without(p, lambda: pair(p, ps, V, ps[0].v, (U + GAIN * x(U), 0),
                                            [(p.types['pad'].D - 1) * b[None], blank(p, 1)], U))


def trusted_digest(p, r):
    """With ties at k = 3, the digests are made up, and a list row of rank 0 is chosen after x."""
    ps, R, V = zeros(p, 3, r)
    P, zero, dg, lab = p.F(-GAIN), p.F(0), H('made up'), p.label(R, V)
    x = x_of_sum(p, R, V, dg, dg, P)
    found = Near(p).search(lambda U: U + P * x(U))
    if found is None:
        return False, False
    U, b = found
    parts = [dict(rows=[blank(p, 4 + TIES)], Z=[p.F(a.v)], ties=[zero] * TIES, digest=dg) for a in ps]
    u, ties = parts[0]['rows'][0], []
    u[1] = (p.types['list'].D - 1) * b
    for t in range(TIES):
        ties.append(p.tie_forms(R[0], lab, 3, 0, u, ties)[t][1] * p.F.phi(b))
    parts[0]['ties'] = ties
    edges = {(0, 1): [P, U, U + P * x(U)], (0, 2): [zero] * 3, (1, 2): [zero] * 3}
    return with_and_without(p, lambda: zero_close(p, ps, V, parts, edges))


def overclaim(p, a, b, nu=0, row=None):
    """a claims GAIN more than it holds."""
    ps = ranked([a, b])
    turn = slice(None, None, 1 if ps[0] is a else -1)
    return pair(p, ps, a.v + b.v + GAIN, ps[0].adv[2][0], (nu, 0)[turn],
                [blank(p, 1) if row is None else row, blank(p, 1)][turn])


def short_advert(p, r):
    a, b = Zero(p, r, 1, rows=1), Zero(p, [r, 1], 2)
    needed = lambda t: a.w - t - GAIN * p.x0(a.adv[:2] + [[1 + GAIN, t]] + a.adv[3:])
    found = Near(p).search(needed)
    if found is None:
        return False, False
    a.adv[2] = [p.F(1 + GAIN), found[0]]
    return with_and_without(p, lambda: overclaim(p, a, b, needed(found[0]), (p.types['pad'].D - 1) * found[1][None]))


def offsets_after_x0(p, r):
    a = Zero(p, r, 1)
    a.adv[2][0] += GAIN
    a.adv[2][1] = a.w - GAIN * p.x0(a.adv)
    return overclaim(p, a, Zero(p, [r, 1], 2))


def string_after_x0(p, r):
    """The second part of the generator is a projection, which stands for unlimited time."""
    a = Zero(p, r, 1)
    a.adv[2][0] += GAIN
    a.w += GAIN * p.x0(a.adv)
    a.sd = int(a.w).to_bytes(24, 'little')
    a.adv[3] = p.commit(a.sd, 1, None)[0]
    return overclaim(p, a, Zero(p, [r, 1], 2))
