#!/usr/bin/env python3
"""One forgery for each check of the verifier and of the ideal early proof, and one bad request for each refusal of a party. Each line says
whether it is accepted once the check is cut from the source, and whether it is accepted by the code as it is."""
import copy
import inspect
import textwrap
from bisect import bisect_right
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

import coder
import proof
from attacks_on_balance import GAIN, Inflated, Near, blank, mint, zeros
from attacks_on_hiding import setup
from core import H
from party import Party, balance, ranked, roster, session
from scheme import Scheme
from sets import LISTED, TIES


def edited(owner, method, old, new):
    """The method with one passage of its source replaced."""
    f = getattr(owner, method)
    source = textwrap.dedent(inspect.getsource(f))
    assert source.count(old) == 1, (method, old)
    names = {}
    exec(source.replace(old, new), f.__globals__, names)
    return names[method]


class Cut:
    """While active, the owner's method is the edited one."""

    def __init__(self, owner, method, old, new):
        self.args, self.kept, self.new = (owner, method), getattr(owner, method), edited(owner, method, old, new)

    def __enter__(self):
        setattr(*self.args, self.new)

    def __exit__(self, *_):
        setattr(*self.args, self.kept)


class Willing(Party):
    def refuses(self, R, pks):
        return False


def any_balance(p, parties, V):
    """A close by parties that answer any balance."""
    p.valid_balance = lambda V, gamma: True
    close = session(p, parties, V, 'm').close
    del p.valid_balance
    return close


# ---- closes by real parties. A win is an imbalance where the check guards balance, and acceptance otherwise.

def wrong_sum(p):
    ps, V, _, _ = setup(p, 3, 0)
    return mint(p, session(p, ps, V + GAIN, 'm').close)


def inflated(k):
    def forge(p):
        ps, V, _, _ = setup(p, k, 0)
        return mint(p, session(p, [Inflated(p, *ps[0].args)] + ps[1:], V + GAIN, 'm').close)
    return forge


class OtherValue(Inflated):
    """The row for v holds GAIN more than cw."""

    def make(self):
        super().make()
        self.adv[2][0] += GAIN
        self.id = self.p.identifier(self.adv)
        self.tag = self.p.tag(self.adv, self.v, self.p.F.decode(self.p.generator(self.sd)[1]), None)


def other_value(p):
    ps = ranked([OtherValue(p, 0, 5, 'note')] + roster(p, 1, 0))
    return mint(p, session(p, ps, balance(ps) + GAIN, 'm').close)


class OtherPad(Party):
    """Ranks 0 and 1 send each other pads that are GAIN too small."""

    def flow(self, R, pks, V):
        f = super().flow(R, pks, V)
        if f.i < 2:
            j = 1 - f.i
            f.posts[j], f.functions[j] = self.p.post(f.mode, pks[j], 'coins', f.lab, f.i, j, f.posts[j][0],
                                                     [f.words[j][0] - GAIN, f.words[j][1]])
        return f


def other_pad(k):
    def forge(p):
        ps = [OtherPad(p, *a.args) for a in roster(p, k, 0)]
        return mint(p, session(p, ps, balance(ps) + GAIN, 'm').close)
    return forge


def wrapped_balance(p):
    ps, V, _, _ = setup(p, 2, 0)
    return mint(p, any_balance(p, ps, V + p.F.p))


def listed(change):
    def forge(p):
        ps, V, _, _ = setup(p, 2, 0)
        return p.ver(any_balance(p, ps, change(p, V)))
    return forge


def fraction(p):
    """An amount whose fractional part, which no hash reads, is chosen after gamma."""
    for r in range(40):
        ps, n = roster(p, 3, r), 2 ** 60
        close = session(p, ps, [(7, n)], 'm').close
        gamma = p.gamma(close['R'], close['V'])
        a = int(gamma - 7)
        x = int(p.balance(balance(ps), gamma) * a * a)
        amount = Fraction(x - (x - a * n) // p.F.p * p.F.p, a)
        if int(amount) == n:
            return mint(p, dict(close, V=[(7, amount)]))


def wide_value(label):
    """A value out of range, with an early proof that was never made, or that belongs to the partner."""
    class Wide(Party):
        def early(self, notes=None):
            return H('early', self.id, self.tag, notes)

    def forge(p):
        ps = ranked([Wide(p, 0, GAIN, 'note')] + roster(p, 1, 0))
        close = session(p, ps, balance(ps), 'm').close
        if label:
            close['early'] = [a.early() for a in ps if not isinstance(a, Wide)] * 2
        return p.ver(close)
    return forge


def witness(*parties):
    """A close in which an early proof is asked for with a witness outside its relation. Each party is a passage
    of Adv, its replacement, a value, an index, and the value and index that the early proof is given, if they differ."""
    def forge(p):
        ps = []
        for n, (old, new, v, asset, *shown) in enumerate(parties):
            class Other(Party):
                make = edited(Party, 'make', old, new)

                def early(self, notes=None, shown=shown or (v, asset)):
                    return self.p.early(self.adv, self.tag, self.sd, *shown, notes)
            ps.append(Other(p, n, v, 'note', asset))
        ps = ranked(ps + roster(p, 2 - len(ps), 0))
        try:
            return p.ver(session(p, ps, balance(ps), 'm').close)
        except AssertionError:
            return False
    return forge


def reversed_roster(p):
    ps = [Willing(p, *a.args) for a in roster(p, 2, 0)[::-1]]
    return p.ver(session(p, ps, balance(ps), 'm').close)


def oversized(p):
    ps = [Willing(p, *a.args) for a in roster(p, p.K + 1, 0)]
    return p.ver(session(p, ps, balance(ps), 'm').close)


def zero_challenge(p):
    """With x = 0 the value of a party is not defined."""
    close = honest(p, 2, stub=True)
    p.x = lambda X: p.F(0)
    return p.statements(close) is not None


def honest(p, k, stub=False):
    p.off ^= {'stub'} if stub else set()
    ps = roster(p, k, 0)
    close = session(p, ps, balance(ps), 'm').close
    p.off -= {'stub'}
    return close


def second_digits(p):
    """The second digits of two values Z are moved in opposite directions."""
    close = honest(p, 4)
    for i, sign in (0, 1), (1, -1):
        close['parts'][i]['Z'] = [close['parts'][i]['Z'][0] + sign * p.F.theta]
    return p.ver(close)


def recoded(change):
    """Another string for the proof of rank 0."""
    def forge(p):
        close = honest(p, 2)
        st, part = p.statements(close)[1][0], close['parts'][0]
        part['proof'] = change(p, st, part['proof'])
        return p.ver(close)
    return forge


def code_with(old, new):
    def change(p, st, code):
        other = edited(coder.Coder, 'put', old, new)(p.coder, st, p.decode(st, code))
        return other + bytes(len(code) - len(other))
    return change


def low_state(p, st, code):
    """One more byte is moved out of the state before the last symbol is coded."""
    at, t = p.n * p.d, p.coder.z0
    x = int.from_bytes(code[at:at + 4], 'big')
    j = bisect_right(t.start, x & 65535) - 1
    y, byte = divmod(t.freq[j] * (x >> 16) + (x & 65535) - t.start[j], 256)
    x = (y // t.freq[j] << 16) + y % t.freq[j] + t.start[j]
    return code[:at] + x.to_bytes(4, 'big') + bytes([byte]) + code[at + 4:-1]


def overfull(p):
    radices = [p.F.N]
    return coder.unpack(p.F.N.to_bytes(coder.packed_length(radices), 'little'), radices)[0] is not None


# ---- one honest proof, against a changed statement or with a changed hint

def proved(p):
    close = honest(p, 2)
    ctx, statements = p.statements(close)
    return ctx, statements[0], p.decode(statements[0], close['parts'][0]['proof'])


def restated(st, **change):
    x = dict(dict(types=st.types, a=st.a, u=st.u, L=st.L, U=st.U, data=st.string[0]), **change)
    return proof.Statement(**x)


def other_label(p):
    _, st, z = proved(p)
    return p.verify('other', st, z)


def other_data(p):
    ctx, st, z = proved(p)
    return p.verify(ctx, restated(st, data='other'), z)


def other_row(p):
    """A row is changed by one unit, and the hints keep h as it was."""
    ctx, st, (z0, z1, hint) = proved(p)
    m, (k, t, _) = p.columns(st.types)[1], p.estimate(st, z0, z1)
    for at in range(p.d):
        u = st.u.copy()
        u[0, at] ^= 1
        new = restated(st, u=u)
        k2, t2, _ = p.estimate(new, z0, z1)
        if p.verify(ctx, new, (z0, z1, hint + m * (k - k2) + t - t2)):
            return True
    return False


def other_system(p):
    """A false system L mu = U, chosen after c so that L zeta - c U stays."""
    ctx, st, z = proved(p)
    c, _, zeta = p.read(st, z)
    return p.verify(ctx, restated(st, L=[st.L[0] + [(p.M, 1)]] + st.L[1:], U=[st.U[0] + zeta[p.M] / c] + st.U[1:]), z)


def other_hint(p):
    ctx, st, (z0, z1, hint) = proved(p)
    for at in range(p.d):
        other = hint.copy()
        other[0, at] -= np.sign(hint[0, at])
        if other[0, at] != hint[0, at] and p.verify(ctx, st, (z0, z1, other)):
            return True
    return False


# ---- a zero key, whose rows are 0 and have the word 0. The prover is free to choose z_1 and the hints.

def zero_close(p, k, twice=False, tie=0):
    ps, R, V = zeros(p, k, 0)
    if twice:
        ps = ps[:1] * 2
    mode, zero = p.mode(k), p.F(0)
    rows = [blank(p, len(p.layout(mode, 0)))] if mode.ties else [blank(p, 2 - mode.pair)] * (k - 1)
    close = dict(R=[a.adv for a in ps], msg='m', V=sum(a.v for a in ps), tags=[p.tag(a.adv, a.v, a.w, None) for a in ps],
                 parts=[dict(rows=rows, late=blank(p, 0), ties=[zero + tie] * TIES * mode.ties, sent=[], nonce='',
                             Z=[p.F(a.v)] * (not mode.pair)) for a in ps],
                 edges={(i, j): [zero] * 3 for i in range(k) for j in range(i + 1, k)})
    close['early'] = [p.early(a.adv, t, a.sd, a.v) for a, t in zip(ps, close['tags'])]
    if mode.pair:
        R, V = close['R'], close['V']
        x = p.x(p.edge_string(R, p.label(R, V), 0, 1, *[rows[0]] * 2, None, zero, V, None))
        close['edges'][0, 1] = [None, zero, x * ps[0].v]
    return close


def zero_proof(p, ctx, st, z1=None, hint=None, lift=None):
    """lift(near, c) chooses z_0 in the class of c."""
    z1, hint = blank(p, p.n) if z1 is None else z1, 0 * st.u if hint is None else hint
    _, m, word = p.columns(st.types)
    k, t, _ = p.estimate(st, np.zeros(p.d, np.int64), z1)
    high, W = np.divmod(t + hint, m)
    c = p.challenge(p.prefix(ctx, st), W, proof.apply(st.L, p.read_words(k + high, word)), None)
    near = Near(p)
    return lift(near, c) if lift else near([c], 0)[0], z1, hint


def zero(k=2, twice=False, tie=0, **choice):
    """Rank 0 makes the given choices, each a function of the scheme and the statement."""
    def forge(p):
        close = zero_close(p, k, twice, tie)
        for close['msg'] in range(40):
            ctx, statements = p.statements(close)
            for i, st in enumerate(statements):
                close['parts'][i]['proof'] = zero_proof(p, ctx, st, **{
                    name: f(p, st) for name, f in choice.items() if i == 0})
            if p.ver(close):
                return True
        return False
    return forge


def long_z0(p, st):
    def lift(near, c):
        z0, i = near([c], 0)[0], 0
        while z0 @ z0 <= p.tau2:
            z0, i = z0 + near.basis[i % p.d], i + 7
        return z0
    return lift


def huge_z0(p, st):
    """An entry 2^32, whose square is 0 in 64 bits."""
    def lift(near, c):
        for i in range(p.d):
            e = np.eye(p.d, dtype=np.int64)[i] << 32
            z0 = near([c - p.F.phi(e)], 0)[0]
            if z0[i] == 0:
                return z0 + e
    return lift


def long_z1(p, st):
    return blank(p, p.n) + int(2 * float(p.B2 * p.sz2 / (p.n * p.d)) ** .5)


def huge_z1(p, st):
    z1 = blank(p, p.n)
    z1[0, 0] = 1 << 32
    return z1


def hints(kind, size):
    def choose(p, st):
        hint = 0 * st.u
        hint[st.types.index(kind)] = size(p.types[kind])
        return hint
    return choose


def huge_hint(p, st):
    """The product of the hint and D is 0 in 64 bits."""
    hint, D = 0 * st.u, p.types['pad'].D
    hint[-1, 0] = (1 << 64) // (D & -D)
    return hint


def unreduced_row(value):
    """An entry D or -D in a row of the key."""
    def forge(p):
        ctx, statements = p.statements(zero_close(p, 2))
        u = statements[0].u.copy()
        u[0, 0] = value * p.types['key'].D
        st = restated(statements[0], u=u)
        return any(p.verify(label, st, zero_proof(p, label, st)) for label in range(40))
    return forge


def missing_hints(p):
    """One row of hints, which NumPy would repeat for every row."""
    ctx, (st, _) = p.statements(zero_close(p, 2))
    proofs = ((label, zero_proof(p, label, st)) for label in range(40))
    return any(p.verify(label, st, (z0, z1, hint[:1])) for label, (z0, z1, hint) in proofs)


# ---- shapes

def shape(k, change):
    def forge(p):
        close = copy.deepcopy(honest(p, k, stub=True))
        change(p, close, close['R'][0], close['parts'][0])
        close['R'].sort(key=p.identifier)
        return p.shapes(close)
    return forge


def put(x, at, value):
    x[at] = value


# ---- requests that a party must refuse

def request(k, change):
    def forge(p):
        ps, _, R, pks = setup(p, k, 0)
        R = copy.deepcopy(R)
        change(p, R, pks)
        order = sorted(range(len(R)), key=lambda i: p.identifier(R[i]))
        return not ps[0].refuses([R[i] for i in order], [pks[i] for i in order])
    return forge


def same_key(p, R, pks):
    pks[1], R[1][4] = pks[0], R[0][4]


def answer(change):
    def forge(p):
        p.off = {'stub'}
        ps, V, R, pks = setup(p, 2, 0)
        post = ps[1].posts(R, pks, V)[0]
        V, post = change(p, ps[1], R, pks, V, post)
        return ps[0].resp(R, pks, V, 'm', {1: post}) is not None
    return forge


def unreduced_post(p, partner, R, pks, V, post):
    u = post[0].copy()
    u[0, 0] += p.types['pad'].D
    return V, p.post(p.mode(2), pks[0], 'coins', p.label(R, V), 1, 0, u, [p.F(0)])[0]


half = lambda t: t.m // 2
P, S, C = proof.ProofSystem, Scheme, coder.Coder
# description, set, forgery, and the cut: class, method, old text, new text
CHECKS = [
    ('one hint for each row', '2', missing_hints, P, 'in_range', ' or hint.shape != st.u.shape', ''),
    ('rows not negative', '2', unreduced_row(-1), P, 'in_range', ' or (st.u < 0).any()', ''),
    ('rows below D', '2', unreduced_row(1), P, 'in_range', ' or (st.u >= D).any()', ''),
    ('range of z_0', '2', zero(lift=huge_z0), P, 'in_range', 'top(z0) ** 2 <= self.tau2 and ', ''),
    ('range of z_1', '2', zero(z1=huge_z1), P, 'in_range', ' and top(z1) ** 2 <= self.B2 * self.sz2', ''),
    ('range of the hints', '2', zero(hint=huge_hint), P, 'in_range', '2 * top(h) <= k', 'True'),
    ('norm of z_0', '2', zero(lift=long_z0), P, 'norms', 'int(z0 @ z0) <= self.tau2 and ', ''),
    ('norm of z_1', '2', zero(z1=long_z1), P, 'norms', 'int((z1 * z1).sum()) / self.sz2', '0'),
    ('norm on the key', '2', zero(hint=hints('key', lambda t: 4)), P, 'norms', 'total += size', 'total += 0 * size'),
    *[('norm on a %s row' % y, s, zero(k, hint=hints(y, half)), P, 'norms', 'elif size', 'elif y != %r and size' % y)
      for y, s, k in (('word', '2', 2), ('pad', '2', 2), ('plain', '5', 2), ('list', '8', 4))],
    ('the challenge is compared', '3', inflated(3), P, 'verify', 'return c == ', 'return 1 or c == '),
    ('c reads L zeta - c U', '3', inflated(3), P, 'challenge', '(W, values, ', '(W, '),
    ('c reads W', '2', other_hint, P, 'challenge', '(W, values, ', '(values, '),
    ('c reads the label', '2', other_label, P, 'prefix', 'label, st.string', 'st.string'),
    ('c reads the advert, lab, k and i', '2', other_data, P, 'prefix', 'st.string', 'st.string[1:]'),
    ('c reads the rows', '2', other_row, P, 'prefix', 'st.string', 'st.string[:2], st.string[3:]'),
    ('c reads L and U', '2', other_system, P, 'prefix', 'st.string', 'st.string[:3]'),
    ('relation for the tag', '2', other_value, S, 'statement', 'traces, data = [], ', 'L, U, traces, data = [], [], [], '),
    ('relation for Y, k = 2', '2', inflated(2), S, 'statement', 'elif mode.pair and not mode.assets:', 'elif False:'),
    ('relations for Y', '3', other_pad(3), S, 'statement', 'enumerate(xs)]\n        U += Ys', '[]]'),
    ('relation for Z', '3', inflated(3), S, 'statement', 'if not mode.assets:', 'if False:'),
    ('relations of the ties', '8', zero(4, tie=1), S, 'statement', 'if mode.ties:', 'if False:'),
    ('digits: relations for Y', '16', other_pad(4), S, 'statement', 'enumerate(zip(xs, Ys))', '[]'),
    ('digits: relation for Z', '16', inflated(4), S, 'statement', 'traces.append(', 'list('),
    ('length of a proof', '2', recoded(lambda p, st, x: x + b'\0'), S, 'decode', "'padding' in self.off", 'True'),
    ('padding is zero', '2', recoded(lambda p, st, x: x[:-1] + b'\1'), C, 'get', ' and not any(data[at:])', ''),
    ('last state of the code', '2', recoded(code_with('x, out = LOW,', 'x, out = LOW + 1,')), C, 'get',
     'x == LOW and ', ''),
    ('first state of the code', '2', recoded(low_state), C, 'get', ' or x < LOW', ''),
    ('words are reduced', '2', overfull, coder, 'unpack', 'x or len(data) < n', 'len(data) < n'),
    ('early proofs exist', '2', wide_value(False), S, 'ver', ' or proof not in EARLY', ''),
    ('early proofs have their label', '2', wide_value(True), S, 'ver',
     "proof != H('early', self.identifier(R[i]), c['tags'][i], notes and notes[i]) or ", ''),
    ('early proof: length of the seed', '2', witness(('n=24', 'n=128', 5, None)), S, 'early', ' and len(sd) == 24', ''),
    ('early proof: the seed is a string', '2', witness(("H('prf', sk, 'sd', i, n=24)", '[i << 999] * 24', 5, None)),
     S, 'early', 'isinstance(sd, bytes) and ', ''),
    ('early proof: cw', '2', witness(('(self.sd, v, ', '(self.sd, v + 1, ', 5, None)), S, 'early',
     'cw == adv[3] and ', ''),
    ('early proof: w is a word', '2', witness(('< p.F.N', '>= p.F.N', 5, None)), S, 'early', 'w < self.F.N and ', ''),
    ('early proof: the tag', '2', witness(('(self.sd, v, ', '(self.sd, v + 1, ', 5, None, 6, None)), S, 'early',
     ' and tag == self.tag(adv, v, self.F.decode(w), asset)', ''),
    *[('early proof: %s end of the value' % end, '2', witness(('n=24', 'n=24', v, None)), S, 'early', old, '')
      for end, v, old in (('lower', -GAIN, '-2 ** 51 <= '), ('upper', GAIN, ' < 2 ** 51'))],
    *[('early proof: %s end of the index' % end, '2 assets', witness(*(('n=24', 'n=24', v, a) for v in (5, -5))), S,
       'early', old, '') for end, a, old in (('lower', -1, '0 <= '), ('upper', 2 ** 32, ' < 2 ** 32'))],
    ('early proof: no index without assets', '2', witness(('v, asset)\n    w', 'v, 2)\n    w', 5, None, 5, 2)), S, 'early',
     'asset is None', 'True'),
    ('identifiers in order', '2', reversed_roster, S, 'shapes', 'sorted(set(ids))', 'ids'),
    ('identifiers distinct', '2', zero(twice=True), S, 'shapes', 'sorted(set(ids))', 'sorted(ids)'),
    ('k at most K', '2', oversized, S, 'shapes', '2 <= k <= self.K', '2 <= k'),
    ('V is an integer', '2', lambda p: p.valid_balance(Fraction(1, 2), None), S, 'valid_balance',
     'isinstance(V, int) and ', ''),
    ('range of V', '2', wrapped_balance, S, 'valid_balance', 'abs(V) < 2 ** 63', 'True'),
    ('the final sum', '3', wrong_sum, S, 'ver', 'else k == 2', 'else True'),
    ('assets: entries are integers', '5 assets', fraction, S, 'valid_balance', 'isinstance(y, int)', 'True'),
    ('assets: indices distinct', '2 assets', listed(lambda p, V: V + [(V[-1][0], 0)]), S, 'valid_balance',
     'sorted(set(indices))', 'sorted(indices)'),
    ('assets: indices in order', '2 assets', listed(lambda p, V: [(9, 0)] + V), S, 'valid_balance',
     'sorted(set(indices))', 'indices'),
    ('assets: length of V', '2 assets', listed(lambda p, V: V + [(9 + a, 0) for a in range(LISTED)]), S,
     'valid_balance', ' and len(V) <= LISTED', ''),
    ('assets: range of an index', '2 assets', listed(lambda p, V: V + [(2 ** 32, 0)]), S, 'valid_balance',
     '0 <= a < 2 ** 32 and ', ''),
    ('assets: range of an amount', '2 assets', listed(lambda p, V: V + [(9, p.F.p)]), S, 'valid_balance',
     ' and abs(x) < 2 ** 63', ''),
    ('assets: gamma is no index', '2 assets', lambda p: p.valid_balance([], p.F(5)), S, 'valid_balance',
     ' and int(gamma) >= 2 ** 32', ''),
    ('assets: x is not 0', '2 assets', zero_challenge, S, 'statements', 'x[i, j] == 0', 'False'),
    ('digits: Z lies in the prime field', '16', second_digits, S, 'are_words', 'w.b == 0 or ', 'True or '),
    ('shape: fields of an advert', '2', shape(2, lambda p, c, a, y: a.append(b'')), S, 'canonical',
     'len(adv) == 5 and ', ''),
    ('shape: rows of the key', '2', shape(2, lambda p, c, a, y: put(a, 0, a[0][1:])), S, 'canonical',
     "self.grid(adv[0], ['key'] * self.M) and ", ''),
    ('shape: rows of t_2', '2', shape(2, lambda p, c, a, y: put(a, 1, a[1][1:])), S, 'canonical',
     'self.grid(adv[1], self.t2) and ', ''),
    ('shape: offsets', '2', shape(2, lambda p, c, a, y: a[2].pop()), S, 'canonical',
     'self.are_words(adv[2], [self.F.N] * self.chosen)', 'True'),
    ('shape: cw and H(pk) are strings', '2', shape(2, lambda p, c, a, y: put(a, 4, [7 << 999] * 32)), S, 'canonical',
     'isinstance(y, bytes)', 'True'),
    ('shape: length of cw', '2', shape(2, lambda p, c, a, y: put(a, 3, a[3][1:])), S, 'canonical',
     'len(adv[3]) == self.cw_bytes and ', ''),
    ('shape: length of H(pk)', '2', shape(2, lambda p, c, a, y: put(a, 4, a[4][1:])), S, 'canonical',
     ' and len(adv[4]) == 32', ''),
    ('shape: entries are integers', '2', shape(2, lambda p, c, a, y: put(a, 0, a[0] + .25)), S, 'grid',
     ' and u.dtype == np.int64', ''),
    ('shape: entries not negative', '2', shape(2, lambda p, c, a, y: put(a[0], (0, 0), -1)), S, 'grid',
     '(u >= 0).all() and ', ''),
    ('shape: entries below D', '2', shape(2, lambda p, c, a, y: put(a[0], (0, 0), p.types['key'].D)), S, 'grid',
     '(u < self.columns(types)[0]).all()', 'True'),
    ('shape: words are elements of F', '2', shape(2, lambda p, c, a, y: put(c['tags'], 0, p.F.N)), S, 'are_words',
     'isinstance(w, Word) and (w.b == 0 or r == self.F.N)', 'True'),
    ('shape: tags', '2', shape(2, lambda p, c, a, y: c['tags'].pop()), S, 'shapes',
     "self.are_words(c['tags'], [self.F.N] * k)", 'True'),
    ('shape: early proofs', '2', shape(2, lambda p, c, a, y: c['early'].pop()), S, 'shapes',
     " == len(c['early'])", ''),
    ('shape: answers', '2', shape(2, lambda p, c, a, y: c['parts'].append(y)), S, 'shapes', 'len(parts) == ', ''),
    ('shape: edges', '3', shape(3, lambda p, c, a, y: put(c['edges'], (0, 3), c['edges'][0, 1])), S, 'shapes',
     "sorted(c['edges']) == [(i, j) for i in range(k) for j in range(i + 1, k)]", 'True'),
    ('shape: words of an edge', '3', shape(3, lambda p, c, a, y: c['edges'][0, 1].append(p.F(0))), S, 'shapes',
     "self.are_words(e[mode.pair:], r['edge']) and ", ''),
    ('shape: no P at k = 2', '2', shape(2, lambda p, c, a, y: put(c['edges'][0, 1], 0, p.F(0))), S, 'shapes',
     'e[0] is None', 'True'),
    ('shape: blocks of rows', '3', shape(3, lambda p, c, a, y: y['rows'].append(y['rows'][0])), S, 'shapes',
     "len(y['rows']) == len(blocks) and ", ''),
    ('shape: late rows', '2 assets', shape(2, lambda p, c, a, y: put(y, 'late', y['late'][1:])), S, 'shapes',
     "self.grid(y['late'], ['pad'] * self.late_count(mode))", 'True'),
    *[('shape: %s' % name, '16', shape(4, lambda p, c, a, y, name=name: y[name].append(p.F(0))), S, 'shapes',
       "('ties', 'Z', 'sent')", repr(tuple(x for x in ('ties', 'Z', 'sent') if x != name)))
      for name in ('ties', 'Z', 'sent')],
    ('party: k at most K', '2', request(3, lambda *x: None), Party, 'refuses', '2 <= k <= p.K', '2 <= k'),
    ('party: its advert is listed', '3', request(3, lambda p, R, pks: (R.pop(0), pks.pop(0))), Party, 'refuses',
     'self.id in ids and ', ''),
    ('party: adverts are canonical', '2', request(2, lambda p, R, pks: put(R[1], 3, b'')), Party, 'refuses',
     ' and all(map(p.canonical, R))', ''),
    ('party: keys pk distinct', '2', request(2, same_key), Party, 'refuses', 'len(set(pks)) == ', ''),
    ('party: keys t_1 distinct', '2', request(2, lambda p, R, pks: put(R[1], 0, R[0][0])), Party, 'refuses',
     'len({encode(a[0]) for a in R}) == ', ''),
    ('party: range of V', '2', answer(lambda p, b, R, pks, V, post: (2 ** 63, b.posts(R, pks, 2 ** 63)[0])), Party,
     'resp', 'not p.valid_balance(V, gamma) or ', ''),
    ('party: posts are canonical', '2', answer(unreduced_post), Party, 'resp', 'not p.canonical_post(mode, post)',
     'False'),
    ('party: fields of a post', '2', answer(lambda p, b, R, pks, V, post: (V, post + [b''])), S, 'canonical_post',
     'len(post) == 4 and ', ''),
    ('party: the check of a post', '2', answer(lambda p, b, R, pks, V, post: (V, post[:3] + [bytes(16)])), Party,
     'resp', "post[3] != f('mac', p.covered(post[:3])).digest(16)", 'False'),
]


def run(n):
    name, s, forge, *cut = CHECKS[n]
    with Cut(*cut):
        without = bool(forge(Scheme(s)))
    return name, without, bool(forge(Scheme(s)))


if __name__ == '__main__':
    with Pool() as pool:
        results = pool.map(run, range(len(CHECKS)), 1)
    for name, without, kept in results:
        print('%s: %s without the check, %s with it' % (name, *(('refused', 'accepted')[x] for x in (without, kept))))
    assert all(without and not kept for _, without, kept in results)
