#!/usr/bin/env python3
"""Lemma 8, the lists and Table 3 of proofs/adaptive-graupel.md (section 6.5) on toy sizes: the lazy simulator of one resharing against the real run.

Run: python3 adaptive-graupel-reshare.py
Real: the dealing of section 8 of specs/graupel-keygen.md (streams below T', padded points from T' on), steps and falls in sampled orders, and strings that the adversary picks.
Ideal: streams and pads are uniform values that show at a fall. Left out: nonces, tags, stores, known shifts on old shares, old parties outside the dealers, streams
that a fallen dealer picks, further resharings, and the step of the proof that shifts the secret out of the lists.
Values lie in F_7. A share and a blind have one coordinate each, and a list is the share times a weight plus the blind. All shown values are affine in
uniform coins, so two runs on one schedule are compared exactly: the space that the coins span, the effect of each string that
the adversary picks, the effect of the secret, and the mixture over the blinds (which are 0 or 1, with chances 1/3 and 2/3).
Schedules are drawn at random, half of them in any order and half in the order of the specification, with falls from a random step on. A closing shows the sum of a batch on the new shares.
The simulator reads the secret only in the value of the lists at 0 and in a closing. In four controls the runs must differ on some schedule. The last two lines read the real run alone.
"""
import itertools
import random
import sys
from collections import Counter
from fractions import Fraction

P = 7
inv = lambda a: pow(a, P - 2, P)


class F(dict):                                    # an affine form: variable -> coefficient
    def __add__(s, o):
        r = F(s)
        for k, v in o.items():
            r[k] = (r.get(k, 0) + v) % P
        return F({k: v for k, v in r.items() if v})
    def __mul__(s, c): return F({k: v * c % P for k, v in s.items() if v * c % P})
    def __sub__(s, o): return s + o * (P - 1)


var = lambda *n: F({n: 1})
total = lambda xs: sum(xs, F())


def lag(xs, at):
    out = []
    for x in xs:
        c = 1
        for y in xs:
            if y != x: c = c * (at - y) * inv((x - y) % P) % P
        out.append(c)
    return out


through = lambda pts, at: total(v * c for v, c in zip(pts.values(), lag(list(pts), at)))


class Run:
    def __init__(s, T, S, T2, N2, w):
        s.T, s.S, s.T2, s.N2, s.w, s.view, s.n = T, S, T2, N2, w, [], 0
        s.old, s.new, s.dealt, s.lam = set(S), set(range(1, N2 + 1)), set(), dict(zip(S, lag(S, 0)))
    def coin(s):
        s.n += 1
        return var('c', s.n)
    def pair(s): return [s.coin(), s.coin()]


class Real(Run):
    def __init__(s, *a):
        super().__init__(*a)
        co = [s.coin() for _ in range(s.T - 1)]
        s.f = {j: var('ok') + total(c * pow(j, d + 1, P) for d, c in enumerate(co)) for j in s.S}
        s.e = {(j, i): s.pair() for j in s.S for i in s.new}       # the entry that i reads for j: a stream or a pad
        s.own, s.pt = dict(s.e), {}                                # the entry that j reads for i
    def deal(s, j):
        s.dealt.add(j)
        at0 = [s.f[j] * s.lam[j], var('b', j)]
        for i in range(s.T2, s.N2 + 1):
            s.view += [through({0: at0[k], **{u: s.own[j, u][k] for u in range(1, s.T2)}}, i) + s.own[j, i][k] for k in (0, 1)]
    def take(s, i):
        s.pt[i] = [total(s.e[j, i][k] if i < s.T2 else var('x', j, i, k) - s.e[j, i][k] for j in s.S) for k in (0, 1)]
    def list(s, i): s.view.append(s.pt[i][0] * s.w + s.pt[i][1])
    def fall_new(s, i, grind):
        s.new.discard(i)
        for j in sorted(s.old):
            s.view += s.e[j, i]
            if grind and j not in s.dealt: s.own[j, i] = [var('x', 'ground', j, i, k) for k in (0, 1)]
    def fall_old(s, j):
        s.old.discard(j)
        s.view.append(s.f[j])
        s.view.append(var('b', j))                                 # its coins give the blind, also if it has not dealt
        for i in sorted(s.new): s.view += s.e[j, i]
    def close(s, V): s.view.append(total(s.pt[i][0] * c for i, c in zip(V, lag(V, 0)) if i in s.new))


class Sim(Run):
    def __init__(s, *a, fault=None):
        super().__init__(*a)
        s.fault, s.h, s.Y, s.off, s.L, s.ground, s.pool = fault, {j: {} for j in s.S}, {}, {}, None, {}, []
        s.poly, s.shown = {}, {}                                   # polynomials of fallen dealers; f at fallen dealers
    def y(s, j, i):
        if (j, i) not in s.Y: s.Y[j, i] = s.pair()
        return s.Y[j, i]
    def entry(s, j, i, val): return val if i < s.T2 else [s.y(j, i)[k] - val[k] for k in (0, 1)]
    def deal(s, j):
        s.dealt.add(j)
        move = lambda u, k: s.ground[j, u][k] - s.h[j][u][k] if (j, u) in s.ground else F()
        for i in range(s.T2, s.N2 + 1):
            g = [through({0: F(), **{u: move(u, k) for u in range(1, s.T2)}}, i) for k in (0, 1)]
            if i in s.new: out = [(s.pair() if s.fault == 'late' and i in s.off else s.y(j, i))[k] + g[k] for k in (0, 1)]
            else:
                pad = s.ground.get((j, i), s.entry(j, i, s.h[j][i]))
                out = [s.h[j][i][k] + g[k] + pad[k] for k in (0, 1)]
            s.view += out
    def take(s, i):                                                # the point from j is h_j(i) plus this offset
        s.off[i] = [total(F() if i < s.T2 else var('x', j, i, k) - s.y(j, i)[k] for j in s.S) for k in (0, 1)]
    def known(s, i, k): return s.off[i][k] + total(s.poly[j](i, k) for j in s.poly)
    def const(s): return total(s.shown[j] * s.lam[j] for j in s.shown)       # ok less the values at 0 of the honest dealers
    def list(s, i):
        if s.L is None:
            s.pool = [var('b', 'pool', n) for n in range(len(s.old) - 1)]
            pts = {0: (var('ok') - s.const()) * s.w + total(s.pool) + var('b', 'virtual')}
            for u in range(1, s.N2 + 1):
                if u not in s.new: pts[u] = total(s.h[j][u][0] * s.w + s.h[j][u][1] for j in s.old)
            free = (u for u in range(1, P) if u not in pts)
            while len(pts) < s.T2: pts[next(free)] = s.coin()
            s.L = pts                                              # the part of the lists from dealers that are honest now
        s.view.append(through(s.L, i) + s.known(i, 0) * s.w + s.known(i, 1))
    def fall_new(s, i, grind):
        s.new.discard(i)
        js = sorted(s.old)
        for j in js: s.h[j][i] = s.pair()
        if s.L is not None and not (s.fault == 'unfitted' and i not in s.listed):
            s.h[js[-1]][i][1] = s.h[js[-1]][i][1] + through(s.L, i) - total(s.h[j][i][0] * s.w + s.h[j][i][1] for j in js)
        for j in js:
            s.view += s.entry(j, i, s.h[j][i])
            if grind and j not in s.dealt: s.ground[j, i] = [var('x', 'ground', j, i, k) for k in (0, 1)]
    def fall_old(s, j):
        s.old.discard(j)
        s.shown[j] = s.coin()
        b = s.pool.pop() if s.L is not None and s.fault != 'fresh' else var('b', 'fresh', j)
        pts = {0: [s.shown[j] * s.lam[j], b], **s.h[j]}
        free = (u for u in range(1, P) if u not in pts)
        while len(pts) < s.T2: pts[next(free)] = s.pair()
        pts = dict(list(pts.items())[:s.T2])
        s.poly[j] = lambda i, k, pts=pts: through({u: v[k] for u, v in pts.items()}, i)
        if s.L is not None: s.L = {u: v - s.poly[j](u, 0) * s.w - s.poly[j](u, 1) for u, v in s.L.items()}
        s.view += [s.shown[j], b]
        for i in sorted(s.new): s.view += s.entry(j, i, [s.poly[j](i, k) for k in (0, 1)])
    def close(s, V):
        w = dict(zip(V, lag(V, 0)))
        s.view.append(var('ok') - s.const() - total(s.h[j][i][0] * w[i] for i in V if i not in s.new for j in s.old) + total(s.known(i, 0) * w[i] for i in V if i in s.new))


def law(view):
    """The distribution of a view, as the span of the coins, the reduced effect of each chosen string, and a mixture of cosets."""
    col = lambda v: [f.get(v, 0) for f in view]
    names = sorted({k for f in view for k in f}, key=str)
    basis = {}
    def reduce(x):
        x = list(x)
        for p in sorted(basis):
            if x[p]:
                c = x[p]
                x = [(a - c * b) % P for a, b in zip(x, basis[p])]
        return x
    for v in names:
        if v[0] == 'c':
            x = reduce(col(v))
            if any(x):
                p = next(i for i, a in enumerate(x) if a)
                x = [a * inv(x[p]) % P for a in x]
                for r in basis:
                    c = basis[r][p]
                    basis[r] = [(a - c * b) % P for a, b in zip(basis[r], x)]
                basis[p] = x
    strings = {v: tuple(reduce(col(v))) for v in names if v[0] == 'x' and any(reduce(col(v)))}
    blinds = [reduce(col(v)) for v in names if v[0] == 'b']
    mix = Counter()
    for bits in itertools.product((0, 1), repeat=len(blinds)):
        w = Fraction(1)
        for b in bits: w *= Fraction(1 + b, 3)
        mix[tuple(sum(b * x[i] for b, x in zip(bits, blinds)) % P for i in range(len(view)))] += w
    return sorted(map(tuple, basis.values())), strings, tuple(reduce(col(('ok',)))), mix


def schedule(rng, T, S, T2, N2, extra=0, extra_old=0):
    """A weight and up to 20 steps. In order, all honest dealers deal before a take, all honest new parties take before a list, and they list before a closing."""
    acts, old, new, dealt, took, listed = [], set(S), set(range(1, N2 + 1)), set(), set(), set()
    w, order, first = rng.randrange(P), rng.random() < 0.5, rng.randrange(16)
    for n in range(20):
        c = [('deal', j) for j in old - dealt] + [('take', i) for i in new - took if not order or old <= dealt] + [('list', i) for i in (new & took) - listed if not order or new <= took]
        if n >= first and len(S) - len(old) < T - 1 + extra_old: c += [('fall_old', j) for j in old]
        if n >= first and N2 - len(new) < T2 - 1 + extra: c += [('fall_new', i, rng.random() < 0.5) for i in new]
        V = sorted(rng.sample(range(1, N2 + 1), rng.randint(T2, N2)))
        if set(V) & new and set(V) & new <= took and (not order or new <= listed): c.append(('close', V))
        if not c: continue
        a = rng.choice(sorted(c, key=str))
        acts.append(a)
        {'deal': dealt.add, 'take': took.add, 'list': listed.add, 'fall_old': old.discard, 'fall_new': new.discard}.get(a[0], lambda x: None)(a[1])
    return w, acts


def run(r, acts):
    r.listed = set()
    for a in acts:
        getattr(r, a[0])(*a[1:])
        if a[0] == 'list': r.listed.add(a[1])
    return r


def cases(acts, S, T2):
    """What a schedule holds: a deal after an honest party took a string, a list beside an honest dealer that has not dealt, a deal after a chosen stream or pad, a fall of a new and of an old party after a list."""
    before = lambda n, *a: any(x[:len(a)] == a for x in acts[:n])
    return [any(a[0] == 'deal' and any(x[0] == 'take' and x[1] >= T2 and not before(n, 'fall_new', x[1]) for x in acts[:n]) for n, a in enumerate(acts)),
            any(a[0] == 'list' and any(not before(n, 'deal', j) and not before(n, 'fall_old', j) for j in S) for n, a in enumerate(acts)),
            any(a[0] == 'deal' and any(x[0] == 'fall_new' and x[2] for x in acts[:n]) for n, a in enumerate(acts)),
            *(any(a[0] == kind and before(n, 'list') for n, a in enumerate(acts)) for kind in ('fall_new', 'fall_old'))]


def trial(shape, n, fault=None, extra=0):
    rng, same, held = random.Random(1), 0, [0] * 5
    for _ in range(n):
        w, acts = schedule(rng, *shape, extra)
        held = [x + y for x, y in zip(held, cases(acts, *shape[1:3]))]
        same += law(run(Real(*shape, w), acts).view) == law(run(Sim(*shape, w, fault=fault), acts).view)
    return same, held


def shows(shape, n, *extra, lists=False, move=0):
    """The number of schedules in which the view of the real run, less its closings, depends on the secret. With move, the blind of a dealer that never falls is first moved by the weight times the secret."""
    rng, out = random.Random(2), 0
    for _ in range(n):
        w, acts = schedule(rng, *shape, *extra)
        r = run(Real(*shape, w), [a for a in acts if a[0] != 'close' and (lists or a[0] != 'list')])
        out += any(any(law([f - var('ok') * (move * w * f.get(('b', j), 0)) for f in r.view])[2]) for j in (r.old if move else [0]))
    return out


failed = []
def check(text, ok):
    print('%-5s %s' % ('ok' if ok else 'FAIL', text))
    failed.extend([] if ok else [text])


SHAPES = [(2, [1, 2], 2, 2), (2, [1, 2], 2, 3), (2, [1, 2, 3], 3, 4), (3, [1, 2, 3], 2, 4), (3, [1, 2, 3], 3, 5)]
for shape in SHAPES:
    k, held = trial(shape, 400)
    check('T = %d, dealers %s, %d of %d new: %d of 400 schedules agree (late deal %d, list before a deal %d, chosen stream or pad %d, new fall after a list %d, old fall after a list %d)' % (*shape, k, *held), k == 400)
shape = SHAPES[-1]
for name, kw in [('a late dealer sends a fresh string', dict(fault='late')), ('blind points of a party that has not listed are not fitted', dict(fault='unfitted')),
                 ('fresh blinds in place of the pool', dict(fault='fresh')), ('one new party too many falls', dict(extra=1))]:
    k = trial(shape, 400, **kw)[0]
    check('control, %s: only %d of 400 agree' % (name, k), k < 400)
k = [shows(shape, 400, *extra) for extra in ((0, 0), (1, 0), (0, 1))]
check('with no list and no closing the secret shows in %d of 400 real runs, in %d if one more new party may fall, and in %d if one more old party may' % tuple(k), k[0] == 0 and k[1] and k[2])
k = [sum(shows(x, 400, lists=True, move=m) for x in SHAPES) for m in (0, 1)]
check('with lists the view reads the secret in %d of 2000 real runs, and in %d once the blind of a dealer that never falls takes it up' % tuple(k), k[0] and not k[1])
sys.exit(bool(failed))
