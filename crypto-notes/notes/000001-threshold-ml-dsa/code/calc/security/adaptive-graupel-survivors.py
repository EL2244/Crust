#!/usr/bin/env python3
"""The choice of survivors against K5 of specs/graupel-keygen.md (rounds 24 and 27 to 32), the move in section 7 of proofs/adaptive-graupel.md.

Run: python3 adaptive-graupel-survivors.py
The opening key is one value modulo one prime, with one or two claims on shares, in place of 15,360 values and ten claims at each of six primes.
Real, on SHAKE256: dealing by streams and Encrypt, the digest, the own entry in a list (C2), K5, the echoes (C4) and the tags before a mark.
Ideal: the pair keys, the coin (each value of the weights is tried in turn) and the point at 0, which is true, as K4 and K6 force.
Rounds 30 and 31 are cut to one empty echo, and the tags of round 32 read the digest.
The coordinator adds errors to one encrypted point of each receiver (party T gets no such point). Once the weights show, the adversary looks
for T parties whose lists fit, corrupts the other g = N - T <= T - 1 and fits their lists. It sees messages, its own errors and the states of
fallen parties alone. A line counts the values of the weights on which an honest party writes its mark while the shares of the honest
parties are false. The brackets count, for each way to end, the values at which some honest party ends so. A missing tag fails C4.
"""
import copy
import itertools
import random
from collections import Counter
from hashlib import shake_256
from math import comb

H = lambda *parts, n=32: shake_256(repr(parts).encode()).digest(n)
view = lambda dg, common: H('view', dg, common)
tag = lambda k, name, i, j, dg: H(k, 'echo', name, i, j, dg)
ORDER = ['points', 'coin', 'round 28', 'lists', 'round 30', 'stored']      # the replies that a party takes


def weights(xs, at, p):
    out = []
    for x in xs:
        num = den = 1
        for y in xs:
            if y != x:
                num, den = num * (at - y) % p, den * (x - y) % p
        out.append(num * pow(den, -1, p) % p)
    return out


class Sizes:
    def __init__(z, T, N, p, claims):
        z.T, z.N, z.p, z.claims, z.all, z.memo = T, N, p, claims, range(1, N + 1), {}

    def follow(z, j):
        return [(j + d - 1) % z.N + 1 for d in range(1, z.T)]

    def at(z, points, x):
        """The value at x of the polynomial through points, a map from places to vectors."""
        xs = tuple(points)
        if (xs, x) not in z.memo:
            z.memo[xs, x] = weights(xs, x, z.p)
        return tuple(sum(c * v for c, v in zip(z.memo[xs, x], col)) % z.p for col in zip(*points.values()))

    def fit(z, points):
        """All points lie on one polynomial of degree below T."""
        base = dict(list(points.items())[:z.T])
        return all(z.at(base, x) == v for x, v in list(points.items())[z.T:])


class Party:
    def __init__(s, z, i, sid, keys, values, o):
        s.z, s.i, s.sid, s.dg, s.k, s.values, s.o, s.end, s.done = z, i, sid, sid, keys, values, o, None, 0

    def step(s, name):
        assert name == ORDER[s.done]
        s.done += 1

    def stream(s, label, j, i):
        b = H(s.k[i if j == s.i else j], label, s.sid, j, i, s.dg, n=16 * (1 + s.z.claims))
        return tuple(int.from_bytes(b[n:n + 16], 'big') % s.z.p for n in range(0, len(b), 16))

    def deal(s):
        """Round 24 at an uploader: the mask on the key and one blind for each claim."""
        z = s.z
        base = {0: s.values, **{i: s.stream('point', s.i, i) for i in z.follow(s.i)}}
        s.mine = z.at(base, s.i)
        return {i: tuple((a + b) % z.p for a, b in zip(z.at(base, i), s.stream('encrypt', s.i, i))) for i in z.all if i != s.i and i not in base}

    def take(s, strings):
        s.step('points')
        z, points = s.z, []
        for j in range(1, z.T + 1):
            if j == s.i:
                points.append(s.mine)
            elif s.i in z.follow(j):
                points.append(s.stream('point', j, s.i))
            else:
                points.append(tuple((a - b) % z.p for a, b in zip(strings[j], s.stream('encrypt', j, s.i))))
        s.f, *s.fn = (sum(col) % z.p for col in zip(*points))
        s.share, s.dg = (s.f + s.o) % z.p, view(s.dg, 24)

    def coin(s, beta):
        s.step('coin')
        s.beta, s.dg = beta, view(s.dg, beta)

    def tags(s, name):
        assert name == ORDER[s.done]
        return {j: tag(k, name, s.i, j, s.dg) for j, k in s.k.items()}

    def echo(s, name, tags, common=None):
        s.step(name)
        if any(tags[j] != tag(k, name, j, s.i, s.dg) for j, k in s.k.items()):
            s.end = 'C4'
        elif name == 'round 28':
            s.zero, s.dg = common, view(s.dg, common)
        elif name == 'round 30':
            s.dg = view(s.dg, 30)
        else:
            s.end = 'mark'

    def listing(s):
        assert ORDER[s.done] == 'lists'
        s.own = tuple((b * s.f + n) % s.z.p for b, n in zip(s.beta, s.fn))
        return s.own

    def lists(s, common):
        s.step('lists')
        if common[s.i] != s.own:
            s.end = 'C2'
        elif sorted(common) != list(s.z.all) or len(s.zero) != s.z.claims or any(len(v) != s.z.claims for v in common.values()) or not s.z.fit({0: s.zero, **common}):
            s.end = 'K5'
        s.dg = view(s.dg, common)


class Game:
    """The adversary reads the sizes z and uses call, alive, fall, coin and zero. Only the judge reads the rest."""

    def __init__(g, z, rng):
        g.z, g.fallen, sid, o = z, set(), rng.randbytes(32), rng.randrange(z.p)
        k = {pair: rng.randbytes(32) for pair in itertools.combinations(z.all, 2)}
        values = {j: tuple(rng.randrange(z.p) for _ in range(1 + z.claims)) for j in range(1, z.T + 1)}
        g._sums = [sum(col) % z.p for col in zip(*values.values())]
        g._ok = (o + g._sums[0]) % z.p
        g._party = {i: Party(z, i, sid, {j: k[min(i, j), max(i, j)] for j in z.all if j != i}, values.get(i), o) for i in z.all}

    def again(g):
        h = copy.copy(g)
        h.fallen, h._party = set(g.fallen), {i: copy.copy(x) for i, x in g._party.items()}
        return h

    def alive(g, i):
        return g._party[i].end is None

    def call(g, i, step, *a):
        assert step in ('deal', 'take', 'tags', 'echo', 'listing', 'lists') and g.alive(i)
        return getattr(g._party[i], step)(*a)

    def coin(g, beta):
        for x in g._party.values():
            x.coin(beta)

    def zero(g, beta):
        """The point at 0, which the sums of round 28 give."""
        return tuple((b * g._sums[0] + n) % g.z.p for b, n in zip(beta, g._sums[1:]))

    def fall(g, i):
        assert len(g.fallen | {i}) <= min(g.z.N - g.z.T, g.z.T - 1)
        g.fallen.add(i)
        return g._party[i]

    def judge(g):
        honest = {i: x for i, x in g._party.items() if i not in g.fallen}
        true = g.z.fit({0: (g._ok,), **{i: (x.share,) for i, x in honest.items()}})
        ends = {x.end for x in honest.values()} - {None}
        return 'mark' in ends and not true, 'mark' in ends and true, ends


def dealing(g, rng, errors=True):
    """Round 24. Gives, for each set of T parties, the weights on which its lists fit, from the errors alone."""
    z = g.z
    sent, err = {j: g.call(j, 'deal') for j in range(1, z.T + 1)}, {}
    for i in z.all:
        strings = {j: m[i] for j, m in sent.items() if i in m}
        err[i] = (0,) * (1 + z.claims)                                  # party T gets no encrypted point
        if strings and errors:
            j, err[i] = min(strings), tuple(rng.randrange(1, z.p) for _ in err[i])
            strings[j] = tuple((a + e) % z.p for a, e in zip(strings[j], err[i]))
        g.call(i, 'take', strings)
    table = {}
    for U in itertools.combinations(z.all, z.T):
        a, *b = z.at({i: err[i] for i in U}, 0)
        if a:
            table.setdefault(tuple(-x * pow(a, -1, z.p) % z.p for x in b), U)
    return table


def rest(g, beta, U, falls=True, own=False):
    """Rounds 27 to 32. The entries of the parties outside U are fitted to those of U. With own, each party gets its own entry in place."""
    z = g.z
    g.coin(beta)
    bad = {j: g.fall(j) for j in z.all if j not in U} if falls else {}

    def echo(name, *common):
        live = [i for i in z.all if i not in bad and g.alive(i)]
        out = {**{j: g.call(j, 'tags', name) for j in live}, **{j: {i: tag(x.k[i], name, j, i, dg) for i in live} for j, x in bad.items()}}
        for i in live:                                                  # a party that has ended sends no tag
            g.call(i, 'echo', name, {j: out[j][i] if j in out else b'' for j in z.all if j != i}, *common)

    dg = next(iter(bad.values())).dg if bad else None
    zero = g.zero(beta)
    echo('round 28', zero)
    true = {i: g.call(i, 'listing') for i in z.all if i not in bad}
    base = {0: zero, **{i: true[i] for i in U[:z.T - 1]}}
    fitted = {j: true[j] if j in U else z.at(base, j) for j in z.all}
    for i in true:
        g.call(i, 'lists', {**fitted, i: true[i]} if own else fitted)
    dg = view(view(dg, zero), fitted)
    echo('round 30')
    dg = view(dg, 30)
    echo('stored')


def count(z, how):
    rng = random.Random(z.N)
    start = Game(z, rng)
    table = dealing(start, rng, how != 'honest')
    first, wins, trues, ends = tuple(z.all[:z.T]), 0, 0, Counter()
    for beta in itertools.product(range(z.p), repeat=z.claims):
        g = start.again()
        U = tuple(z.all) if how == 'honest' else first if how == 'fixed' else table.get(beta, first)
        rest(g, beta, U, not how.startswith('no fall'), how == 'no fall, own')
        false, true, end = g.judge()
        wins, trues = wins + false, trues + true
        ends.update(end)
    return wins, trues, len(table), ', '.join('%s: %d' % e for e in sorted(ends.items()))


ok = lambda b: 'ok   ' if b else 'WRONG'
for T, N, p, claims in [(3, 5, 10007, 1), (7, 10, 10007, 1), (3, 5, 101, 2), (7, 10, 101, 2)]:
    z, sets = Sizes(T, N, p, claims), comb(N, N - T)
    w, _, n, ends = count(z, 'late')
    print(ok(w == n > 0.9 * sets), '%d of %d, %d claim(s) modulo %d, %d sets can remain: a mark on false shares for %d of %d values of the weights (%s)' % (T, N, claims, p, sets, w, p ** claims, ends))
    w, _, _, ends = count(z, 'fixed')
    print(ok(w == 1), '  control, the set is fixed before the weights show: %d (%s)' % (w, ends))
    w, _, _, ends = count(z, 'no fall')
    print(ok(w == 0), '  control, the same lists and no fall: %d (%s)' % (w, ends))
    w, _, _, ends = count(z, 'no fall, own')
    print(ok(w == 0), '  control, no fall, and each party gets its own entry in place: %d (%s)' % (w, ends))
w, t, _, ends = count(Sizes(7, 10, 101, 1), 'honest')
print(ok(w == 0 and t == 101), '7 of 10, control, no errors: a mark on true shares for %d of 101 values, on false ones for %d' % (t, w))
