#!/usr/bin/env python3
"""Split commitments against the MAC check C6 in section 5 of specs/moulin-unaided.md. K6 in section 6.3 of specs/graupel-keygen.md has its form.

Run: python3 adaptive-split-commitments.py
N parties run Reveal on two rows, and T - 1 of them may fall. AssertZero and K6 share its steps 2 and 3, and K6 sums 17 rows. The digest,
echoes, zero-shares and commitments are those of sections 3.1 to 3.3 of the first file, on SHAKE256, with C2, C4, C5 and C6. Byte formats and C3 are left out.
The field is F_7[Y]/(Y^3 - 2), so 343 elements stand for P^3.
Ideal: the engine (a dealer shares keys, masks and products), the session identifier, the pair keys and the keys for coins.
The coordinator returns a false value on one row. One corrupt party lists another commitment to each group of honest parties, each on
another guess of the sum of the check shares. The openings show this sum, and the adversary then corrupts all outside the group that fits.
The adversary sees messages and the states of fallen parties alone. A line counts the keys of the false row, out of all 343, on which
a party that never falls accepts the false value. The brackets count, for each way to end, the keys at which some honest party ends so.
A session of Moulin among T signers is the case N = T.
"""
import itertools
import random
from collections import Counter
from hashlib import shake_256

p = 7
FIELD = list(itertools.product(range(p), repeat=3))
ZERO, BASIS = (0, 0, 0), [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
add = lambda a, b: tuple((x + y) % p for x, y in zip(a, b))
sub = lambda a, b: tuple((x - y) % p for x, y in zip(a, b))


def mul(a, b):
    c = [0] * 5
    for i in range(3):
        for j in range(3):
            c[i + j] += a[i] * b[j]
    return ((c[0] + 2 * c[3]) % p, (c[1] + 2 * c[4]) % p, c[2] % p)


def total(xs):
    out = ZERO
    for x in xs:
        out = add(out, x)
    return out


H = lambda *parts, n=32: shake_256(repr(parts).encode()).digest(n)
view = lambda dg, common: H('view', dg, common)
tag = lambda k, name, i, j, dg, x: H(k, 'echo', name, i, j, dg, x)


def commit(sid, j, rnd, x):
    s = H('commit', sid, j, 'open', rnd, n=67)
    return s[:64], bytes(a ^ b for a, b in zip(s[64:], bytes(x)))


def opened(sid, j, com, rnd):
    """C5: the value under a commitment, or None."""
    s = H('commit', sid, j, 'open', rnd, n=67)
    x = tuple(a ^ b for a, b in zip(s[64:], com[1]))
    return x if s[:64] == com[0] and max(x) < p else None


class Party:
    def __init__(s, i, N, sid, keys, rows, coins):
        s.i, s.all, s.sid, s.dg, s.k, s.rows, s.coins = i, range(1, N + 1), sid, sid, keys, rows, coins
        s.round, s.end, s.accepted = 1, None, None

    def zs(s, label, count):
        out = [ZERO] * count
        for j, k in s.k.items():
            v = int.from_bytes(H(k, label, min(s.i, j), max(s.i, j), s.dg), 'big')
            for n in range(count):
                v, e = divmod(v, 343)
                out[n] = (add if j > s.i else sub)(out[n], FIELD[e])
        return out

    def echo(s, name, x):
        s.own = x
        return x, {j: tag(k, name, s.i, j, s.dg, x) for j, k in s.k.items()}

    def padded_check_share(s):
        d = total(sub(total(mul(a, m) for a, m in zip(BASIS, prod)), mul(y, key)) for (key, mask, prod), y in zip(s.rows, s.y))
        return add(d, s.zs('check', 1)[0])

    def send(s):
        if s.round == 1:
            return [add(mask, z) for (key, mask, prod), z in zip(s.rows, s.zs('reveal', len(s.rows)))]
        if s.round == 2:
            x = s.padded_check_share()
            s.rnd = H(s.coins, 'check-rnd', s.dg, x, n=64)
            return s.echo('commit', commit(s.sid, s.i, s.rnd, x))
        return s.echo('open', s.rnd)

    def reply(s, common, tags=None):
        if s.round == 1:
            s.y = common
        else:
            name = 'commit' if s.round == 2 else 'open'
            if common[s.i] != s.own:
                s.end = 'C2'
            elif any(tags[j] != tag(k, name, j, s.i, s.dg, common[j]) for j, k in s.k.items()):
                s.end = 'C4'
            elif s.round == 2:
                s.coms = common
            else:
                xs = [opened(s.sid, j, s.coms[j], common[j]) for j in s.all]
                s.end = 'C5' if None in xs else 'C6' if total(xs) != ZERO or len(s.y) != len(s.rows) else 'accepts'
                s.accepted = s.y if s.end == 'accepts' else None
        s.dg, s.round = view(s.dg, common), s.round + 1


class Game:
    """The adversary calls send, reply and fall, and reads sid, N and T. Only the judge reads the rest."""

    def __init__(g, T, N, key, rng):
        g.T, g.N, g.sid, g.fallen = T, N, rng.randbytes(32), set()
        share = lambda v: (lambda r: r + [sub(v, total(r))])([rng.choice(FIELD) for _ in range(N - 1)])
        rows, g._true = [[] for _ in range(N)], []
        for delta in (key, rng.choice(FIELD)):
            m = rng.choice(FIELD)                                        # three masks in F_p, read as one element
            parts = share(delta), share(m), [share(mul(delta, (c, 0, 0))) for c in m]
            for i in range(N):
                rows[i].append((parts[0][i], parts[1][i], [x[i] for x in parts[2]]))
            g._true.append(m)
        k = {pair: rng.randbytes(32) for pair in itertools.combinations(range(1, N + 1), 2)}
        g._party = {i: Party(i, N, g.sid, {j: k[min(i, j), max(i, j)] for j in range(1, N + 1) if j != i}, rows[i - 1], rng.randbytes(64)) for i in range(1, N + 1)}

    def send(g, i):
        return g._party[i].send()

    def reply(g, i, *a):
        if g._party[i].end is None:
            g._party[i].reply(*a)

    def fall(g, i):
        if len(g.fallen | {i}) > g.T - 1:
            return None
        g.fallen.add(i)
        return g._party[i]

    def judge(g):
        honest = [x for i, x in g._party.items() if i not in g.fallen]
        return any(x.accepted not in (None, g._true) for x in honest), any(x.accepted == g._true for x in honest), {x.end for x in honest} - {None}


def adversary(g, sizes, early=1, late=True, error=(1, 0, 0), guesses=FIELD[1:]):
    """Parties 1 to early fall at the start. The others are cut into groups of the given sizes."""
    bad = {i: g.fall(i) for i in range(1, early + 1)}
    honest = list(range(early + 1, g.N + 1))
    cuts = [0, *itertools.accumulate(sizes)]
    groups = [honest[a:b] for a, b in zip(cuts, cuts[1:])]
    send = lambda: {i: bad[i].send() if i in bad else g.send(i) for i in range(1, g.N + 1)}
    sums = [total(col) for col in zip(*send().values())]
    sums[0] = add(sums[0], error)
    for i in honest:
        g.reply(i, sums)
    for x in bad.values():
        x.reply(sums)
    dg, c = view(g.sid, sums), bad[1]
    sent, true, lists, rnds = send(), c.padded_check_share(), [], []
    for n, G in enumerate(groups):
        rnds.append(H('guess', g.sid, n, n=64))
        com = commit(g.sid, 1, rnds[n], sub(true, guesses[n]))
        lists.append({j: com if j == 1 else m[0] for j, m in sent.items()})
        for i in G:
            g.reply(i, lists[n], {j: tag(c.k[i], 'commit', 1, i, dg, com) if j == 1 else m[1][i] for j, m in sent.items() if j != i})
    opens = {i: g.send(i) for i in honest}
    rnd = {**{i: x.rnd for i, x in bad.items()}, **{i: m[0] for i, m in opens.items()}}
    delta = add(true, total(opened(g.sid, j, sent[j][0], rnd[j]) for j in rnd if j != 1))
    n = guesses.index(delta) if delta in guesses[:len(groups)] else 0
    if late:
        for j in honest:
            if j not in groups[n] and (x := g.fall(j)):
                bad[j] = x
    rnd[1], dg = rnds[n], view(dg, lists[n])
    rnd = dict(sorted(rnd.items()))
    for i in groups[n]:
        g.reply(i, rnd, {j: tag(bad[j].k[i], 'open', j, i, dg, rnd[j]) if j in bad else opens[j][1][i] for j in rnd if j != i})


def count(T, N, sizes, **how):
    rng, wins, trues, ends = random.Random(100 * T + N), 0, 0, Counter()
    for key in FIELD:
        g = Game(T, N, key, rng)
        adversary(g, sizes, **how)
        false, true, end = g.judge()
        wins, trues = wins + false, trues + true
        ends.update(end)
    return wins, trues, ', '.join('%s: %d' % e for e in sorted(ends.items()))


def shapes(n, most=None):
    if n == 0:
        yield []
    for a in range(min(n, most or n), 0, -1):
        for rest in shapes(n - a, a):
            yield [a] + rest


ok = lambda b: 'ok   ' if b else 'WRONG'
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (5, 5), (17, 17), (9, 10)]:
    size = N - T + 1
    k = (N - 1) // size
    sizes = [size] * (k - 1) + [N - 1 - size * (k - 1)]
    w, _, ends = count(T, N, sizes)
    print(ok(w == k), '%d of %d, lists for groups of %d or more: a false value is accepted on %d of 343 keys; (N - 1) // (N - T + 1) = %d (%s)' % (T, N, size, w, k, ends))
    w, _, ends = count(T, N, [size], early=T - 1, late=False)
    print(ok(w == 1), '  control, T - 1 fall at the start and none later: %d (%s)' % (w, ends))
    if k > 1:
        w, _, ends = count(T, N, sizes, late=False)
        print(ok(w == 0), '  control, the same lists and no later fall: %d (%s)' % (w, ends))
for T, N in [(4, 5), (5, 6), (7, 10)]:
    best = max(count(T, N, s)[0] for s in shapes(N - 1))
    print(ok(best == (N - 1) // (N - T + 1)), '%d of %d, the best of all %d ways to size the groups: %d' % (T, N, len(list(shapes(N - 1))), best))
for T, N in [(4, 5), (5, 5), (5, 6)]:
    best = max(count(T, N, s, early=e, late=False)[0] for e in range(1, T) for s in shapes(N - e))
    print(ok(best == 1), '%d of %d, control, the best over all numbers of early falls and all sizes of groups, with no later fall: %d' % (T, N, best))
w, t, ends = count(7, 10, [9], late=False, error=ZERO, guesses=[ZERO])
print(ok(w == 0 and t == 343), '7 of 10, control, true values and a true commitment: accepted on %d of 343 keys, a false value on %d' % (t, w))
