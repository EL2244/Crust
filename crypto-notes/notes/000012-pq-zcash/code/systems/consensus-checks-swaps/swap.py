#!/usr/bin/env python3
"""The two-party swap: a fuzzer for supply and atomicity, with mutants, and the device's call Leg and recovery on bytes.

In the fuzzer a hash is the tuple of its inputs. A row is a transaction, and to file it is to include it in a block. A deal
is (number, epoch, deadline, parties), with (tag, account, asset given, value given) for each party. An output is
('p', owner, value, asset, number) for a plain note, ('co', deal, side) for a leg and ('f', number) if it has no value.
The byte test uses BLAKE2s and SHAKE256.

Usage: swap.py [RUNS]. It fails if the rules show a fault, if a mutant shows none, or if the full device loses funds.
"""

import random, itertools as it, sys
from hashlib import blake2s, shake_256

E = 4  # blocks in an epoch
FEE = 1
AST = {0: 1, 1: 1, 2: 2}  # each account's second asset


class S:
    """The adversary owns every account, keeps every row, files any row later; tags are tau bits and collide."""

    def __init__(s, m, r, tau):
        s.m = m
        s.r = r
        s.tau = tau
        s.t = 0
        s.rows = []
        s.cr = []
        s.pool = []
        s.deals = []
        s.ex = 0
        s.mint = [0, 0, 0]
        s.k = 0
        s.T = {}
        s.n = dict(last=0, foreign=0, cut=0, two=0)

    def tag(s, ac, e, n):
        return s.T.setdefault((ac, e, n), s.r.getrandbits(s.tau))

    def at(s, k, e, a):
        """The rows under tag k in epoch e, up to height a."""
        return [w for w in s.rows if w['k'] == k and w['h'] <= a and w['h'] // E == e]

    def lit(s, d, j, a):
        """The values that condition j of deal d can be proved to have at height a."""
        rs = s.at(d[3][j][0], d[1], a)
        # read through the index of the row's first word
        o = {(s.cr[w['ix']][0] == ('co', d, j) or s.m == 'noword') and w['h'] <= d[2] for w in rs}
        if any(z == ('co', d, j) and h <= min(a, d[2]) for z, h in s.cr):
            o.add(True)  # shortcut: one word path
        if not rs and (0 <= d[1] < a // E or s.m == 'openmiss'):
            o.add(False)
        return o

    def st(s, d, a, skip=None):
        """(ok can be proved, abort can be proved)."""
        v = [s.lit(d, j, a) for j in (0, 1) if j != skip]
        return all(True in x for x in v), any(False in x for x in v)

    def walk(s, ac, a):
        """The slot at the end of the walk, and the costs read on the way (R1)."""
        e = n = 0
        D = [0, 0]
        while 1:
            rs = s.at(s.tag(ac, e, n), e, a)
            if rs and n < 60:
                w = min(rs, key=lambda w: sum(w['c']))
                c = (
                    w['c']
                    if w['s'] == (ac, e, n)
                    else s.T.setdefault((ac, e, n, w['s']), s.r.choice(((FEE, 0), (FEE, 0), (FEE + 3, 0), (FEE, 3))))
                )
                s.n['foreign'] += w['s'] != (ac, e, n)
                D = [D[0] + c[0], D[1] + c[1]]
                n += 1
            elif e < a // E:
                e += 1
            else:
                return (ac, e, n), D

    def claims(s, ac, a, p=0):
        """The total of the account's claims in each asset, each left out with probability p (R3)."""
        C = [0, 0]
        for z, h in s.cr:
            if h > a or (p and s.r.random() < p):
                continue
            if z[0] == 'p' and z[1] == ac and z[3] in (0, AST[ac]):
                C[z[3] > 0] += z[2]
            if z[0] == 'co':
                _, d, i = z
                if d[3][i][1] != ac and not (s.m == 'anyowner' and d[3][1 - i][1] == ac):
                    continue
                ok, ab = s.st(d, a, i if s.m == 'noown' else None)
                g = d[3][1 - i] if ok and not (ab and i == d[0] % 2) else d[3][i]
                if (ok or ab) and (g[2] in (0, AST[ac]) or s.m == 'asset'):
                    C[g[2] > 0] += g[3] * (2 if s.m == 'twice' else 1)
        return C

    def row(s, sl, b, D, z, ex=0, z1=None):
        """Pools a proved transaction: slot, asset bit, debit, outputs z and z1, exit."""
        s.pool.append(dict(s=sl, k=s.tag(*sl), c=(FEE + D * (1 - b), D * b), z=z, z1=z1, ex=FEE + ex))

    def step(s, act=None, ac=None):
        """One move of the attacker."""
        r = s.r
        m = s.m
        a = max(s.t - 1 - r.choice((0, 0, 0, 1)), 0)
        act = act or r.choice(['tick', 'pay', 'deal', 'deal', 'leg', 'leg', 'leg', 'null'] + ['file'] * 8)
        if act == 'tick':
            s.t += 1
            return
        if act == 'file':
            if not s.pool:
                return
            l = r.choice(s.pool[-r.choice((3, 3, 9)) :])
            e = s.t // E
            if (
                l['s'][1] != e
                or (s.at(l['k'], e, s.t) and m != 'nouniq')
                or (m == 'nouniq' and any(w['z'] == l['z'] for w in s.rows))
            ):
                return
            u = r.random()
            sk = 0  # a cut part (zero words) or a deposit takes credit places just before the row
            if u < 0.15:
                sk = r.choice((1, 2))
                s.cr += [(('cut',), s.t)] * sk
                sk *= m == 'skipcut'
                s.n['cut'] += 1
            elif u < 0.2:
                s.k += 1
                s.cr.append((('p', r.randrange(3), 2, 0, s.k), s.t))
                s.mint[0] += 2
                sk = m == 'skipfund'
            zs = [l['z']] + [l['z1']] * (l['z1'] is not None)
            if m == 'anyplace':
                zs = zs[::-1]
            s.rows.append(dict(l, h=s.t, ix=len(s.cr) - sk))
            s.cr += [(z, s.t) for z in zs]
            s.ex += l['ex']
            return
        if ac is None:
            ac = r.randrange(3)
        sl, D = s.walk(ac, a)
        C = s.claims(ac, a, r.choice((0, 0, 0, 0.2)))
        B = [C[0] - D[0] - FEE, C[1] - D[1]]
        s.k += 1
        if act == 'deal':
            w = r.choice(((0, 1), (1, 0), (0, 1), (0, 2), (2, 1), (0, 0)))
            b = r.randrange(2)
            P = tuple(
                (
                    s.tag(*s.walk(x, a)[0]),
                    x,
                    r.choice((AST[x] * c,) * 6 + (0, 1, 2)),
                    r.choice((0, 1, 2, 4, 7) + (-3,) * (m == 'neg')),
                )
                for x, c in zip(w, (b, 1 - b))
            )
            s.deals.append((s.k, sl[1] if r.random() < 0.95 else -1, s.t + r.choice((0, 1, 9, 9)), P))
            if r.random() < 0.6:
                for x in w:
                    s.step('leg', x)
        if act == 'null' and min(B) >= 0:
            s.row(sl, 0, 0, ('f', s.k))
        if act == 'pay' and min(B) >= 0:
            b = r.choice((0, 0, 1))
            v = r.choice((B[b], r.randint(0, B[b])))
            to = r.choice([0, 1, 2] + ['x'] * (1 - b))
            if m == 'freeco' and s.deals:
                s.row(sl, 0, 0, ('co', s.deals[-1], r.randrange(2)))
            elif to == 'x':
                s.row(sl, b, v, ('f', s.k), v)
            else:
                x = r.randint(0, v)
                s.row(sl, b, v, ('p', to, v - x, b * AST[ac], s.k), 0, ('p', r.randrange(3), x, b * AST[ac], -s.k))
        if act == 'leg' and s.deals:
            d = r.choice(s.deals[-2:])
            c = [i for i in (0, 1) if d[3][i][1] == ac]
            if not c:
                return
            i = r.choice(c)
            k, _, ai, vi = d[3][i]
            aj, vj = d[3][1 - i][2:]
            b = int(ai > 0) if m != 'nobit' else r.randrange(2)
            if ai not in (0, AST[ac]) and m != 'outasset':
                return
            if aj not in (0, AST[ac]) and m != 'asset':
                return
            x = r.choice((0, 0, 0, 1, 3))
            z1 = ('p', r.randrange(3), x, b * AST[ac], -s.k) if x else None  # optional plain second output
            Dn = max(vi + x + r.choice((0, 0, 0, 1)) if m != 'short' else vi + x - 1, 0)
            B[b] -= Dn
            need = min(B) < 0
            if (True in s.lit(d, 1 - i, a) or m == 'lastblind') and (d[2] >= sl[1] * E + E - 1 or m == 'lasth'):
                B[(aj > 0) ^ (m == 'lastx')] += vj
            if (k == s.tag(*sl) or m == 'nokey') and (d[1] == sl[1] or m == 'noepoch') and min(B) >= 0:
                s.row(sl, b, Dn, ('co', d, i), 0, z1)
                s.n['last'] += need
                s.n['two'] += x > 0

    def ok(s):
        """The supply game is not won."""
        t = [s.ex, 0, 0]
        for x in range(3):
            C = s.claims(x, s.t)
            D = [sum(w['c'][c] for w in s.rows if w['s'][0] == x) for c in (0, 1)]
            t[0] += max(0, C[0] - D[0])
            t[AST[x]] += max(0, C[1] - D[1])
        for z, h in s.cr:
            if z[0] == 'co' and s.st(z[1], s.t) == (False, False):
                t[z[1][3][z[2]][2]] += z[1][3][z[2]][3]
        return all(t[i] <= s.mint[i] for i in range(3))


def run(m, N, tau):
    """N runs with mutant m; the first fault, or counts of what the runs covered."""
    st = dict(ok=0, ab=0, last=0, foreign=0, cut=0, two=0)
    for seed in range(N):
        r = random.Random(seed)
        s = S(m, r, tau)
        for ac in range(3):
            for a in (0, AST[ac]):
                v = r.choice((0, 0, 3, 9, 14))
                s.k += 1
                s.cr.append((('p', ac, v, a, s.k), 0))
                s.mint[a] += v
        s.t = 1
        for _ in range(80):
            s.step()
            if not s.ok():
                return 'MINT at run %d' % seed
        s.t += 2 * E
        if not s.ok():
            return 'MINT at run %d' % seed
        for z, h in s.cr:
            if z[0] == 'co':
                ok, ab = s.st(z[1], s.t)
                if ok == ab:
                    return ('SPLIT' if ok else 'FREEZE') + ' at run %d' % seed
                st['ok' if ok else 'ab'] += 1
        st['last'] += s.n['last']
        st['cut'] += s.n['cut']
        st['two'] += s.n['two']
        st['foreign'] += s.n['foreign'] > 0
    return 'clean', N, st


N = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
MUTANTS = dict(
    nouniq='a tag may be taken twice',
    openmiss='a tag counts as absent in an open epoch',
    noword="a condition ignores the row's first word",
    noown="a claim ignores the claimant's own condition",
    anyowner='the partner can claim a leg too',
    twice='a leg is claimed twice',
    asset="the asset received need not be one of the account's",
    outasset="the asset given need not be one of the account's",
    nobit='the debited asset need not be the one given',
    short='the debit may be less than the value given',
    freeco='a leg note is output without the branch Leg',
    nokey="a leg need not take the deal's tag",
    noepoch="a leg need not be in the deal's epoch",
    lastblind="Last ignores the partner's condition",
    lasth='Last ignores the deadline',
    lastx='Last adds the value in the other asset',
    skipcut='the index of the first word skips cut parts',
    skipfund='the index of the first word skips deposits',
    anyplace='the leg need not be output 0',
    neg='values may be negative',
)
for tau in (60, 4):
    result = run(None, N, tau)
    print('tau', tau, result, flush=True)
    assert result[0] == 'clean'
for m in MUTANTS:
    result = run(m, N, 60)
    print(m, result, flush=True)
    assert result[0] != 'clean'

# byte-level device, relation check and recovery; tau = 256, 89-byte memo, balanced 4-round Feistel on 356-bit halves
H = lambda *a: blake2s(repr(a).encode()).digest()
b = 356
M = (1 << b) - 1
VER = (1, 2)
LIST = (0, 7, 9)
GRID = 2
MUT = None
f = lambda k, r, x: int.from_bytes(shake_256(repr((k, r, x)).encode()).digest(45), 'big') & M


def fe(k, m, inv=0):
    """The four-round Feistel permutation of the memo, or its inverse."""
    x = int.from_bytes(m, 'big')
    L, R = x >> b, x & M
    if not inv:
        for r in range(4):
            L, R = R, L ^ f(k, r, R)
    else:
        for r in (3, 2, 1, 0):
            L, R = R ^ f(k, r, L), L
    return (L << b | R).to_bytes(89, 'big')


def keys(seed, dl):
    nk, k, vk = H(seed, 'nk', dl), H(seed, 'k', dl), H(seed, 'vk', dl)
    return nk, k, vk, H('acct', nk, vk, dl[1], dl[2])  # dl = (index, s0, a*)


tg = lambda K, e, be, n: H('tag', K[0], K[3], e, be, n)
W = lambda k, z: H('w', k, z)
LOG = []


def offer(K, c, i, T):
    """Tag, commitment and salt for context c, side i and terms T."""
    s = H(K[1], 'salt', c, i, T)
    return tg(K, *c[3:6]), H('q', K[3], s), s


def dev_leg(seed, dl, net, e, be, n, i, T, o, cap, cls=80, ver=2):
    """All but seed and ver come from the host."""
    # H hashes the printed form of its arguments, so the device takes only the forms that recovery rebuilds
    is_tuple = lambda x, n: type(x) is tuple and len(x) == n
    if not (is_tuple(dl, 3) and is_tuple(o, 2) and is_tuple(T, 2) and is_tuple(T[1], 2)):
        return
    h, A = T
    if not (is_tuple(A[0], 2) and is_tuple(A[1], 2)) or any(type(x) is not bytes for x in o):
        return
    if any(type(x) is not int for x in (i, h, *dl, *A[0], *A[1])):
        return
    if not ((dl[0] in range(4) and dl[1] >= 0 and dl[1] % GRID == 0 and dl[2] in LIST) or MUT == 'nodesc'):
        return
    if not (
        i in (0, 1) and h >> 12 == e and all(a in (0, dl[2]) and (0 <= v < 1 << 40 or MUT == 'noamt') for a, v in A)
    ):
        return
    if not ((len(o[0]), len(o[1])) == (32, 32) or MUT == 'nolen'):
        return
    if o[0] in (bytes(32), b'\xff' * 32):  # the sentinels of the epoch tree
        return
    K = keys(seed, dl)
    c = (net, ver, K[3], e, be, n) + ((cls,) if MUT == 'class' and cls != 80 else ())
    k, q, s = offer(K, c, i, T)
    p = ((k, q), o)[:: 1 - 2 * i]
    blk = fe(
        (K[1], 'leg', c),
        (
            ((h & 4095) << 3 | i << 2 | (A[0][0] > 0) << 1 | (A[1][0] > 0)).to_bytes(2, 'big')
            + b''.join((v % (1 << 40)).to_bytes(5, 'big') for a, v in A)
            + o[0]
            + o[1]
        ).ljust(89, b'\0'),
    )
    cm = H('co', H('d', net, e, be, T, p), i, q)
    LOG.append((K[2], net, K[3], n, blk, cm))
    return dict(K=K, s0=dl[1], blk=blk, cm=cm, w=(T, p, i, s))


def rel(r, net, e, be, n):
    """Leg branch and signature at the true slot of the true chain; returns the row written to the ledger."""
    K = r['K']
    T, p, i, s = r['w']
    k = tg(K, e, be, n)
    if (
        r['s0'] <= e  # (R1): the walk starts in the account's first epoch
        and (K[2], net, K[3], n, r['blk'], r['cm']) in LOG
        and p[i] == (k, H('q', K[3], s))
        and r['cm'] == H('co', H('d', net, e, be, T, p), i, p[i][1])
    ):
        return k, r['blk'], W(k, r['cm'])


def rec(seed, net, e, be, n, led, closed):
    """Recovery at slot (e, n) of every admissible account."""
    for dl in it.product(range(4), range(0, e + 1, GRID), LIST):
        K = keys(seed, dl)
        k = tg(K, e, be, n)
        if k not in led:
            continue
        (_, blk, w), ht = led[k]
        for ver in VER * (len(blk) == 89):
            c = (net, ver, K[3], e, be, n)
            m = fe((K[1], 'leg', c), blk, 1)
            u = int.from_bytes(m[:2], 'big')
            h, i = e << 12 | u >> 3 & 4095, u >> 2 & 1
            A = (
                ((u >> 1 & 1) * dl[2], int.from_bytes(m[2:7], 'big')),
                ((u & 1) * dl[2], int.from_bytes(m[7:12], 'big')),
            )
            T = (h, A)
            o = (m[12:44], m[44:76])
            me = offer(K, c, i, T)[:2]
            d = H('d', net, e, be, T, (me, o)[:: 1 - 2 * i])
            if w != W(k, H('co', d, i, me[1])):
                continue
            r = led.get(o[0])
            if ht > h or (r is None and closed):
                return 'abort', A[i]
            if r is None:
                return 'open'
            return ('ok', A[1 - i]) if r[1] <= h and r[0][2] == W(o[0], H('co', d, 1 - i, o[1])) else ('abort', A[i])
        return 'not a leg'
    return 'not found'


e0 = 5 << 12
ch = ('net', 5, 'beta')
dA, dB = (1, 2, 7), (0, 4, 7)
T = (e0 + 9, ((0, 50), (7, 70)))
T2 = (e0 + 9, ((0, 50), (7, 1)))
KA, KB = keys('A', dA), keys('B', dB)
of = lambda K, n, i, T, ver=2: offer(K, ('net', ver, K[3], 5, 'beta', n), i, T)[:2]
ra = rel(dev_leg('A', dA, *ch, 3, 0, T, of(KB, 8, 1, T, 1), 1), *ch, 3)
rb = rel(dev_leg('B', dB, *ch, 8, 1, T, of(KA, 3, 0, T), 1, ver=1), *ch, 8)
rc = rel(dev_leg('B', dB, *ch, 8, 1, T2, of(KA, 3, 0, T), 1), *ch, 8)
nu = (rb[0], H('n')[:9], H('v'))
print('leg bytes: tag, memo, word', [len(x) for x in ra], '+6 encrypted debit, +1 flags, +32 state word')
for nm, l, cl in (
    ('both', [(ra, 1), (rb, 2)], 0),
    ('late', [(ra, 1), (rb, 10)], 0),
    ('null', [(ra, 1), (nu, 2)], 0),
    ('other terms', [(ra, 1), (rc, 2)], 0),
    ('open', [(ra, 1)], 0),
    ('closed', [(ra, 1)], 1),
):
    led = {r[0]: (r, e0 + t) for r, t in l}
    print('REC', nm, rec('A', *ch, 3, led, cl), rec('B', *ch, 8, led, cl))
o = of(KB, 8, 1, T)  # malicious host: every combination of altered inputs
cases = [
    [dA, (9, 2, 7), (1, 3, 7), (1, 2, 8), (1, 4, 9), (1, 2, 0), (1, 6, 7)],
    ['net', 'x'],
    [5, 6],
    ['beta', 'y'],
    [3, 4],
    [0, 1, 2],
    [
        T,
        (e0 + 5000, T[1]),
        (e0, ((0, 1 << 40), (7, 1))),
        (e0, ((0, 5), (8, 1))),
        (e0, ((0, 5), (0, 0))),
        (e0, ((9, 5), (0, -1))),
    ],
    [o, (o[0][:31], o[1]), (o[0] + b'x', o[1][:31])],
    [1],
    [80, 528, 'z'],
]
shapes = [(0, (T[0], T[1] + ((0, 1),)), o), (0, T, o + (b'',)), (False, T, o)]
print('a third amount, a third word, a side that is no integer:', [dev_leg('A', dA, *ch, 3, *x, 1) for x in shapes])
shapes = [((1, -GRID, 7), T, o), (dA + (0,), T, o), (list(dA), T, o), (dA, list(T), o), (dA, T, list(o))]
print(
    'a negative epoch, a fourth field, a list for a tuple:', [dev_leg('A', d, *ch, 3, 0, t, x, 1) for d, t, x in shapes]
)
shapes = [(dA, T + (0,)), (dA, ('h', T[1])), (dA, (T[0], ((0,), (7, 70)))), (dA, (T[0], 5)), ((1, 's', 7), T)]
print('terms and descriptors of other shapes:', [dev_leg('A', d, *ch, 3, 0, t, o, 1) for d, t in shapes])
for MUT in (None, 'class', 'nodesc', 'noamt', 'nolen'):
    n = dict(refused=0, unprovable=0, recovered=0, BURNT=0)
    LOG.clear()
    for x in it.product(*cases):
        r = dev_leg('A', *x)
        y = r and rel(r, *ch, 3)
        if not r:
            n['refused'] += 1
        elif not y:
            n['unprovable'] += 1
        elif rec('A', *ch, 3, {y[0]: (y, e0)}, 1) == ('abort', x[6][1][x[5]]):
            n['recovered'] += 1
        else:
            n['BURNT'] += 1
    print('HOST check off:', MUT, n)
    assert (n['BURNT'] == 0) == (MUT is None)
