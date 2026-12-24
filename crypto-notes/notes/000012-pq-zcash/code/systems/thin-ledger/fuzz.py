#!/usr/bin/env python3
"""A model of the thin ledger at the level of statements, with ideal proofs and tiny tags.

The attacker is every host, prover, sealer and miner. prove() is the wallet's relation, and accept() is the seal with the
block rules. Units are pooled, and may be submitted late, twice or after a reorganization. A mutant weakens one rule.

A slot is (epoch, counter) or (epoch, counter, 'c', child). The walk half of a fact is (from, frontier, debits in asset 0,
debits in asset 1, hold), with hold (epoch, counter, k, B, settled), and its credit half is (p0, p1, credits in asset 0,
credits in asset 1). A ledger state S holds the epoch e, the beacons, the filed entries R, the credits cr as (owner, asset,
value, live, channel), the saved facts with their mask bit, the anchors, the pool, and the true outflow O of each account.
The chain starts with three credits and five open channels.

Usage: fuzz.py RUNS MUTANT_RUNS [mutant ...], for 12 * RUNS runs of the rules. It fails if a run of the rules shows a
violation or a mutant shows none.
"""

import hashlib, random, sys, copy, signal


def _t(*a):
    raise TimeoutError


signal.signal(signal.SIGVTALRM, _t)  # mutants only: skip runs whose fact closure explodes
RES = [(0, 0), (1, 2), (2, 2), (2, 1)]  # vouchers: (count, budget) for each code
A = 3  # accounts


class P:
    """The parameters of a run (mutant, tag bits, tags per epoch) and its random oracle."""

    def __init__(s, seed, mut=None, b=2, cap=99):
        s.seed, s.mut, s.b, s.m, s.cap = seed, mut, b, {}, cap

    def h(s, n, *x):
        if (n, x) not in s.m:
            s.m[n, x] = int.from_bytes(
                hashlib.blake2b(repr((s.seed, x)).encode(), digest_size=16).digest(), 'little'
            ) % (1 << n)
        return s.m[n, x]


key = lambda p, a, s, be: p.h(p.b, 'k', a, s, be)
pad = lambda p, a, s, be, nu: p.h(5, 'p', a, s, be, nu)


def read(p, a, s, be, r):
    """Entry (y,nu,fee) -> (cost in asset 0, cost in asset 1, voucher count, voucher budget, the bit that B.2 reserves for a second asset)."""
    z = r[0] ^ pad(p, a, s, be, r[1])
    D, bit = z & 3, z >> 2 & 1
    k, x = RES[z >> 3]
    return (r[2] + (0 if bit else D), D if bit else 0, k, x, bit)


def hit(p, w, o):
    """The walk half after a Hit that reads o."""
    f, (e, n), D0, D1, h = w
    kx = o[2] * o[3]
    sw = p.mut == 'kx-other-cost' and o[4]
    return (
        f,
        (e, n + 1),
        D0 + o[0] + (0 if sw else kx),
        D1 + o[1] + (kx if sw else 0),
        (e, n, o[2], o[3], 0) if o[2] else h,
    )


def absent(p, a, s, S, op):
    """Miss / Settle-missing read a directory record (K_e, beta_e) at index e."""
    e = s[0]
    m = p.mut
    if e >= S['e']:
        return m == op + '-open' and key(p, a, s, S['beta'][e]) not in S['R'][e]
    c = [(S['beta'][e], e)]
    if m == op + '-free-beta':
        c.append(('free', e))
    if m == 'nk-unbound':
        c.append(((S['beta'][e], 'nk2'), e))
    if m == 'dir-wrong-epoch':
        c += [(S['beta'][e], y) for y in range(S['e'])]
    return any(key(p, a, s, be) not in list(S['R'][y])[: p.cap] for be, y in c)  # K_y holds cap keys


def steps(p, a, w, S):
    """The walk halves that one Hit, Miss or Settle reaches from w."""
    f, s, D0, D1, h = w
    e, n = s
    now = S['e']
    out = []
    if e <= now:
        be = S['beta'][e]
        rs = S['R'][e].get(key(p, a, s, be), ())
        for r in rs:
            out.append(hit(p, w, read(p, a, s, be, r)))
            if p.mut == 'skip-own' and e < now:
                out.append((f, (e + 1, n), D0, D1, h))
        if absent(p, a, s, S, 'miss'):
            out.append((f, (e + 1, n), D0, D1, h))
    if h and h[4] < h[2] and h[0] <= now:
        cs = (h[0], h[1], 'c', h[4])
        be = S['beta'][h[0]]
        rs = S['R'][h[0]].get(key(p, a, cs, be), ())
        h2 = h[:4] + (h[4] + 1,)
        for r in rs:
            o = read(p, a, cs, be, r)
            out.append((f, s, D0 - h[3] + min(h[3], o[0]), D1, h2))
        if absent(p, a, cs, S, 'settle'):
            out.append((f, s, D0 - h[3], D1, h2))
    return out


G0 = (0, 0)


def facts(p, a, S, load=True):
    """Closure under Init anywhere, Load, steps, Join, Claim."""
    W = {(s, s, 0, 0, None) for s in [(e, n) for e in range(S['e'] + 1) for n in range(5)]}
    C = {(q, q, 0, 0) for q in range(len(S['cr']) + 1)}
    for b, w, c, mask in (S['words'] if load else ()):
        if (b == a or p.mut == 'load-foreign') and (mask or p.mut == 'cut-mask-unread'):
            W.add(w)
            C.add(c)
    while 1:
        st = list(W)
        while st:
            for g in steps(p, a, st.pop(), S):
                if g not in W and g[1][1] <= 12:
                    W.add(g)
                    st.append(g)
        by = {}
        for w in W:
            by.setdefault(w[0], []).append(w)
        new = {
            (G0, g[1], w[2] + g[2], w[3] + g[3], hh) for w in by[G0] for g in by.get(w[1], ()) for hh in (w[4], g[4])
        }
        if p.mut == 'split-hold':
            new |= {w[:4] + (g[4],) for w in by[G0] for g in by[G0] if g[1] == w[1] and w[2] > -3}
        if p.mut == 'join-gap':
            new |= {(G0,) + g[1:] for g in by.get((0, 1), ())}
        new = {w for w in new if -6 < w[2] < 45 and w[3] < 20}
        if new <= W:
            break
        W |= new
    while 1:
        new = set()
        for c in C:
            for q, (b, t, v, live, ch) in enumerate(S['cr']):
                if (
                    b == a
                    and (live or p.mut == 'claim-dead')
                    and (q >= c[1] or (p.mut == 'claim-twice' and c[2] + c[3] < 25))
                ):
                    new.add((c[0], q + 1, c[2] + (0 if t else v), c[3] + (v if t else 0)))
            for d in C:
                if c[1] <= d[0] or (p.mut == 'join-overlap' and c[0] <= d[0] and c[2] + d[2] + c[3] + d[3] < 28):
                    new.add((c[0], d[1], c[2] + d[2], c[3] + d[3]))
        best = {}
        for c in C | {c for c in new if c[2] + c[3] < 60}:  # best per range
            k = c[:2]
            o = best.get(k)
            best[k] = c if not o or c[2] + c[3] > o[2] + o[3] else o
        n2 = set(best.values())
        if n2 == C:
            break
        C = n2
    W = {w for w in W if w[0] == G0 or p.mut == 'free-genesis'}
    return W, max(C, key=lambda c: (c[2] + c[3], -c[1]))


def prove(p, rng, S, F, a, zin, fee, grp):
    """One random valid pay leaf at anchor S."""
    W, c = F[a]
    m = p.mut
    opts = []
    C0 = c[2] + (zin[2] if zin and not zin[1] else 0)
    C1 = c[3] + (zin[2] if zin and zin[1] else 0)
    fake = rng.random() < 0.05  # a port nobody proved: the leaf takes it, the seal must refuse
    if fake:
        C0 += 9
    for w in W:
        e, n = w[1]
        for ep in (S['e'], S['e'] + 1):
            if e == ep:
                opts.append((w, (e, n), None, ep))
            if e == ep - 1:
                opts.append((w, (ep, n), key(p, a, w[1], S['beta'][e]), ep))
            if m == 'late-file' and e == ep - 1:
                opts.append((w, (e, n), None, e))
        h = w[4]
        if h and (h[0] == S['e'] or m == 'child-late'):
            for i in range(h[2] + (m == 'child-range')):
                opts.append((w, (h[0], h[1], 'c', i), None, h[0]))
    if rng.random() < 0.8:
        opts = [o for o in opts if o[3] <= S['e'] and (o[2] is None or o[2] not in S['R'][o[3] - 1] or m == 'no-back')]
    if rng.random() < 0.3:
        opts = [o for o in opts if len(o[1]) == 4] or opts
    rng.shuffle(opts)
    if rng.random() < 0.5:
        opts.sort(
            key=lambda o: (-len(o[1]) if rng.random() < 0.3 else 0, o[0][2] + o[0][3] - 3 * o[1][0] - 3 * o[1][1])
        )
    for w, s, back, ep in opts[:30]:
        be = S['beta'][ep] if m != 'free-beta' else rng.random()
        if rng.random() < 0.85 and key(p, a, s, be) in S['R'].get(ep, {}) and m != 'no-unique':
            continue
        for D in rng.choice([(3, 2, 1, 0), (1, 0), (2, 0)]):
            ch = len(s) == 4
            bit = 0 if ch and m != 'child-asset' else rng.random() < 0.3
            code = 0 if ch else rng.choice([0, 0, 1, 2, 3])
            k, x = RES[code]
            o = (fee + (0 if bit else D), D if bit else 0, k, x, bit)
            if ch:
                if not ((C0 >= w[2] and C1 >= w[3]) or m == 'child-nosolv') or (o[0] > w[4][3] and m != 'child-budget'):
                    continue
                post = (w[0], w[1], w[2] - w[4][3] + o[0], w[3], w[4][:4] + (s[3] + 1,)) if s[3] == w[4][4] else w
            else:
                post = hit(p, (w[0], s) + w[2:], o)
                if C0 < post[2] or C1 < post[3]:
                    continue
            pub = D if (not bit or m == 'asset-pub') and rng.random() < 0.25 else 0
            to = grp if grp is not None else rng.randrange(A)
            chn = (a, to)
            if D - pub > 0 and to != a and chn not in S['car'] and m != 'no-carrier':
                continue
            nu = (to, D, pub)
            z = D | bit << 2 | code << 3
            cc = c if not (zin and m == 'assumed-exported') else (c[0], c[1], C0, C1)
            out = (to, int(bit), D - pub, chn)
            eff = (z, fee, out, pub, rng.random())
            return dict(
                mode='pay',
                a=a,
                e=ep,
                be=be,
                an=S['id'],
                key=key(p, a, s, be),
                rec=(z ^ pad(p, a, s, be, nu), nu),
                back=back,
                out=out,
                pub=pub,
                word=(a, post, cc),
                fake=fake,
                bf=fee + (rng.random() < 0.05),
                bp=pub + (rng.random() < 0.05),
                zin=zin,
                eff=eff,
                nonce=(a, s[1], s[3] + 1 if ch else 0),
                cost=o,
                fee=fee,
                w=0,
                car=chn if D == 0 and to != a else None,
            )


def accept(p, S, U, rng, cut):
    """U = unit, cut = set of parts the miner cuts; returns new state or None."""
    m = p.mut
    T = copy.deepcopy(S)
    e = S['e']
    if cut and len(cut) < len(U) and m != 'cut-partial':
        return
    for i, x in enumerate(U):  # seal
        if x['an'] not in S['anc'] and m != 'anchor-unchecked':
            return
        if x['mode'] == 'work' and m not in ('work-in-group', 'work-active'):
            return
        if x.get('gam', 0) != (tuple(y['eff'] for y in U) if len(U) > 1 else 0) and m != 'group-cut':
            return
        if x['mode'] != 'pay':
            continue
        if x['fake'] and m != 'port-unchecked':
            return
        if x['bf'] != x['fee'] and m != 'fee-high-unbound':
            return
        if x['bp'] != x['pub'] and m != 'pub-unbound':
            return
        if x['e'] != e and m not in ('no-epoch', 'late-file', 'child-late'):
            return
        if x['be'] != S['beta'].get(x['e']) and m not in ('free-beta', 'anchor-unchecked'):
            return
        if x['zin'] and m != 'assumed-unlinked' and (i < 1 or x['zin'] != U[i - 1]['out']):
            return
    paid = 0
    items = 0
    for i, x in enumerate(U):  # block rules
        dead = i in cut
        o = x['out']
        if x.get('word'):
            T['words'].append(x['word'] + (not dead,))
        if o:
            T['cr'].append(o[:3] + (not dead or m == 'cut-credits-live', o[3]))
        if dead:
            if x.get('car') and m == 'cut-carrier-live':
                T['car'].add(x['car'])
            continue
        items += 1 + x['w']
        paid += x.get('bf', x['fee'])
        if x['mode'] == 'fund':
            if x['x'] in T['X'] and m != 'x-twice':
                return
            if x['x'] not in T['X']:
                T['pool'] += x['v']
            T['X'].add(x['x'])
        if x['mode'] != 'pay':
            continue
        fe = e if m == 'no-epoch' else x['e']
        a = x['a']
        if x['back'] is not None and x['back'] in S['R'].get(e - 1, {}) and m != 'no-back':
            return
        if x['key'] in T['R'][fe] and m != 'no-unique':
            return
        if len(T['R'][fe]) >= p.cap and m != 'no-cap':
            return
        T['R'][fe][x['key']] = T['R'][fe].get(x['key'], ()) + (x['rec'] + (x['bf'],),)
        T['pool'] -= x['bf'] + x['bp']
        T['O'][a][0] += x['bf'] + x['bp']
        T['O'][a][o[1]] += o[2]
        if x['car']:
            T['car'].add(x['car'])
            T['blob'] |= set() if m == 'carrier-no-memo' else {x['car']}
        T['cost'][a][0] += x['cost'][0]
        T['cost'][a][1] += x['cost'][1]
        if x['nonce'] in T['ex']:
            T['err'] = 'REPLAY'
        T['ex'].add(x['nonce'])
        if x.get('gam') and not all(
            any(y['eff'] == f and y['out'] == f[2] and k not in cut for k, y in enumerate(U)) for f in x['gam']
        ):
            T['err'] = 'GROUP-SPLIT'
    if paid < items:
        return  # minimum fee
    return T


def check(S):
    """The violation that a ledger state shows, if any."""
    if S.get('err'):
        return S['err']
    for t in (0, 1):
        cr = [sum(c[2] for c in S['cr'] if c[0] == a and c[1] == t and c[3]) for a in range(A)]
        if any(S['O'][a][t] > cr[a] for a in range(A)):
            return 'INSOLVENT'
        if sum(cr) - sum(o[t] for o in S['O']) > (S['iss'] if t else S['pool']):
            return 'MINT'
    if any(c[3] and c[2] and c[4] and c[4][0] != c[4][1] and c[4] not in S['blob'] for c in S['cr']):
        return 'PAYEE-CANNOT-RECOVER'


def run(seed, T=30, stat=None, **kw):
    """T random steps: a new epoch, a reorganization, or a unit that is proved, pooled and filed or cut."""
    p = P(seed, **kw)
    rng = random.Random(seed)
    m = p.mut
    ids = iter(range(1, 999))
    S = dict(
        e=0,
        id=0,
        anc={0},
        beta={0: 'g', 1: 0},
        R={0: {}, 1: {}},
        cr=[(0, 0, 11, True, None), (1, 0, 7, True, None), (1, 1, 3, True, None)],
        words=[],
        pool=18,
        iss=3,
        X=set(),
        O=[[0, 0] for _ in range(A)],
        cost=[[0, 0] for _ in range(A)],
        ex=set(),
        car={(0, 1), (1, 0), (1, 2), (0, 2), (2, 0)},
        blob={(0, 1), (1, 0), (1, 2), (0, 2), (2, 0)},
    )
    ch = [S]
    pool = []

    def push(N):
        N['id'] = next(ids)
        N['anc'] = N['anc'] | {N['id']}
        ch.append(N)

    for t in range(T):
        S = ch[-1]
        u = rng.random()
        if u < 0.08 and S['e'] < 3:
            N = copy.deepcopy(S)
            N['e'] += 1
            push(N)
            N['beta'][N['e'] + 1] = N['id']
            N['R'][N['e'] + 1] = {}
            continue
        if u < 0.13 and len(ch) > 2:
            del ch[-rng.choice([1, 2]) :]
            stat and stat.update({'reorg': stat.get('reorg', 0) + 1})
            continue
        if u < 0.3 and pool:
            U = rng.choice(pool)
            if m == 'group-cut':
                U = U[:1]
        else:
            F = [facts(p, a, S) for a in range(A)]
            v = rng.random()
            fund = lambda: dict(
                mode='fund',
                x=rng.randrange(3),
                v=2,
                out=(rng.randrange(A), int(m == 'fund-asset'), 2, None),
                an=S['id'],
                fee=1,
                w=0,
                zin=None,
            )
            if v < 0.08:
                U = [fund()]
                U[0]['eff'] = (0, 0, U[0]['out'])
            elif v < 0.14:
                a = rng.randrange(A)
                U = [
                    dict(
                        mode='work',
                        an=S['id'],
                        fee=int(m == 'work-active'),
                        w=0,
                        out=(a, 0, 3, None) if m == 'work-active' else None,
                        eff=0,
                    )
                ]
            elif v < 0.55:
                w = rng.random() < 0.2
                U = [
                    prove(
                        p,
                        rng,
                        S,
                        F,
                        rng.randrange(A),
                        (0, 0, 3, None) if m == 'assumed-unlinked' else None,
                        1 + w,
                        None,
                    )
                ]
                if U[0]:
                    U[0]['w'] = int(w)
            else:
                n = rng.choice([2, 2, 3])
                acc = rng.sample(range(A), n) if rng.random() < 0.7 else [rng.randrange(A) for _ in range(n)]
                U = []
                sp = rng.choice([0, 0, n - 1])
                z = rng.random() < 0.5
                for i in range(n):
                    zi = U[i - 1]['out'] if z and i and U[i - 1]['out'] else None
                    if zi and zi[0] != acc[i]:
                        zi = None
                    x = prove(p, rng, S, F, acc[i], zi, n if i == sp else rng.choice([0, 0, 1]), acc[(i + 1) % n])
                    if x and i and rng.random() < 0.15:
                        x = fund()
                        x['eff'] = (0, 0, x['out'], rng.random())
                    if x and i and m == 'work-in-group':
                        x = dict(mode='work', an=S['id'], fee=0, w=0, out=None, eff=x['eff'])
                    if not x:
                        U = [None]
                        break
                    U.append(x)
                if U[0]:
                    for x in U:
                        x['gam'] = tuple(y['eff'] for y in U)
            if not U[0]:
                continue
            pool.append(U)
            if rng.random() < 0.3:
                continue
        q = rng.random()
        cut = set(range(len(U))) if q < 0.15 else {rng.randrange(len(U))} if q < 0.22 else set()
        N = accept(p, S, U, rng, cut)
        if N is None and not cut and q < 0.6:
            cut = set(range(len(U)))
            N = accept(p, S, U, rng, cut)  # conflict: cut, do not reseal
        if N is None:
            continue
        push(N)
        r = check(N)
        if stat is not None:
            for k, c in (
                ('unit', not cut),
                ('group', len(U) > 1 and not cut),
                ('cut', cut),
                ('child', not cut and any(x.get('nonce', (0, 0, 0))[2] for x in U)),
                ('back', not cut and any(x.get('back') is not None for x in U)),
                ('assumed', not cut and any(x.get('zin') for x in U)),
                ('fund', not cut and any(x['mode'] == 'fund' for x in U)),
            ):
                stat[k] = stat.get(k, 0) + int(bool(c))
        if r:
            return r
    if p.b >= 40:  # wide tags meet no foreign record: replay with no cached word gives exact balances
        S = copy.deepcopy(ch[-1])
        S['e'] += 1
        S['beta'][S['e'] + 1] = -1
        for a in range(A):
            W, c = facts(p, a, S, False)
            E = [w for w in W if w[1][0] == S['e']]
            if not E:
                continue
            if [min(w[2] for w in E), min(w[3] for w in E)] != S['cost'][a] or c[2] + c[3] != sum(
                x[2] for x in S['cr'] if x[0] == a and x[3]
            ):
                return 'REPLAY-INEXACT'


MUT = '''
miss-free-beta settle-free-beta dir-wrong-epoch nk-unbound fee-high-unbound no-cap cut-mask-unread cut-partial
cut-credits-live cut-carrier-live x-twice asset-pub fund-asset kx-other-cost work-in-group work-active no-epoch
free-beta no-back pub-unbound port-unchecked group-cut no-carrier carrier-no-memo anchor-unchecked claim-twice claim-dead
join-overlap join-gap split-hold load-foreign assumed-exported assumed-unlinked no-unique miss-open late-file
skip-own settle-open child-late child-nosolv child-range child-budget child-asset free-genesis
'''.split()


def job(x):
    k, kw, lo, N = x
    if k == 'SOUND':
        bad = {}
        st = {}
        for i in range(lo, lo + N):
            r = run(i, stat=st, **kw)
            if r:
                bad[r] = bad.get(r, []) + [i]
        return k, kw, f'seeds {lo} to {lo + N - 1}', 'violations', bad, st
    weak = None  # prefer a supply or authority violation to an inexact replay
    for i in range(N):
        for k2 in (dict(b=40), dict(b=40, cap=3), dict(b=4), dict(b=2)):
            signal.setitimer(signal.ITIMER_VIRTUAL, 2)
            try:
                r = run(i, mut=kw, **k2)
            except TimeoutError:
                r = None
            signal.setitimer(signal.ITIMER_VIRTUAL, 0)
            if r == 'REPLAY-INEXACT':
                weak = weak or (k, kw, r, 'run', i, k2)
            elif r:
                return k, kw, r, 'run', i, k2
        if weak and i >= 150:
            break
    return weak or (k, kw, 'NOT BROKEN', N)


if __name__ == '__main__':
    from multiprocessing import Pool

    N, M = (int(sys.argv[1]), int(sys.argv[2])) if len(sys.argv) > 2 else (400, 1500)
    Jb = [
        ('SOUND', dict(b=b, cap=c), lo * N, N)
        for b, c in ((1, 99), (2, 99), (3, 4), (5, 99), (40, 4), (40, 99))
        for lo in (0, 1)
    ] + [('MUT', m, 0, M) for m in (sys.argv[3:] or MUT)]
    failed = False
    with Pool() as q:
        for r in q.imap(job, Jb):
            print(*r, flush=True)
            failed |= bool(r[4]) if r[0] == 'SOUND' else r[2] == 'NOT BROKEN'
    sys.exit(failed)
