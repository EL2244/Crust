#!/usr/bin/env python3
"""python3 runs.py honest | rules | time"""
import copy, sys, time
from multiprocessing import Pool
from scheme import *

rng = np.random.default_rng(1)
count = iter(range(10 ** 9))
fresh = lambda: H('fresh', next(count))
BIG = 2 ** 62


def party(S, extra=0, seed=None):
    seed = seed or fresh()
    key = keygen(S, seed)
    x, y = (int(v) for v in rng.integers(1, 2 ** 50, 2))
    a = advert(S, key['ex'], [('spend', key['ex']['ak'], x, fresh()), ('out', fresh(), y, fresh())], extra=extra)
    a.update(seed=seed, key=key, cheat=bool(extra))
    early(a)
    return a


def dev(a, stub=False):
    return lambda rq: device(a['seed'], rq, a['S'], (a['key'], a) if a['cheat'] else None, stub)


def prepare(ps, V=None, memo=0):
    ps = sorted(ps, key=lambda a: a['id'])
    V = sum(a['vw'] for a in ps) if V is None else V
    ro = [(a['adv'], a['pk']) for a in ps]
    return ps, ro, V, ('rules', 100 + memo, [('transparent', V)], [a['act'] for a in ps]), [first(a, ro, V) for a in ps]


def session(ps, V=None, stub=False):
    ps, ro, V, tx, posts = prepare(ps, V)
    ans = [answer(a, dev(a, stub is True or a is stub), ro, V, tx, {j: posts[j][i] for j in others(i, len(ps))}) for i, a in enumerate(ps)]
    return ps, finish(ps[0]['S'], ro, V, tx, posts, ans), ans, posts


def altered(c):
    def put(path, f):
        x = copy.deepcopy(c)
        x['advs'], x['pf'], x['tx'] = [list(a) for a in x['advs']], [list(p) for p in x['pf']], list(x['tx'])
        y = x
        for p in path[:-1]:
            y = y[p]
        y[path[-1]] = f(y[path[-1]])
        return x
    def bump(a):
        a.flat[rng.integers(a.size)] ^= 1
        return a
    inc = lambda w: (w + 1) % N
    values = [put(['V'], lambda v: v + 1), put(['tx', 1], lambda v: v + 1), put(['pf', 0, 0], bump), put(['pf', 0, 1], bump), put(['pf', 0, 2], bump),
              put(['u', 0], bump), put(['edges', (0, 1), 1], inc), put(['edges', (0, 1), 2], inc), put(['advs', 0, 1], inc), put(['pf'], lambda p: p[::-1])]
    shapes = [put(['u', 0], lambda a: a[:-1]), put(['advs', 0, 0], lambda a: a[:-1]), put(['Z'], lambda z: z + [0]), put(['pf', 0, 2], lambda a: a[:-1]),
              put(['edges'], lambda e: {**e, (1, 0): [0, 0, 0]}), put(['advs'], lambda a: a[::-1]),
              put(['edges', (0, 1)], lambda e: e[:-1]), put(['pf', 0], lambda p: p[:-1]), put(['advs', 0], lambda a: a[:-1])]
    return values, shapes


def honest():
    for law in 'GT':
        for k, n in ((2, 10), (3, 6), (5, 4)):
            S, ok, bad, shp = get(law, k), 0, [], []
            STAT.update(passes=0, kept=0, clips=0, M=0, len=[], ctr={})
            for _ in range(n):
                c = session([party(S) for _ in range(k)])[1]
                p = STAT['products']
                ok += verify(S, c)
                p = (STAT['products'] - p) // k
                ctr = dict(STAT['ctr'])
                v, s = altered(c)
                bad += [verify(S, x) for x in v]
                shp += [verify(S, x) for x in s]
                STAT['ctr'] = ctr
            L = np.array(STAT['len'])
            print(law, k, 'honest', ok, 'of', n, '| altered values', sum(bad), 'of', len(bad), '| altered shapes', sum(shp), 'of', len(shp),
                  '| passes', STAT['passes'], 'mean %.0f' % (STAT['passes'] / n / k), 'clips', STAT['clips'], 'largest M(S) %.1f' % STAT['M'],
                  '| last step passes', n * k, 'of', STAT['kept'], '| counter test', sum(STAT['ctr'].values()), 'of', len(STAT['ctr']),
                  '| proof bytes mean %.0f deviation %.0f cap %d' % (L.mean(), L.std(), S.cap), '| read per party %.0f' % read_bytes(S),
                  '| verifier products', p, flush=True)
            keys = [keygen(S, fresh())['ex'] for _ in range(5)]
            ad = [advert(S, keys[i % 5], [], fresh()) for i in range(50)]
            print('    link', sum(link(S, a['t'], a['ex']['t0'], a['s1']) for a in ad), 'of 50, wrong key',
                  sum(link(S, a['t'], keys[(i + 1) % 5]['t0'], a['s1']) for i, a in enumerate(ad)), 'of 50')
    for law in BASE:
        S, ok, bad, lk = get(law, 0), 0, 0, 0
        STAT.update(passes=0, kept=0, clips=0, M=0, len=[])
        for _ in range(30):
            seed, coin, msg = fresh(), fresh(), fresh()
            t, pf, n = sign(S, seed, coin, msg)
            pf = S.system(0).decode(S.system(0).encode(pf))
            ok += check(S, t, msg, pf)
            bad += check(S, t, fresh(), pf)
            for i in range(4):
                x = [y.copy() for y in (*pf, t)]
                x[i].flat[rng.integers(x[i].size)] ^= 1
                bad += check(S, x[3], msg, x[:3])
            ex = keygen(S, seed)['ex']
            lk += link(S, t, ex['t0'], advert(S, ex, [], coin)['s1'])
        L = np.array(STAT['len'])
        print('baseline', law, 'honest', ok, 'of 30 | altered', bad, 'of 150 | link', lk, 'of 30 | passes', STAT['passes'], 'clips', STAT['clips'],
              'largest M(S) %.1f' % STAT['M'], '| proof bytes mean %.0f deviation %.0f cap %d' % (L.mean(), L.std(), S.cap), '| key and proof', read_bytes(S))
    for k in (2, 3):
        ps, ro, V, tx, posts = prepare([party(get('G', k)) for _ in range(k)])
        rq = request(ps[-1], ro, V, tx, {j: posts[j][k - 1] for j in range(k - 1)})[0]
        def answered(tx, edges):
            try:
                return bool(dev(ps[-1], True)(rq[:7] + (tx, edges, rq[9])))
            except Refuse:
                return False
        short = [(tx[:3] + (tx[3][:-1],), rq[8]), (tx, rq[8][:-1]), (tx, [e[:-1] for e in rq[8]])]
        print('device G', k, 'whole request', int(answered(tx, rq[8])), 'of 1 | short lists', sum(answered(*x) for x in short), 'of', len(short))


def from_tags(S, a, b):
    x, y = chi(S, *a[:5])[0], chi(S, *b[:5])[0]
    return (a[5][0] - b[5][0]) * inv(x - y) % N if x != y else None


def t_list(law):
    S = get(law, 2)
    a = party(S)
    b = advert(S, a['ex'], [a['notes'][0], ('out', fresh(), a['notes'][1][2], fresh())])
    return from_tags(S, a['adv'], b['adv']) == a['v'] % N


def t_exact(law):
    S = get(law, 2)
    a = party(S)
    return from_tags(S, a['adv'], advert(S, a['ex'], a['notes'], host=b'other')['adv']) == a['v'] % N


def t_shift(law):
    S = get(law, 2)
    a = party(S)
    psi = np.rint(gmul(a['ex']['t0'][0]) / S.q - a['adv'][0][0] / S.p['kw'][0]).astype(np.int64)
    return (a['adv'][1] - phi(psi)) % N == a['v'] % N


def t_lab(law):
    S = get(law, 2)
    a, seen = party(S), []
    for _ in range(2):
        ps, c = session([a, party(S)], stub=True)[:2]
        i = [p is a for p in ps].index(True)
        x, Y = statements(S, c)[2:]
        seen.append((c['u'][i][0], x[0, 1], Y[i, 1 - i]))
    (u, x, y), (u2, x2, y2) = seen
    return (y - y2 + phi(np.rint((u2 - u) / S.p['rw'][0]).astype(np.int64))) * inv(x - x2) % N == a['v'] % N


def t_refuse(law):
    S = get(law, 2)
    ps, c = session([party(S), party(S)], stub=True)[:2]
    _, lab, x, Y = statements(S, c)
    dk = fresh()
    post = first(ps[0], [(ps[0]['adv'], ps[0]['pk']), (ps[1]['adv'], H('pk', dk))], c['V'])[1]
    return (Y[0, 1] - unseal(dk, lab, 0, 1, post)[0][0]) * inv(x[0, 1]) % N == ps[0]['v'] % N


def t_nc(law):
    S = get(law, 2)
    ps = sorted([party(S), party(S)], key=lambda a: a['id'])
    ps, c, ans, posts = session(ps, stub=ps[1])
    _, lab, x, Y = statements(S, c)
    ro, same = [(a['adv'], a['pk']) for a in ps], []
    for guess in (ps[1]['v'], ps[1]['v'] + 1, ps[1]['v'] + 2):
        post = lambda: seal(ps[0]['pk'], fresh(), lab, 1, 0, posts[1][0][0], [(Y[1, 0] - x[0, 1] * guess) % N])[0]
        same.append(all(answer(ps[0], dev(ps[0]), ro, c['V'], c['tx'], {1: post()})[2] == ans[0][2] for _ in range(2)))
    return same == [True, False, False]


def t_silent(law):
    S = get(law, 2)
    ps, ro, V, tx, posts = prepare([party(S), party(S)])
    advs = [x[0] for x in ro]
    lab = label(S, advs, V)[1]
    post = seal(ps[0]['pk'], fresh(), lab, 1, 0, posts[1][0][0], [0])[0]
    fail, true = answer(ps[0], None, ro, V, tx, {1: post}), answer(ps[0], dev(ps[0], True), ro, V, tx, {1: post})
    body = xor(fail[0], true[0]) if fail else true[0]
    Up, Y = unpack(S, 2, body[:-S.cap] + bytes(S.cap))[1]
    return (Y - Up) * inv(edge_x(S, advs, lab, V, 0, 1, posts[0][1][0], post[0], 0, Up)) % N == ps[0]['v'] % N


def quotient(z1, z0):
    with np.errstate(all='ignore'):
        return np.rint((np.fft.ifft(np.fft.fft(z1 * TW) / np.fft.fft(z0 * TW)) / TW).real)


def t_sets(law):
    p = SETS[law, 2]
    S = Set(dict(p, no_kernel=True, sz=0.1, B=10 ** 9))
    ps, ro, V, tx, posts = prepare([party(S), party(S)])
    pf = dev(ps[0])(request(ps[0], ro, V, tx, {1: posts[1][0]})[0])[2]
    return (quotient(pf[1], pf[0]) - ps[0]['s1'] == ps[0]['key']['s0']).all()


def t_coins(law):
    S = get(law, 2)
    ps, seen = [party(S), party(S)], []
    for n in range(30):
        ps, ro, V, tx, posts = prepare(ps, memo=n)
        pf = dev(ps[0])(request(ps[0], ro, V, tx, {1: posts[1][0]})[0])[2]
        if any((quotient(pf[1] - x[1], pf[0] - x[0]) - ps[0]['s1'] == ps[0]['key']['s0']).all() for x in seen):
            return True
        seen.append(pf)
    return False


def t_onekey(law):
    S = get(law, 2)
    t0, key = keygen(S, fresh())['ex']['t0'], keygen(S, fresh())
    t1 = (key['ex']['t0'] - t0) % S.q
    a = advert(S, key['ex'], [('spend', H('h', S.ap, t0), 1000, fresh()), ('spend', H('h', S.ap, t1), 1, fresh())])
    a.update(seed=None, key=key, cheat=True)
    early(a, [t0, t1]) or early(a)
    return verify(S, session([a, party(S)])[1])


def t_tags(law):
    S = get(law, 2)
    return verify(S, session([party(S, BIG), party(S)])[1])


def reopened(S, extra=0, sd=None):
    """cw holds the true words. The early proof gets integers with the bits that M_c reads, chosen after chi."""
    a = party(S, extra)
    t, o, _, gd, hp, _ = a['adv']
    sd, mu = sd or a['sd'], a['mu'][1:6]
    cw = S.cw(sd, a['v'], mu)
    c, w, carry = chi(S, t, o, cw, gd, hp), [], 0
    for x, y in zip(mu, c):
        up = (y * extra + carry) * inv(2 ** 139) % N
        w, carry = w + [x - carry + (up << 139)], up
    adv = (t, o, cw, gd, hp, [(x + y * a['vw']) % N for x, y in zip(mu, c)])
    a.update(sd=sd, w=w, adv=adv, id=H('id', S.name, adv), cheat=True)
    early(a)
    return a


def t_words(law):
    S = get(law, 2)
    return verify(S, session([reopened(S, BIG), party(S)])[1])


def t_seed(law):
    S = get(law, 2)
    return verify(S, session([reopened(S, sd=fresh() * 4), party(S)])[1])


def t_id(law):
    S = get(law, 2)
    a = reopened(S, BIG)
    early(dict(advert(S, a['ex'], a['notes'], b'again'), id=a['id']))
    return verify(S, session([a, party(S)])[1])


def t_act(law):
    S = get(law, 2)
    a = party(S)
    a.update(act=[fresh(), fresh()], cheat=True)
    early(a)
    return verify(S, session([a, party(S)])[1])


def t_link(law):
    S = get(law, 2)
    a = party(S)
    s1 = a['s1'].copy()
    s1[0, 0] += 8 * S.q
    return early(dict(a, s1=s1))


def t_count(law):
    S = get(law, 3)
    return verify(S, session([party(S), party(S)])[1])


def t_ranges(law):
    S = get(law, 2)
    a, b = party(S), party(S)
    ps, c = session([a, b], a['v'] + b['v'] + BIG, stub=a)[:2]
    i = [p is a for p in ps].index(True)
    if i == 0:    # the close carries the first party's Y: set it from the honest one
        c['edges'][0, 1][2] = (c['edges'][0, 1][2] + statements(S, c)[2][0, 1] * BIG) % N
    st = statement(S, c, i, *statements(S, c))
    mu = {r[0][0]: y for r, y in zip(*st[4:])}
    c['pf'][i] = S.system(2).forge_by_wrap(*st, {**mu, 0: 0}, rng)
    return verify(S, c)


def t_layout(law):
    S = get(law, 3)
    ps = [party(S) for _ in range(3)]
    c = session(ps, sum(a['v'] for a in ps) + BIG)[1]
    c['Z'].append(BIG)
    return verify(S, c)


def t_base(law):
    S = get(law, 0)
    t = advert(S, keygen(S, fresh())['ex'], [], fresh())['t']
    return check(S, t, b'm', S.system(0).forge_by_wrap(b'm', t, S.A, t, [], [], {}, rng))


TESTS = [('list', t_list, 10, 'value read: advert seed omits the list'), ('exact', t_exact, 10, 'value read: host builds differ'),
         ('shift', t_shift, 10, 'value read: no shift'), ('lab', t_lab, 10, 'value read: vectors omit the label'),
         ('refuse', t_refuse, 10, 'value read: first flow skips the key refusals'), ('nc', t_nc, 10, 'value read: no nonce, pass count repeats on two forged posts'),
         ('silent', t_silent, 10, 'value read: padded failure, then retry'), ('sets', t_sets, 3, 'key read: host chooses the set'),
         ('coins', t_coins, 2, 'key read: coins ignore the request, 30 answers'), ('onekey', t_onekey, 3, 'summed keys pass'),
         ('tags', t_tags, 3, 'mint: no tags'), ('chi', t_tags, 3, 'mint: tag challenge before key, offset and commitment'),
         ('count', t_count, 3, 'short roster accepted'), ('ranges', t_ranges, 3, 'mint: wrapped norms'),
         ('layout', t_layout, 3, 'mint: surplus summand'), ('ranges', t_base, 3, 'baseline forged: wrapped norms'),
         ('words', t_words, 3, 'mint: early proof takes words out of range'), ('seed', t_seed, 3, 'long seed accepted'),
         ('id', t_id, 3, 'mint: early proof of another advert'), ('act', t_act, 3, 'actions outside the list accepted'),
         ('link', t_link, 3, 'long shift accepted: wrapped norm')]


def rule(i, law):
    global rng, count
    rng, count = np.random.default_rng(i), iter(range(i << 20, 10 ** 9))
    name, f, n, text = TESTS[i]
    def run():
        try:
            return bool(f(law))
        except Refuse:
            return False
    OFF.add(name)
    off = sum(run() for _ in range(n))
    OFF.clear()
    return '%s %s | without %d with %d of %d' % (law, text, off, sum(run() for _ in range(n)), n)


def rules(only):
    print('\n'.join(Pool().starmap(rule, [(i, law) for i, t in enumerate(TESTS) for law in 'GT' if not only or t[0] in only], 1)))


def timing():
    for law in 'GT':
        for k in (2, 3, 5):
            S, T, V, P, n = get(law, k), [], [], [], {2: 30, 3: 20, 5: 12}[k]
            for _ in range(n):
                ps, ro, v, tx, posts = prepare([party(S) for _ in range(k)])
                def timed(a):
                    def f(rq):
                        t, p = time.process_time(), STAT['products']
                        r = dev(a)(rq)
                        T.append((time.process_time() - t, r[3]))
                        P.append(STAT['products'] - p)
                        return r
                    return f
                c = finish(S, ro, v, tx, posts, [answer(a, timed(a), ro, v, tx, {j: posts[j][i] for j in others(i, k)}) for i, a in enumerate(ps)])
                t = time.process_time()
                assert verify(S, c)
                V.append((time.process_time() - t) / k)
            T = np.array(T)
            print(law, k, 'device %.2f s, %.0f passes, %.0f products; verify %.3f s' % (*T.mean(0), np.mean(P), np.mean(V)),
                  '| %.1f ms a pass, %.2f s fixed' % tuple(np.polyfit(T[:, 1], T[:, 0], 1) * [1000, 1]), flush=True)
    for law in BASE:
        S, t = get(law, 0), time.process_time()
        sg = [sign(S, fresh(), b'', b'm') for _ in range(20)]
        t1 = time.process_time()
        assert all(check(S, x[0], b'm', x[1]) for x in sg)
        print('baseline', law, 'sign %.2f s, verify %.1f ms' % ((t1 - t) / 20, (time.process_time() - t1) * 50))


{'honest': honest, 'time': timing, 'rules': lambda: rules(sys.argv[2:])}[sys.argv[1]]()
