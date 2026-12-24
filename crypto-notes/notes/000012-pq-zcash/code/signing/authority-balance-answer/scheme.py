"""Key, advert, first flow, request, device, lock and verifier. The KEM and the early proof are ideal tables."""

from functools import lru_cache
import numpy as np
from proof import *
from sets import *

EARLY, KEM = {}, {}
BUILD = b'build-a'
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))
TW = np.exp(1j * np.pi * np.arange(d) / d)


class Refuse(Exception):
    pass


def need(c):
    if not c:
        raise Refuse


@lru_cache(None)
def setup(law, q, n, M):
    lib.seed(H('ap', law, q, n, M))
    A, A2 = below(q, (M, n, d)), below(q, (M2, n, d))
    return A, A2, np.ascontiguousarray(A2.transpose(1, 0, 2))


class Set:
    def __init__(s, p):
        s.p, s.k, s.q, s.cap = p, p['k'], p['q'], None
        s.ap = (p['law'], p['q'], p['n'], p['M'])
        s.name = H('pp', sorted(p.items(), key=str))
        s.A, s.A2, s.A2T = setup(*s.ap)
        s.key = [(p['kw'], True, True)] * p['words'] + [(p['kp'], False, True)] * (p['M'] - p['words'])
        s.Mc = [int.from_bytes(H('Mc', s.name, i, n=158), 'little') for i in range(52 + 5 * 139)]
        s.sys = {}
        s.cap = s.system(s.k).cap

    def roster_types(s, k):
        p = s.p
        return (
            [(p['rw'], True, False)] + [(p['rp'], False, False)] * 2
            if s.k == 2
            else [(p['rw'], True, False)] * (2 * k - 2)
        )

    def system(s, k):
        if k not in s.sys:
            s.sys[k] = System(s.p, s.name, s.key + (s.roster_types(k) if k else []), s.cap)
        return s.sys[k]

    def short(s):
        p = s.p
        x = gauss((p['n'], d), SIGMA) if p['law'] == 'G' else below(3, (p['n'], d)) - 1
        return x, gauss((p['M'], d), SIGMA), gauss((M2, d), SIGMA)

    def cw(s, sd, v, w):
        x, y = v + 2**51 + sum(a << 52 + 139 * i for i, a in enumerate(w)), int.from_bytes(H('G', sd, n=158), 'little')
        for i, c in enumerate(s.Mc):
            y ^= c if x >> i & 1 else 0
        return y


@lru_cache(None)
def get(law, k):
    return Set(SETS[law, k] if k else BASE[law])


def keygen(S, seed, account=0):
    lib.seed(H('key', seed, S.ap, account))
    s0, e0, e0p = S.short()
    t0 = (mv(S.A, s0) + e0) % S.q
    ex = dict(
        t0=t0,
        t0p=(mv(S.A2, s0) + e0p) % S.q if S.k else None,
        hk=H('hk', seed, S.ap, account),
        nk=H('nk', seed, S.ap, account),
        ak=H('h', S.ap, t0),
    )
    return dict(s0=s0, e0=e0, e0p=e0p, ck=H('ck', seed, S.ap, account), ex=ex)


# a note action is (type, address, value, randomness); spends show a nullifier and outputs a commitment
cm = lambda a: H('cm', a[1:])
listing = lambda notes: [(i, a[0], cm(a)) for i, a in enumerate(notes)]
actions = lambda nk, notes: [H('nf', nk, cm(a)) if a[0] == 'spend' else cm(a) for a in notes]
net = lambda notes: sum(a[2] if a[0] == 'spend' else -a[2] for a in notes)


def chi(S, t, o, cw, gd, hp):
    return words('chi', S.name, gd, hp, n=5) if 'chi' in OFF else words('chi', S.name, t, o, cw, gd, hp, n=5)


def advert(S, ex, notes, coin=b'', host=b'', extra=0):
    """extra is zero for honest hosts; a cheating host hides v + extra in the offset."""
    v, G = net(notes), listing(notes)
    xi = H('xi', ex['hk'], S.name, ex['ak'], v, [] if 'list' in OFF else G, coin)
    sub = lambda *x, n=32: H('k', S.name, ex['ak'], xi, *x, n=n)
    lib.seed(sub('short'))
    s1, e1, e1p = S.short()
    if 'shift' in OFF:
        s1 = 0 * s1
    r = words('k', S.name, ex['ak'], xi, 'r', n=S.p['words']) + [None] * (S.p['M'] - S.p['words'])
    rows = [post_row(S.q, t[0], b, x) for t, b, x in zip(S.key, ex['t0'] + mv(S.A, s1) + e1, r)]
    a = dict(
        S=S,
        ex=ex,
        notes=notes,
        coin=coin,
        xi=xi,
        v=v,
        vw=v + extra,
        s1=s1,
        e1=e1,
        e1p=e1p,
        r=r,
        t=np.array([x[0] for x in rows]),
        that=np.array([x[1] for x in rows]),
        mu=[x[2] for x in rows],
    )
    if not S.k:
        return a
    sd, salt, lk = sub('sd', n=24), sub('salt'), sub('lk')
    dk = sub('kem', host if 'exact' in OFF else b'')
    pk, gd, o, w = H('pk', dk), H('h', salt, G), (v + extra - a['mu'][0]) % N, a['mu'][1:6]
    hp = H('hpk', pk)
    if extra:
        w = [(x + c * extra) % N for x, c in zip(w, chi(S, a['t'], o, S.cw(sd, v, w), gd, hp))]
    cw = S.cw(sd, v, w)
    adv = (a['t'], o, cw, gd, hp, [(x + c * v) % N for x, c in zip(w, chi(S, a['t'], o, cw, gd, hp))])
    a.update(sd=sd, salt=salt, lk=lk, dk=dk, pk=pk, w=w, adv=adv, id=H('id', S.name, adv), act=actions(ex['nk'], notes))
    return a


def link(S, t, t0, s1):
    if s1.shape != (S.p['n'], d) or s1.dtype != np.int64:
        return False
    if int((s1.astype(np.int64 if 'link' in OFF else object) ** 2).sum()) > S.p['bs'] ** 2:
        return False
    b = (t0 + mv(S.A, s1)) % S.q
    b[: S.p['words']] = gmul(b[: S.p['words']])
    D = np.array([[x[0][0]] for x in S.key])
    res = ((2 * S.q * t + D) // (2 * D) - b + S.q // 2) % S.q - S.q // 2
    return int((res.astype(object) ** 2).sum()) <= S.p['br'] ** 2


def early(a, keys=None):
    """Ideal early proof: checks the four relations on the witness and records the public actions under id."""
    S, (t, o, cw, gd, hp, tag), keys = a['S'], a['adv'], keys or [a['ex']['t0']]
    v = net(a['notes'])
    ok = gd == H('h', a['salt'], listing(a['notes'])) and -(2**51) <= v < 2**51 and cw == S.cw(a['sd'], v, a['w'])
    ok = ok and ('act' in OFF or a['act'] == actions(a['ex']['nk'], a['notes']))
    ok = ok and ('seed' in OFF or isinstance(a['sd'], bytes) and len(a['sd']) == 24)
    ok = ok and ('words' in OFF or len(a['w']) == 5 and all(0 <= x < N for x in a['w']))
    ok = ok and tag == [(x + c * v) % N for x, c in zip(a['w'], chi(S, t, o, cw, gd, hp))]
    ok = ok and (len(keys) == 1 or 'onekey' in OFF) and link(S, t, sum(keys), a['s1'])
    ok = ok and all(x[1] in [H('h', S.ap, k) for k in keys] for x in a['notes'] if x[0] == 'spend' and x[2])
    if ok:
        EARLY[a['id'] if 'id' in OFF else H('id', S.name, a['adv'])] = a['act']
    return ok


def canonical(S, adv):
    if len(adv) != 6:
        return False
    t, o, cw, gd, hp, tag = adv
    D = np.array([[x[0][0]] for x in S.key])
    return (
        t.shape == (len(D), d)
        and (t >= 0).all()
        and (t < D).all()
        and len(tag) == 5
        and all(0 <= x < N for x in [o] + tag)
        and 0 <= cw < 2**1264
        and len(gd) == len(hp) == 32
    )


def label(S, advs, V):
    ids = [H('id', S.name, x) for x in advs]
    need(len(ids) == S.k or 'count' in OFF and 2 <= len(ids) <= S.k)
    need(all(canonical(S, x) for x in advs) and all(x < y for x, y in zip(ids, ids[1:])) and abs(V) < 2**63)
    return ids, H('lab', S.name, ids, V if S.k == 2 else None)


def refusals(a, roster, V, first=False):
    S = a['S']
    ids, lab = label(S, [x[0] for x in roster], V)
    if not (first and 'refuse' in OFF):
        need(all(H('hpk', pk) == x[4] for x, pk in roster))
        need(len({x[0].tobytes() for x, _ in roster}) == len({pk for _, pk in roster}) == len(roster))
    need(a['id'] in ids)
    return ids.index(a['id']), lab


def digits(S, id, lab, nl):
    for ctr in range(256):
        lib.seed(H('row', S.name, id, b'' if 'lab' in OFF else lab, ctr))
        x, th = below(S.q, (nl, N2, d)) - S.q // 2, []
        for _ in range(18):
            th.append((x + 1) % 3 - 1)
            x = (x - th[-1]) // 3
        th = np.stack(th, 2).reshape(nl, M2, d)
        top = np.linalg.svd(np.fft.fft(th * TW)[..., 1 : d // 2 + 1].transpose(2, 0, 1), compute_uv=False).max()
        STAT.setdefault('ctr', {})[id, lab, ctr] = ok = top**2 <= lam_star(S.p['nl']) * (1 - 1e-9)
        if ok:
            return th
    raise Refuse


def roster_rows(a, lab, i, k):
    S = a['S']
    ty = S.roster_types(k)
    th = digits(S, a['id'], lab, len(ty))
    lib.seed(H('k', S.name, a['ex']['ak'], a['xi'], lab))
    e2 = gauss((len(ty), d), SIGMA2)
    r = [x if t[1] else None for x, t in zip(words('k', S.name, a['ex']['ak'], a['xi'], lab, 'r', n=len(ty)), ty)]
    tp = (a['ex']['t0p'] + mv(S.A2, a['s1']) + a['e1p']) % S.q
    rows = [post_row(S.q, t[0], b, x) for t, b, x in zip(ty, mv(th, tp) + e2, r)]
    u = np.array([x[0] for x in rows])
    return dict(
        th=th,
        e2=e2,
        r=r,
        u=u,
        that=np.array([x[1] for x in rows]),
        mu=[x[2] for x in rows],
        dg=H('dg', S.name, a['adv'], lab, i, u),
    )


vectors = lambda S, th: np.concatenate([S.A, np.array([mv(S.A2T, t) % S.q for t in th])])
others = lambda i, k: [j for j in range(k) if j != i]
pads = lambda S, R, pos: [0, R['mu'][0]] if S.k == 2 else R['mu'][2 * pos : 2 * pos + 2]


def seal(pk, coins, lab, i, j, dg, w):
    ct, kk = H('ct', pk, coins), H('kk', pk, coins)
    KEM[pk, ct] = kk
    rest = (dg, ct, [(x + y) % N for x, y in zip(w, words('edge', kk, ct, lab, i, j, 'pad', n=len(w)))])
    return rest + (H('edge', kk, ct, lab, i, j, 'mac', rest),), kk


def unseal(dk, lab, i, j, post):
    kk = KEM.get((H('pk', dk), post[1]), H('reject', dk, post[1]))
    need(post[3] == H('edge', kk, post[1], lab, i, j, 'mac', post[:3]))
    return [(x - y) % N for x, y in zip(post[2], words('edge', kk, post[1], lab, i, j, 'pad', n=len(post[2])))], kk


def first(a, roster, V, full=False):
    S, k = a['S'], len(roster)
    i, lab = refusals(a, roster, V, not full)
    R = roster_rows(a, lab, i, k)
    out = {
        j: seal(roster[j][1], H('prf', a['lk'], lab, j, roster[j][1]), lab, i, j, R['dg'], pads(S, R, n)[S.k == 2 :])
        for n, j in enumerate(others(i, k))
    }
    return (i, lab, R, out) if full else {j: x[0] for j, x in out.items()}


def edge_x(S, advs, lab, V, i, j, di, dj, P, Y):
    (i, di), (j, dj) = sorted([(i, di), (j, dj)])
    return words('x', S.name, i, j, advs[i], advs[j], lab, di, dj, V if S.k == 2 else P, Y)[0]


def system(S, adv, xs, Ys, Z):
    t, o, cw, gd, hp, tag = adv
    M, c = S.p['M'], chi(S, t, o, cw, gd, hp)
    R = [] if 'tags' in OFF else [([(l + 1, 1), (0, c[l])], (tag[l] - c[l] * o) % N) for l in range(5)]
    if S.k == 2:
        R.append(([(M, 1), (0, xs[0])], (Ys[0] - xs[0] * o) % N))
    else:
        R += [([(M + 2 * n + 1, 1), (M + 2 * n, x)], y) for n, (x, y) in enumerate(zip(xs, Ys))]
        R.append(([(0, 1)] + [(M + 2 * n, 1) for n in range(len(xs))], (Z - o) % N))
    return [r[0] for r in R], [r[1] for r in R]


def witness(S, key, a, R=None):
    E, r = key['e0'] + a['e1'], a['r']
    if R:
        E, r = np.vstack([E, mv(R['th'], key['e0p'] + a['e1p']) + R['e2']]), r + R['r']
    return key['s0'] + a['s1'], np.array([x if y is None else gmul(x) + rep(y) for x, y in zip(E, r)])


def device(seed, rq, S, cheat=None, stub=False):
    """One request. cheat = (key, advert) is a prover that holds its own secrets and skips the device's checks."""
    name, account, bn, notes, coin, roster, V, tx, edges, nc = rq
    if cheat:
        key, a = cheat
    else:
        need(bn == BUILD and ('sets' in OFF or name in [get(S.p['law'], k).name for k in (2, 3, 5)]))
        key = keygen(S, seed, account)
        a = advert(S, key['ex'], notes, coin)
        need(all(x[1] == key['ex']['ak'] for x in notes if x[0] == 'spend' and x[2]))
    i, lab = refusals(a, roster, V)
    k, advs = len(roster), [x[0] for x in roster]
    need(len(tx[3]) == k and len(edges) == k - 1 and all(len(e) == 3 for e in edges))
    need(tx[3][i] == a['act'])
    R = roster_rows(a, lab, i, k)
    xs = [edge_x(S, advs, lab, V, i, j, R['dg'], *e) for j, e in zip(others(i, k), edges)]
    Ys = [(pads(S, R, n)[1] + x * (a['vw'] if S.k == 2 else pads(S, R, n)[0])) % N for n, x in enumerate(xs)]
    Z = 0 if S.k == 2 else (a['vw'] + sum(R['mu'][::2])) % N
    if stub:
        return Ys, Z, None, 0
    u = np.vstack([a['t'], R['u']])
    coins = H('prf', key['ck'], b'' if 'coins' in OFF else rq)
    return (Ys, Z) + S.system(k).prove(
        H('ctx', lab, V, tx),
        (a['adv'], lab, i, u),
        vectors(S, R['th']),
        u,
        np.vstack([a['that'], R['that']]),
        *system(S, a['adv'], xs, Ys, Z),
        *witness(S, key, a, R),
        coins,
    )


def radix(S, k):
    return [t[0][0] for t in S.roster_types(k) for _ in range(d)] + [N] * (2 if S.k == 2 else 3 * k - 2)


def pack(S, k, u, ws, pf):
    x, b = 0, radix(S, k)
    for v, m in zip(u.ravel().tolist() + ws, b):
        x = x * m + v
    return x.to_bytes((prod(b).bit_length() + 7) // 8, 'little') + (S.system(k).encode(pf) if pf else 0).to_bytes(
        S.cap, 'little'
    )


def unpack(S, k, body):
    x, out = int.from_bytes(body[: -S.cap], 'little'), []
    for m in radix(S, k)[::-1]:
        x, v = divmod(x, m)
        out.append(v)
    n, y = d * len(S.roster_types(k)), int.from_bytes(body[-S.cap :], 'little')
    out.reverse()
    return np.array(out[:n]).reshape(-1, d), out[n:], S.system(k).decode(y) if y else None


def request(a, roster, V, tx, inc):
    S = a['S']
    i, lab, R, out = first(a, roster, V, True)
    ctx, js = H('ctx', lab, V, tx), others(i, len(roster))
    got = {j: unseal(a['dk'], lab, j, i, inc[j]) for j in js}
    edges = [
        (inc[j][0], 0 if S.k == 2 else (pads(S, R, n)[0] + got[j][0][0]) % N, (pads(S, R, n)[1] + got[j][0][-1]) % N)
        for n, j in enumerate(js)
    ]
    nc = b'' if 'nc' in OFF else H('prf', a['lk'], ctx, i, BUILD, [(out[j][0], inc[j]) for j in js])
    own = [
        (out[j][0], inc[j], H('edge', out[j][1], out[j][0][1], lab, i, j, 'share', ctx, out[j][0], inc[j])) for j in js
    ]
    rel = {j: H('edge', got[j][1], inc[j][1], lab, j, i, 'share', ctx, inc[j], out[j][0]) for j in js}
    return (S.name, 0, BUILD, a['notes'], a['coin'], roster, V, tx, edges, nc), R['u'], (ctx, i, BUILD, own), rel


def answer(a, dev, roster, V, tx, inc):
    """Host: returns (locked body, released shares, passes), or None. dev is None if the owner declines."""
    S, k = a['S'], len(roster)
    rq, u, lock, rel = request(a, roster, V, tx, inc)
    if dev is None:
        n = len(pack(S, k, u, [], None))
        return (H('lock', lock, n=n), {}, 0) if 'silent' in OFF else None
    Ys, Z, pf, n = dev(rq)
    ws = [rq[8][0][2], Ys[0]] if S.k == 2 else [w for e, y in zip(rq[8], Ys) for w in (e[1], e[2], y)] + [Z]
    body = pack(S, k, u, ws, pf)
    return xor(body, H('lock', lock, n=len(body))), rel, n


def finish(S, roster, V, tx, posts, ans):
    k, advs = len(roster), [x[0] for x in roster]
    ctx = H('ctx', label(S, advs, V)[1], V, tx)
    b = [
        unpack(
            S,
            k,
            xor(
                ans[i][0],
                H(
                    'lock',
                    (ctx, i, BUILD, [(posts[i][j], posts[j][i], ans[j][1][i]) for j in others(i, k)]),
                    n=len(ans[i][0]),
                ),
            ),
        )
        for i in range(k)
    ]
    ed = (
        {(0, 1): [0] + b[0][1]}
        if S.k == 2
        else {(i, j): b[i][1][3 * j - 3 : 3 * j] for i in range(k) for j in range(i + 1, k)}
    )
    return dict(
        advs=advs,
        V=V,
        tx=tx,
        u=[x[0] for x in b],
        edges=ed,
        Z=[] if S.k == 2 else [x[1][-1] for x in b],
        pf=[x[2] for x in b],
    )


def statements(S, c):
    advs, V, k = c['advs'], c['V'], len(c['advs'])
    ids, lab = label(S, advs, V)
    dg = [H('dg', S.name, advs[i], lab, i, c['u'][i]) for i in range(k)]
    x, Y = {}, {}
    for (i, j), (P, Up, y) in c['edges'].items():
        x[i, j] = x[j, i] = edge_x(S, advs, lab, V, i, j, dg[i], dg[j], P, Up)
        Y[i, j], Y[j, i] = y, (Up + x[i, j] * (V if S.k == 2 else P) - y) % N
    return ids, lab, x, Y


def statement(S, c, i, ids, lab, x, Y):
    k = len(ids)
    u, js = np.vstack([c['advs'][i][0], c['u'][i]]), others(i, k)
    return (
        H('ctx', lab, c['V'], c['tx']),
        (c['advs'][i], lab, i, u),
        vectors(S, digits(S, ids[i], lab, len(S.roster_types(k)))),
        u,
        *system(S, c['advs'][i], [x[i, j] for j in js], [Y[i, j] for j in js], c['Z'][i] if S.k > 2 else 0),
    )


def verify(S, c):
    try:
        k = len(c['advs'])
        need(len(c['u']) == len(c['pf']) == len(c['tx'][3]) == k and all(p is not None for p in c['pf']))
        need(all(len(x) == 3 for x in [*c['pf'], *c['edges'].values()]))
        need(sorted(c['edges']) == [(i, j) for i in range(k) for j in range(i + 1, k)])
        need(len(c['Z']) == (k if S.k > 2 else 0) or 'layout' in OFF and len(c['Z']) > k)
        need(all(u.shape == (len(S.roster_types(k)), d) for u in c['u']))
        need(all(0 <= w < N for w in c['Z'] + [w for e in c['edges'].values() for w in e]))
        st = statements(S, c)
        acts = sum(c['tx'][3], [])
        need(all(EARLY.get(i) == a for i, a in zip(st[0], c['tx'][3])) and len(set(acts)) == len(acts))
        need(S.k == 2 or (sum(c['Z']) - sum(e[0] for e in c['edges'].values()) - c['V']) % N == 0)
        return all(S.system(k).verify(*statement(S, c, i, *st), c['pf'][i]) for i in range(k))
    except Refuse:
        return False


def read_bytes(S):
    """Bytes that the verifier reads per party, beside the early proof, at the fixed proof length."""
    k, up = S.k, lambda x: (x.bit_length() + 7) // 8
    key = prod(t[0][0] ** d for t in S.key)
    if not k:
        return up(key) + S.cap
    rows = prod(t[0][0] ** d for t in S.roster_types(k))
    return up(key * N**6) + 158 + 64 + up(rows) + S.cap + up(N ** (2 if k == 2 else 3 * k * (k - 1) // 2 + k)) / k


def sign(S, seed, coin, msg):
    """Baseline signature under a shifted key: plain rows, empty system."""
    key = keygen(S, seed)
    a = advert(S, key['ex'], [], coin)
    return (a['t'],) + S.system(0).prove(
        msg, a['t'], S.A, a['t'], a['that'], [], [], *witness(S, key, a), H('prf', key['ck'], coin, msg)
    )


def check(S, t, msg, pf):
    return S.system(0).verify(msg, t, S.A, t, [], [], pf)
