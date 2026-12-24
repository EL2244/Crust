# Database bounds, recording-table counts and the nested step bound; floats, log2 units.
# Oracles: G top or seal (BLAKE2b), H batch (BLAKE3), K leaf (Keccak-f; K2: two shapes), C history proof (BLAKE3).
# Ladders: leaf (depth 1), seal (depth 2: seal over leaves), tower (depth 3: top over batches over leaves). ci = 0:
# callers of the function; 1: of the cipher.
from math import log2 as lg, sqrt, lgamma, log, ceil, floor
from functools import lru_cache
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/tower-ladder'))
from tower_ladder import ld, CHECK, PER_CALL  # the loads

p = 2.0**-256
E = lambda x: 2.0**x
g0 = dict(G=17.65, K=17.22, H=15.85)


def sol(f, b=1.0, lo=0, hi=140):
    if f(E(lo)) > b:
        return None
    for _ in range(50):
        m = (lo + hi) / 2
        if f(E(m)) <= b:
            lo = m
        else:
            hi = m
    return lo


fm = lambda x: 'void' if x is None else '%.1f' % (floor(x * 10 + 1e-9) / 10)
f2 = lambda x: 'void' if x is None else '%.2f' % (floor(x * 100) / 100)
# oracle parameters: slice density 2^-nu (None = one point a key), collision factors k (quantum) and ka (classical), Q
# (squeeze table), log2 counts M, m, mf, F, ml, tg for Dv and Dc
O = dict(
    G=dict(nu=None, k=1, ka=1, Q=0, M=35, m=0, mf=0, F=0, ml=None, tg=None),
    K=dict(nu=264, k=1, ka=1, Q=1, M=19, m=0, mf=0, F=0, ml=None, tg=10),
    H=dict(nu=248, k=3, ka=1.5, Q=1, M=27, m=27, mf=20, F=5, ml=27, tg=33),
    C=dict(nu=204, k=1, ka=1, Q=1, M=19, m=0, mf=0, F=0, ml=None, tg=10),
    K2=dict(nu=264, k=2, ka=2, Q=1, M=19, m=0, mf=0, F=0, ml=None, tg=10),
)


def eps(o, e):
    return E(-e) * (1 + E(-18) * o['Q']) + (E(35) * p if o['k'] == 3 else 0)


def Da(o, C, e=132):
    return C * eps(o, e) + o['ka'] * C * C * p / 2 + (C * E(-o['nu']) * (1 + o['Q']) if o['nu'] else 0)


def dl0(o, T, C):
    return (1 + o['Q']) * sqrt(32 * E(-o['nu'])) * min(T + C, T + sqrt((T + 1) * C)) if o['nu'] else 0


def Dv(o, T, C, ns):
    v = ns * E(o['m']) * p
    return 4 * T * sqrt(v) + 2.9 * sqrt((T + 1) * C * v), sqrt(v)


def Db(o, T, C, e, ns=0):
    q = o['k'] * (T + C) * p
    d0 = dl0(o, T, C)
    D1 = 4 * T * sqrt(q) + 4.3 * sqrt((T + 1) * C * q)
    dv, sv = Dv(o, T, C, ns)
    return d0 + D1 + (1 + 2 * (d0 + D1 + sqrt(q) + 2 * dv + 2 * sv)) * (2 * T + sqrt(C)) * sqrt(eps(o, e))


def Dc(o, T, C, e):
    if C * T * p > 1 / 64 or C < 2:
        return 1e300
    K0 = E(o['tg']) if o['tg'] else 0
    q = (o['k'] * (T + C) + K0) * p
    d0 = dl0(o, T, C)
    Dl = d0 + min(4, sqrt(12) * (1 + 2 * d0)) * T * sqrt(q)
    ac = (1 + 2 * Dl) * (sqrt(C * C / 2 + C * K0) + sqrt(C * T)) * sqrt(p)
    DC = ac * (1 + sqrt(2 * C * q))
    ga = 1 + 2 * (Dl + DC + sqrt(q))
    se = sqrt(eps(o, e))
    M = E(o['M'])
    Mp = min(T + 1, M)
    Hn = 1 + log(min(C, M))
    h = 2 * T + 4 * C * q
    A1 = (sqrt(8) * T + sqrt(2 * C)) * se
    X = C * C * p / 2
    best = 1e300
    for i in range(0, 400):
        si = E(i / 4)
        be = sqrt(2 * Hn * si * C * h * p)
        la = sqrt(2 * Mp * C * (E(o['mf']) * C / si + E(o['F']) * T) * p) + (
            sqrt(3 * E(o['ml']) * C * T * p) if o['ml'] else sqrt(C * T * p)
        )
        if la < 1:
            best = min(
                best,
                Dl + DC + ga * ((2 * T + sqrt(C)) * se + sqrt(X)) + be + la * (1 + A1 + sqrt(2 * X) + be) / (1 - la),
            )
    return best


Dm = lambda o, T, C, e=132: min(Db(o, T, C, e), Dc(o, T, C, e))


# recording table: least gates a step with error pl <= 2^-lp on at most 2^(mu+cap) qubits; walk = the index of an online
# run, counted in gates and memory but not in the quantity minimised
def hsh(a, mu, r, t, s1, k, s):
    lk = lambda ad, w: 2 * (ad + w) + w
    n1 = ceil(max(a - r, 0) / 64)
    n2 = ceil(min(a, r) / 64)
    w2 = t * (mu + s1) + k
    return 2 * (
        n1 * lk(64, r) + min(a, r) + n2 * lk(64, w2) + t * lk(mu + s1, mu + s) + 2 * (r + w2 + mu + s)
    ), n1 * r * E(64) + n2 * w2 * E(64) + t * (mu + s) * E(mu + s1)


@lru_cache(None)
def tab(mu, a, n, lp, idx=(), walk=(), cap=30, swapread=0):
    least, best = 1e300, None
    for s in range(0, 22):
        for B in range(2, 60):
            tB = -s * B - lgamma(B + 1) / log(2)
            if tB > -lp - 1:
                continue
            k = lp + 3 - s
            r = mu + lp + 5
            for s1 in range(2, 26):
                t = ceil((lp + 4) / s1)
                pl = 2 * (E(mu - r) + E(-s1 * t)) + E(tB) + E(-s - k)
                if pl > E(-lp):
                    continue
                h, m = hsh(a, mu, r, t, s1, k, s)
                h += 2 * (mu + s) + 16 * k + 2 * a + 64
                W = a + n + k + 2
                hh = [h]
                c = (
                    h
                    + B * (4 * W + 16 * k + 20)
                    + 15 * n
                    + E(s + 2) * ((mu + s + 2) / 2 if swapread else 1)
                    + 3 * W
                    + 2 * n
                )
                m += B * W * E(mu + s)
                cs = [c]
                for a2, w2 in idx + walk:
                    h2, m2 = hsh(a2, mu, r, t, s1, k, s)
                    W2 = w2 + k + 1
                    h2 += 2 * (mu + s) + 4 * k + 2 * W2 + 2 * a2 + 2 * n
                    hh.append(h2)
                    c += 2 * (h2 + B * (3 * W2 + 14 * k + 20))
                    m += m2 + B * W2 * E(mu + s)
                    cs.append(c)
                if lg(m) - mu <= cap and cs[len(idx)] < least:
                    least, best = cs[len(idx)], (c, s, B, k, s1, t, lg(m) - mu, hh)
            break
    return best


OPT = dict(swapread=0)


def S(o, ci, on=0, cap=30, mu=66, lp=146):
    a, n, idx = dict(
        G=(1024, 1024 if ci else 512, ()),
        H=(774, 512, ((1024, 262),) * ci),
        C=(816, 512, ((1024, 304),) * ci),
        K=(1336, 1600 if ci else 1344, ((1600, 1336),) * ci),
    )[o]
    return tab(mu, a, n, lp, idx, ((518 if o == 'H' else 320, a),) * on, cap, **OPT)


col = lambda T, pp=p: (8 / 3) * min(T, 1e100) ** 3 * pp
u = E(17.22)  # gates of a Keccak call


def chain(t, steps, bottom, sc=0, em=0, on=0):
    L = []
    for d in steps:
        o = O[d['o']]
        G0 = E(d['g'])
        g = G0 / E(sc)
        T = t / g
        C = d['C']
        R = T + C
        ns = E(40) if on else 0
        Ph = Db(o, T, C, d['e'], ns)
        out = dl0(o, T, C) + 2 * Dv(o, T, C, ns)[0]
        two = d['two'] or on
        er = (6 if two else 3) * R * E(-d['lp'] / 2) + (7 * R * sqrt(o['k'] * R * p) if on else 0)
        L.append((Ph, out, er))
        c = ((g if em == 0 else em * G0) + d['s']) / g if d['ci'] else max(1 + d['rd'] / g, d['s'] / g)
        t = c * t + d['s'] * C + d['h'] + (min(d['X'], d['chi'] * t) if d['chi'] else d['X'])
    P = bottom(t, sc)
    for Ph, out, er in L[::-1]:
        P = (out + sqrt((er + sqrt(P)) ** 2 + Ph * Ph)) ** 2
    return P


def steps(
    nm,
    ci,
    n,
    e=(132, 132, 132, 132),
    mask=0,
    coded=0,
    on=0,
    cap=30,
    tm=0,
    below=None,
    loc=0,
    relayK=None,
    relayH=None,
    mu=None,
):
    # mask: the block proof is simulated and batches are not made; leaves are simulated if a level lies below them.
    # coded, loc: no decoding charged, except at a last leaf level
    xx = 0 if coded or loc else 1
    st = []
    mu = mu or (66, 67, 68)
    c, t1 = ('cs', 'ts') if mask else ('c', 't1')
    # s: gates a step, its log2 rounded up; rd: its share of the last reading
    tb = lambda *a: dict(s=E(ceil(100 * lg(S(*a)[0])) / 100), rd=E(S(*a)[1] + 2))
    tG = tb('G', ci, on, cap, mu[0])
    if nm != 'leaf':
        v = dict(seal='seal', tower='top')[nm]
        st.append(
            dict(
                o='G',
                g=g0['G'],
                e=e[0],
                **tG,
                ci=ci,
                two=0,
                lp=146,
                C=E(tm) * ld(v, c, n),
                h=E(tm) * ld(v, t1, n),
                X=ld(v, 't2', n) * xx,
                chi=256,
            )
        )
    if nm == 'tower':
        j = E(relayH) if relayH and not mask else 0
        st.append(
            dict(
                o='H',
                g=15.85,
                e=e[1],
                **tb('H', ci, on, cap, mu[1]),
                ci=ci,
                two=ci,
                lp=146,
                C=ld('batch', 'c', n) * (1 - mask) + j,
                h=ld('batch', 't1', n) * (1 - mask) + j * E(PER_CALL['batch']),
                X=ld('batch', 't2', n) * xx,
                chi=None,
            )
        )
    jk = E(relayK) if relayK else 0
    if below:
        st.append(
            dict(
                o='K',
                g=17.22,
                e=e[2],
                **tb('K', ci, 0, cap, mu[2]),
                ci=ci,
                two=ci,
                lp=146,
                C=ld('leaf', c, n) + jk,
                h=ld('leaf', t1, n) + jk * JA,
                X=ld('leaf', 't2', n) * xx,
                chi=None,
            )
        )
        if below == 'history':
            st.append(
                dict(
                    o='C',
                    g=15.85,
                    e=e[3],
                    **tb('C', 1, 0, 30, 72, 170),
                    ci=1,
                    two=1,
                    lp=170,
                    C=ld('history', 'c', n) * (1 - mask),
                    h=ld('history', 't1', n) * (1 - mask),
                    X=ld('history', 't2', n) * xx,
                    chi=None,
                )
            )
    else:
        st.append(
            dict(
                o='K',
                g=17.22,
                e=e[2],
                **tb('K', 1, 0, 30, 72, 170),
                ci=1,
                two=1,
                lp=170,
                C=ld('leaf', 'c', n) + jk,
                h=ld('leaf', 't1', n) + jk * JA,
                X=ld('leaf', 't2', n),
                chi=None,
            )
        )
    return st


JA = E(PER_CALL['leaf'])  # gates of arithmetic a relayed leaf call
# last level: BLAKE3 collisions; with history also TurboSHAKE128 (half the rounds of Keccak-f); signer with terms 2^-x,
# 2^-192 and 2^30 2^-256 a query
b0 = lambda t, sc: col(t / E(15.85 - sc))
b2 = lambda t, sc: col(t / E(15.85 - sc)) + col(t / E(16.22 - sc))
bS = lambda x: (lambda t, sc: (2 * t / E(15.85 - sc) * (E(-x / 2) + E(-96) + E(-113))) ** 2 + col(t / E(15.85 - sc)))
if __name__ == '__main__':
    tri = lambda f: ' / '.join(f2(sol(f, b)) for b in (1, 0.5, E(-20)))
    for o in ('G', 'K', 'H', 'K2'):
        print('classical', o, tri(lambda C: Da(O[o], C)))
    for o in 'GKH':
        print(
            'quantum',
            o,
            [(c, f2(sol(lambda T: Db(O[o], T, E(c), 132) ** 2))) for c in (60, 80, 90)],
            tri(lambda T: Db(O[o], T, E(80), 132) ** 2),
            'min',
            [(c, f2(sol(lambda T: Dm(O[o], T, E(c)) ** 2))) for c in (96, 104, 112, 120)],
        )
    print('2Dv', lg(2 * Dv(O['G'], E(64), E(104), E(40))[0]), lg(2 * Dv(O['H'], E(64), E(104), E(40))[0]))
    cl = lambda l, nc, lin=0, e=132: tri(lambda C: sum(Da(O[o], C, e) for o in l) + nc * C * C * p / 2 + lin * C)
    for nm, l in (('leaf', ['K']), ('seal', ['G', 'K']), ('tower', ['G', 'H', 'K'])):
        l2 = [o if o != 'K' else 'K2' for o in l]
        print(
            nm,
            'calls',
            cl(l, 1),
            '| two shapes',
            cl(l2, 1),
            '| history',
            cl(l + ['C'], 2),
            'history, two shapes',
            cl(l2 + ['C'], 2),
        )
        print(
            '   signer',
            cl(l, 1, E(-127)),
            'two shapes',
            cl(l2, 1, E(-127)),
            'history, two shapes, three collision terms',
            cl(l2 + ['C'], 3, E(-127)),
        )
        for c in (1.1, 1.2):
            gt = lambda l, lin, nc=1: f2(
                sol(
                    lambda C: sum(Da(O[o], C * E(15.85 - g0[o[0].replace('C', 'H')]) * c**i) for i, o in enumerate(l))
                    + nc * (C * c ** len(l)) ** 2 * p / 2
                    + lin * C * c ** len(l)
                )
            )
            print('   gates c', c, gt(l, 0), 'signer', gt(l, E(-127)), 'history', gt(l + ['C'], 0, 2))
    for k in (
        ('G', 0, 0), ('G', 1, 0), ('G', 0, 1), ('G', 1, 1), ('H', 0, 0), ('H', 1, 0), ('H', 0, 1), ('H', 1, 1),
        ('K', 0, 0), ('K', 1, 0),
    ):
        r = S(*k)
        print('table', k, '%.2f' % lg(r[0]), r[1:6], 'mem %.1f' % r[6], 'h', [int(v) for v in r[7]])
    for k in (
        ('K', 1, 0, 30, 72, 170),
        ('G', 0, 0, 17),
        ('G', 1, 0, 17),
        ('H', 0, 0, 17),
        ('H', 1, 0, 17),
        ('G', 1, 0, 30, 80, 184),
        ('G', 1, 0, 30, 96, 216),
        ('K', 1, 0, 30, 98, 216),
        ('G', 1, 0, 30, 104, 232),
    ):
        r = S(*k)
        print('table', k, '%.2f' % lg(r[0]), r[1:6], 'mem %.1f' % r[6], 'h', [int(v) for v in r[7]])
