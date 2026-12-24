# The clue scheme with toy samplers: completeness, pass counts of unissued pairs, and mutants that delete one condition.
# usage: toy.py SET ADDRS KEYS | toy.py SET m N ; SET is a small set (s2 s2b s4 s8 tiny) or ROW,KA (n = 2048 split into
# KA ring elements)
import numpy as np, hashlib, sys
from math import ceil, sqrt, pi, log2
from instance import Par, mk

I = np.int64


class S:
    def __init__(s, P, mut=''):
        s.P = P
        s.mut = mut
        s.par = hashlib.sha3_256(
            repr((P.nu, P.ka, P.lq, P.sig, P.k, P.p, P.bu, P.bb, P.bv, P.Br2, P.Be, P.Bv)).encode()
        ).digest()
        m = int(ceil(12 * P.sig)) + 1
        x = np.arange(-m, m + 1)
        w = np.exp(-x * x / (2 * P.sig**2))
        s.cdf = np.cumsum(w / w.sum())
        s.m = m
        s.tw = np.exp(1j * pi * np.arange(P.nu) / P.nu)
        j = np.arange(P.nu)
        d = np.arange(P.k)[:, None] * P.t - j[None, :]
        s.ix = d % P.nu
        s.sg = np.where(d >= 0, 1, -1)
        d = np.arange(P.k)[:, None] - np.arange(P.k)[None, :]
        s.kx = d % P.k
        s.ks = np.where(d >= 0, 1, -1)
        z = s.words(b'T', b'', P.n + P.k)
        s.tu = (z[: P.n] % P.Du).reshape(P.ka, P.nu)
        s.tv = z[P.n :] % P.Dv
        s.cache = {}

    def xof(s, tag, d, L):
        return hashlib.shake_256(s.par + bytes([len(tag)]) + tag + d).digest(L)

    def words(s, tag, d, N):
        return np.frombuffer(s.xof(tag, d, 4 * N), dtype='<u4').astype(I)

    def gau(s, tag, d, N):
        return (
            np.minimum(
                np.searchsorted(s.cdf, (np.frombuffer(s.xof(tag, d, 8 * N), dtype='<u8') >> 11) / 2.0**53), 2 * s.m
            ).astype(I)
            - s.m
        )

    def ter(s, tag, d):
        return (np.frombuffer(s.xof(tag, d, 8 * s.P.n), dtype='<u8') % 3).astype(I).reshape(s.P.ka, s.P.nu) - 1

    def cen(s, x):
        q = s.P.q
        return (x + q // 2) % q - q // 2

    # exact negacyclic products mod q: 11-bit limbs, double FFT, rounding slack checked
    def mul(s, spec, big, sm):
        f = np.fft.fft(sm * s.tw)
        o = 0
        for sh in range(0, s.P.lq, 11):
            y = (np.fft.ifft(np.einsum(spec, np.fft.fft(((big >> sh) & 2047) * s.tw), f)) / s.tw).real
            r = np.rint(y)
            assert abs(y - r).max() < 0.05
            o = (o + ((r.astype(I) % s.P.q) << sh)) % s.P.q
        return o

    # k x n matrix of f -> [f.g]
    def T(s, g):
        g = np.atleast_2d(g)
        return np.concatenate([s.sg * x[s.ix] for x in g], 1)

    # (h0,h1) -> h0 g0 + Z h1 g1
    def N2(s, g):
        z = np.roll(g[1], 1)
        z[0] = -z[0]
        return np.concatenate([s.ks * g[0][s.kx], s.ks * z[s.kx]], 1)

    def hring(s, h):
        r = np.zeros(s.P.nu, I)
        r[0 :: s.P.t] = h[0]
        r[1 :: s.P.t] += h[1]
        return r

    def top(s, w):
        P = s.P
        return ((2 * P.p * w + P.q) // (2 * P.q)) % P.p

    def up(s, y):
        P = s.P
        return (2 * P.q * y + P.p) // (2 * P.p)

    def low(s, w):
        return s.cen(w - s.up(s.top(w)))

    def Rd(s, y, t, D):
        return ((y + t) % s.P.q) // D

    def Lf(s, b, t, D):
        return D * b + D // 2 - t

    def X(s, g):
        if g not in s.cache:
            P = s.P
            z = s.words(b'X', g, P.n * (P.ka + 2))
            s.cache = dict(list(s.cache.items())[-3:])
            s.cache[g] = (
                (z[: P.n * P.ka] % P.q).reshape(P.ka, P.ka, P.nu),
                (z[P.n * P.ka : -P.n] % P.q).reshape(P.ka, P.nu),
                (z[-P.n :] % P.Db).reshape(P.ka, P.nu) * (s.mut != 'dith'),
            )
        return s.cache[g]

    def lam(s, g, b, be, al):
        m = s.mut
        return s.xof(
            b'H',
            g
            + (b'' if m == 'lb' else b.tobytes())
            + (b'' if m == 'lbeta' else be.tobytes())
            + (b'' if m == 'lal' else al),
            32,
        )

    def X2(s, g, l):
        return (s.words(b'X2', g + l, s.P.n) % s.P.q).reshape(s.P.ka, s.P.nu) * (s.mut != 'a0')

    def key(s, dk):
        return s.ter(b'Fkey', dk)

    def solve(s, M, y):
        p = s.P.p
        A = np.concatenate([M, y[:, None]], 1) % p
        k = len(y)
        for c in range(k):
            nz = np.nonzero(A[c:, c])[0]
            if not len(nz):
                return None
            j = c + nz[0]
            A[[c, j]] = A[[j, c]]
            A[c] = A[c] * pow(int(A[c, c]), -1, p) % p
            f = A[:, c].copy()
            f[c] = 0
            A = (A - f[:, None] * A[c]) % p
        return A[:, k]

    def vals(s, sk, g, E):  # values of the point g under sk with errors E (own or shadow)
        P = s.P
        A, a1, ta = s.X(g)
        return (s.mul('ijf,jf->if', A, sk) + E[: P.n].reshape(P.ka, P.nu)) % P.q, (
            s.mul('jf,jf->f', a1, sk) + E[P.n : P.n + P.nu]
        ) % P.q

    def addr(s, dk, al):
        P = s.P
        k = P.k
        sk = s.key(dk)
        g = s.xof(b'Fseed', dk + al, 32)
        E = s.gau(b'Ferr', dk + al, P.n + 2 * P.nu)
        w, w1 = s.vals(sk, g, E)
        ta = s.X(g)[2]
        b = s.Rd(w, ta, P.Db)
        y = np.stack([w1[0 :: P.t], w1[P.t - 1 :: P.t]])
        ga, be = s.top(y), s.low(y)
        l = s.lam(g, b, be, al)
        e0 = E[-P.nu :][0 :: P.t]
        w2 = (s.T(sk) @ s.X2(g, l).ravel() + e0) % P.q
        z, rho = s.top(w2), s.low(w2)
        if s.mut != 'inner' and max(abs(be).max(), abs(rho).max()) > P.inn:
            return 'edge'
        M = s.N2(ga)
        h = s.solve(np.concatenate([M[:, : k // 2], M[:, k : k + k // 2]], 1), -z)
        if h is None:
            return 'sing'
        H = np.zeros((2, k), I)
        H[:, : k // 2] = ((h + P.p // 2) % P.p - P.p // 2).reshape(2, -1)
        return dict(
            g=g,
            b=b,
            be=be,
            al=al,
            h=H,
            l=l,
            sk=sk,
            E=E,
            w=w,
            w1=w1,
            w2=w2,
            ga=ga,
            z=z,
            rho=rho,
            eb=s.cen(s.Lf(b, ta, P.Db) - w),
        )

    def sides(s, W):  # right sides of the relation without eps, eps_v
        P = s.P
        A, a1, ta = s.X(W['g'])
        l = s.lam(W['g'], W['b'], W['be'], W['al'])
        y = (s.X2(W['g'], l) + s.mul('jf,f->jf', a1, s.hring(W['h'])) + s.mul('ijf,if->jf', A, W['r'])) % P.q
        return y, (s.T(W['r']) @ s.Lf(W['b'], ta, P.Db).ravel() + s.N2(W['be']) @ W['h'].ravel()) % P.q, l

    def clue(s, a, co, r=None, noise=1, de=None, dv=None, **ch):
        P = s.P
        W = {x: a[x] for x in ('g', 'b', 'be', 'al', 'h')}
        W.update(ch)
        W['r'] = s.ter(b'r', co) if r is None else r
        e = s.gau(b'e', co, P.n + P.nu) * noise
        y, yv, _ = s.sides(W)
        u = s.Rd(y + (e[: P.n].reshape(P.ka, P.nu) if de is None else de(y)), s.tu, P.Du)
        v = s.Rd(yv + (e[P.n :: P.t] if dv is None else dv(yv)), s.tv, P.Dv)
        W['ep'] = s.cen(s.Lf(u, s.tu, P.Du) - y)
        W['ev'] = s.cen(s.Lf(v, s.tv, P.Dv) - yv)
        return u, v, W

    def rel(s, u, v, W):
        P = s.P
        m = s.mut
        h = W['h']
        y, yv, l = s.sides(W)
        ok = (
            (m == 'deg' or not h[:, P.k // 2 :].any())
            and (m == 'rng' or 2 * abs(h).max() < P.p)
            and (m == 'Br' or (W['r'] ** 2).sum() <= P.Br2)
        )
        ok = (
            ok
            and (m == 'Be' or (W['ep'].astype(float) ** 2).sum() <= P.Be**2)
            and (m == 'Bv' or abs(W['ev']).max() <= P.Bv)
        )
        return bool(
            ok
            and not ((s.Lf(u, s.tu, P.Du) - y - W['ep']) % P.q).any()
            and not ((s.Lf(v, s.tv, P.Dv) - yv - W['ev']) % P.q).any()
        ), (l, h.tobytes())

    def x(s, sk, u, v):
        P = s.P
        return (s.Lf(v, s.tv, P.Dv) - s.T(sk) @ s.Lf(u, s.tu, P.Du).ravel()) % P.q

    # distance of the nearest lift to the cube of side om, shifted by sh in [-1,1] of its free room
    def dist(s, x, om=None, sh=0):
        P = s.P
        om = om or P.w()
        c = sh * (om / 2 - P.hx)
        d = abs((x - c + P.q / 2) % P.q - P.q / 2)
        return float(np.linalg.norm(np.maximum(0, d - om / 2)))

    # x = x_0 + xi with own values or shadows; the aimed form if lambda is a's
    def ident(s, a, u, v, W, co):
        P = s.P
        sk = a['sk']
        l = s.lam(W['g'], W['b'], W['be'], W['al'])
        E = a['E'].copy()
        F = s.gau(b'sh', co, len(E))
        if W['g'] != a['g']:
            E = F
        elif l != a['l']:
            E[-P.nu :] = F[-P.nu :]
        w, w1 = s.vals(sk, W['g'], E)
        e0 = E[-P.nu :][0 :: P.t]
        w2 = (s.T(sk) @ s.X2(W['g'], l).ravel() + e0) % P.q
        Th = s.T(s.hring(W['h']))
        Tr = s.T(W['r'])
        x0 = (s.Lf(v, s.tv, P.Dv) - w2 - Th @ w1 - Tr @ w.ravel()) % P.q
        nu = e0 + Th @ E[P.n : P.n + P.nu] + Tr @ E[: P.n] - s.T(sk) @ W['ep'].ravel()
        ok = not ((s.x(sk, u, v) - x0 - nu) % P.q).any()
        th = 0
        s.last = x0
        if l == a['l']:
            m = s.N2(a['ga']) @ (W['h'] - a['h']).ravel() % P.p
            t = s.cen(s.up(a['z']) + s.N2(s.up(a['ga'])) @ W['h'].ravel() - s.up(m))
            th = abs(t).max()
            ok = (
                ok and not ((x0 - (Tr @ a['eb'].ravel() + W['ev'] - a['rho'] - s.up(m) - t)) % P.q).any() and th <= P.th
            )
        return ok, np.linalg.norm(nu), th

    def extreme(s, a, co, kind):  # admitted witness built with the key, pushing x along a unit vector g
        P = s.P
        Ts = s.T(a['sk']).astype(float)
        Te = s.T(a['E'][: P.n].reshape(P.ka, P.nu) + a['eb']).astype(float)
        if kind == 0:
            g = np.linalg.svd(Ts, full_matrices=False)[0][:, 0]
        elif kind == 1:
            g = np.linalg.svd(Te, full_matrices=False)[0][:, 0]
        elif kind == 2:
            g = np.eye(P.k)[abs(a['rho']).argmax()]
        else:
            g = np.maximum(0, abs(a['rho']) - 0.5 * P.inn) * np.sign(a['rho']) + 1e-9
        if g @ a['rho'] > 0:
            g = -g

        def fit(f, B2):
            lo, hi = 0.0, 4 * sqrt(B2)
            for _ in range(40):
                m = (lo + hi) / 2
                if (f(m).astype(float) ** 2).sum() <= B2:
                    lo = m
                else:
                    hi = m
            return f(lo)

        un = lambda d: (d / max(np.linalg.norm(d), 1e-9)).reshape(P.ka, P.nu)
        dr = un(Te.T @ g)
        dd = un(-Ts.T @ g)
        r = fit(lambda m: np.rint(m * dr).astype(I), P.Br2)

        def de(y):
            e0 = s.cen(s.Lf(s.Rd(y, s.tu, P.Du), s.tu, P.Du) - y)
            return fit(lambda m: e0 + P.Du * np.rint((m * dd - e0) / P.Du).astype(I), P.Be**2)

        def dv(y):
            c = s.cen(s.Lf(s.Rd(y, s.tv, P.Dv), s.tv, P.Dv) - y)
            return np.where(g >= 0, c + P.Dv * ((P.Bv - c) // P.Dv), c - P.Dv * ((P.Bv + c) // P.Dv))

        return s.clue(a, co, r=r, de=de, dv=dv)


def good(s, tag):
    for i in range(999):
        a = s.addr(hashlib.sha256(tag + b'%d' % i).digest(), b'al' + tag)
        if type(a) is dict:
            return a


def side(P, tg):  # weakened side with lg p_0 = tg
    lo, hi = P.w(), P.q
    for _ in range(60):
        m = (lo + hi) / 2
        if P.lp(m) <= tg:
            lo = m
        else:
            hi = m
    return lo


def main(nm, P, NB, NA):
    s = S(P)
    rg = np.random.default_rng(1)
    print(
        '==',
        nm,
        'nu',
        P.nu,
        'ka',
        P.ka,
        'lq',
        P.lq,
        'k',
        P.k,
        'p',
        P.p,
        'Br2',
        P.Br2,
        'Be',
        P.Be,
        'Bv',
        P.Bv,
        'th',
        P.th,
        'R~ %.0f R1 %d lg p0 %.2f' % (P.Rt, P.R1, P.lp(P.w())),
    )
    c = {'edge': 0, 'sing': 0}
    dk = b'k' * 32
    for i in range(NB):
        a = s.addr(dk, b'%d' % i)
        if type(a) is str:
            c[a] += 1
    print(
        'bottoms',
        c,
        'of',
        NB,
        'rate %.4f eta bound %.4f (edge %.5f)' % (sum(c.values()) / NB, P.eta, 1 - P.share ** (3 * P.k)),
    )
    oms = [P.w()] + [side(P, t) for t in (-3, -1) if P.lp(P.w()) < t]
    st = dict(hon=[0, 0, 0, 0.0, 0.0], ext=[0, 0, 0, 0.0, 0.0])
    U = {}
    idn = [0, 0, 0]
    ops = np.zeros(5)
    use = []
    hd = []
    xd = []
    for i in range(NA):
        tg = b'%s%d' % (nm.encode(), i)
        a = good(s, tg)
        f = good(s, b'f' + tg)
        sk = a['sk']
        sv = lambda M: np.linalg.norm(M.astype(float), 2)
        E = a['E']
        e1 = E[P.n : P.n + P.nu]
        M1 = s.N2(np.stack([e1[0 :: P.t], e1[P.t - 1 :: P.t]]))
        ops = np.maximum(
            ops,
            [
                sv(s.T(sk)) / P.rs,
                sv(s.T(E[: P.n].reshape(P.ka, P.nu))) / P.re,
                sv(M1) / P.r1,
                np.linalg.norm(E[-P.nu :][0 :: P.t]) / P.r0,
                sv(s.T(a['eb'])) / P.rb,
            ],
        )

        def note(u, v, W):
            o, nu, th = s.ident(a, u, v, W, tg)
            idn[0] += 1
            idn[1] += o
            idn[2] = max(idn[2], th)
            return nu

        for kd, cl in [('hon', s.clue(a, tg + b'%d' % j)) for j in range(2)] + [
            ('ext', s.extreme(a, tg, j)) for j in range(4)
        ]:
            ok, nmd = s.rel(*cl)
            d = s.dist(s.x(sk, *cl[:2]))
            z = st[kd]
            z[0] += 1
            z[1] += ok and nmd == (a['l'], a['h'].tobytes())
            z[2] += d <= P.R1
            z[3] = max(z[3], note(*cl) / P.Rt)
            z[4] = max(z[4], d / P.R1)
            (hd if kd == 'hon' else xd).append(d)
            if kd == 'ext':
                use.append((np.linalg.norm(cl[2]['r']) / P.Br, np.linalg.norm(cl[2]['ep']) / P.Be))
        red = lambda h: (h + P.p // 2) % P.p - P.p // 2
        e = np.zeros((2, P.k), I)
        e1_ = e.copy()
        e1_[0, 0] = 1
        e2_ = e.copy()
        e2_[1, P.k // 2 - 1] = 1
        hr = e.copy()
        hr[:, : P.k // 2] = rg.integers(0, P.p, (2, P.k // 2))
        b2 = a['b'].copy()
        b2[0, 0] ^= 1
        be2 = a['be'].copy()
        be2[0, 0] += 1
        Z = np.zeros((P.ka, P.nu), I)
        for kd, cl in dict(
            foreign=lambda: s.clue(f, tg),
            alpha=lambda: s.clue(a, tg, al=b'x'),
            b=lambda: s.clue(a, tg, b=b2),
            beta=lambda: s.clue(a, tg, be=be2),
            g=lambda: s.clue(a, tg, g=f['g']),
            h1=lambda: s.clue(a, tg, h=red(a['h'] + e1_)),
            hX=lambda: s.clue(a, tg, h=red(a['h'] + e2_)),
            hrnd=lambda: s.clue(a, tg, h=red(hr)),
            h0r0=lambda: s.clue(a, tg, h=e, r=Z, noise=0),
            blank=lambda: s.clue(a, tg, h=e, r=Z, noise=0, g=f['g'], b=0 * b2, be=0 * be2),
        ).items():
            cl = cl()
            ok, nmd = s.rel(*cl)
            if not ok or nmd == (a['l'], a['h'].tobytes()):
                continue
            note(*cl)
            x = s.x(sk, *cl[:2])
            z = U.setdefault(kd, np.zeros(1 + 2 * len(oms), I))
            z += [1] + [s.dist(x, o, sh) <= P.R1 for o in oms for sh in (0, 1)]
    print(
        'aimed [n, witness ok, pass, max |nu|/R~, max dist/R1]',
        {a: [round(float(x), 3) for x in b] for a, b in st.items()},
        'min use of Br, Be',
        np.round(np.min(use, 0), 3),
        'extreme beyond largest honest dist',
        sum(d > max(hd) for d in xd),
        'of',
        len(xd),
    )
    print(
        'identities',
        [int(x) for x in idn[:2]],
        'max th',
        idn[2],
        'of',
        P.th,
        'max op/rho (s,e,1,0,b)',
        np.round(ops, 3),
    )
    xs = rg.integers(0, P.q, (20000, P.k))
    print(
        'sides/q',
        [round(o / P.q, 4) for o in oms],
        'p_0',
        [float('%.3g' % 2 ** P.lp(o)) for o in oms],
        'uniform x',
        [round(float(np.mean([s.dist(x, o) <= P.R1 for x in xs])), 4) for o in oms],
    )
    for a, z in U.items():
        print('  unissued', a, z[0], 'rates (centred, shifted) a side', np.round(z[1:] / z[0], 4))
    z = sum(U.values())
    print('  all', z[0], z[1:], flush=True)


def mutants(nm, P, N):
    out = {}
    for m in ('', 'a0', 'lb', 'lbeta', 'lal', 'deg', 'rng', 'Br', 'Be', 'Bv', 'dith', 'inner'):
        s = S(P, m)
        t = S(P)
        bad = n = 0
        ref = 0
        e = np.zeros((2, P.k), I)
        Z = np.zeros((P.ka, P.nu), I)
        for i in range(N):
            tg = b'm%d' % i
            a = good(s, tg)
            h = a['h'].copy()
            kw = {}
            if m == 'a0':
                kw = dict(h=e, r=Z, noise=0, al=b'x')
            if m == 'lb':
                b = a['b'].copy()
                b[0, 0] ^= 2 ** (P.bb - 1)
                kw = dict(b=b)
            if m == 'lbeta':
                b = a['be'].copy()
                b[0, 0] += P.q // 2
                b[1, 0] += P.q // 4
                kw = dict(be=b)
            if m == 'lal':
                kw = dict(al=b'x')
            if m == 'deg':
                h[0, P.k // 2] = 1
                h[0, 0] = (h[0, 0] - pow(2, (P.p - 1) // 4, P.p) + P.p // 2) % P.p - P.p // 2
                kw = dict(h=h)
            if m == 'rng':
                h[0, 0] += P.p
                kw = dict(h=h)
            if m == 'Br':
                r = Z.copy()
                r[0, 0] = min(P.q // P.Db, 2**17)
                kw = dict(r=r)
            if m == 'Be':
                kw = dict(h=e, r=Z, al=b'x', de=lambda y: -y, noise=0)
            if m == 'Bv':
                kw = dict(dv=lambda y: 0 * y + P.q // 2)
            cl = s.clue(a, tg, **kw)
            ok, nmd = s.rel(*cl)
            ref += t.rel(*cl)[0] if m in ('deg', 'rng', 'Br', 'Be', 'Bv') else 0
            if ok:
                n += 1
                tab = nmd == (a['l'], a['h'].tobytes()) and cl[2]['al'] == a['al']
                bad += (s.dist(s.x(a['sk'], *cl[:2])) <= P.R1) != tab
        out[m or 'none'] = (bad, n, ref)
    print('mutants', nm, '(verdict != table, admitted, admitted by the whole relation)', out, flush=True)


SM = dict(
    s2=lambda: Par(4, 1, 12, 0.6, 2, 5, 11, 11, 9, c=10, sb=10, eb=10),
    s2b=lambda: Par(8, 2, 14, 0.8, 2, 13, 13, 13, 9, c=10, sb=10, eb=10),
    s4=lambda: Par(8, 2, 14, 0.8, 4, 5, 13, 13, 9, c=10, sb=10, eb=10),
    s8=lambda: Par(32, 1, 16, 1.5, 8, 13, 14, 14, 8, c=16, sb=16, eb=16),
    tiny=lambda: Par(4, 1, 8, 0.5, 2, 13, 7, 7, 6, c=8, sb=8, eb=8),
)
if __name__ == '__main__':
    w = sys.argv[1]
    if w in SM:
        P = SM[w]()
    else:
        row, ka = w.split(',')
        P = mk(row, int(ka))
    if sys.argv[2] == 'm':
        mutants(w, P, int(sys.argv[3]))
    else:
        main(w, P, int(sys.argv[2]), int(sys.argv[3]))
