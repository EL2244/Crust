# Failure counts of Addr, and counterexamples at small sizes for two mutants (inner test, dither).
# usage: toy_mutants.py bot ROW KA TAG N | uni SEED N | inner TAG N | dith
import sys
from toy import *

w = sys.argv[1]
if w == 'bot':
    row, ka, j, N = sys.argv[2], int(sys.argv[3]), sys.argv[4].encode(), int(sys.argv[5])
    s = S(mk(row, ka))
    c = {'edge': 0, 'sing': 0}
    for i in range(N):
        a = s.addr(hashlib.sha256(j + b'%d' % (i // 100)).digest(), b'%d' % i)
        if type(a) is str:
            c[a] += 1
    print('bottoms', row, ka, c, N)
if w == 'uni':
    P = mk('q27')
    s = S(P)
    rg = np.random.default_rng(int(sys.argv[2]))
    N = int(sys.argv[3])
    c = 0
    for i in range(N):
        M = s.N2(rg.integers(0, P.p, (2, 32)))
        c += s.solve(np.concatenate([M[:, :16], M[:, 32:48]], 1), np.zeros(32, I)) is None
    print('singular, uniform gamma', c, N)
if w == 'inner':  # q 4096, p 13: low = -158 has one top (7). Public beta at that edge fixes one place of m
    P = Par(4, 1, 12, 0.6, 2, 13, 11, 11, 9, c=10, sb=10, eb=10)
    s = S(P, 'inner')
    om = P.w() + P.q / P.p
    n = ps = ctl = nc = 0
    for i in range(1, int(sys.argv[3]) + 1):
        dk = hashlib.sha256(sys.argv[2].encode() + b'%d' % i).digest()
        g = s.xof(b'Fseed', dk, 32)
        a1 = s.X(g)[1]
        w1 = (s.mul('jf,jf->f', a1, s.key(dk)) + s.gau(b'Ferr', dk, P.n + 2 * P.nu)[P.n : P.n + P.nu]) % P.q
        e = (w1 == P.q // 2).any()
        if not e and i % 300:
            continue
        a = s.addr(dk, b'')
        if type(a) is str:
            continue
        r, c = np.argwhere(a['be'] == -158)[0] if e else (0, 0)
        h = a['h'].copy()
        h[r, 0] = (h[r, 0] + pow(-7 if r and c else 7, -1, 13) + 6) % 13 - 6
        cl = s.clue(a, dk, h=h)
        ok = s.rel(*cl)[0] and s.dist(s.x(a['sk'], *cl[:2]), om, -1) <= P.R1
        if e:
            n += 1
            ps += ok
        else:
            nc += 1
            ctl += ok
    print('inner deleted: edge addresses', ps, n, 'others', ctl, nc, 'p_0 %.4f' % 2 ** P.lp(om), 'keys drawn', i)
if w == 'dith':  # Delta_b 64 > Delta_v 2: a holder reads (Lf(v) - [h beta]) mod Delta_b/2
    P = Par(8, 2, 14, 0.8, 4, 5, 13, 8, 13, c=10, sb=10, eb=10)
    for m in ('dith', ''):
        s = S(P, m)
        y = z = 0
        for i in range(500):
            a, f = good(s, b'a%d' % i), good(s, b'f%d' % i)
            v = s.clue(a, b'%d' % i)[1]
            t = lambda b: abs((s.Lf(v, s.tv, P.Dv) - s.N2(b['be']) @ b['h'].ravel() + 16) % 32 - 16).max() <= P.Bv
            y += t(a)
            z += t(f)
        print('dither', m or 'kept', 'holder test: own', y, 'other', z, 'of 500; Bv', P.Bv)
