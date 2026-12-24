#!/usr/bin/env python3
"""The constants of one build: parameters, sampler tables, pick tables, coder tables. Build(set, hash).header() is the C header."""
import os, sys, struct, hashlib, pickle
from fractions import Fraction as Fr
from math import isqrt, ceil, log, log2, sqrt
import numpy as np
from mpmath import mp, mpf
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + '/..')
from sets import SETS, weight, filters, SCALE
mp.prec = 400

# set: a_0, Delta, B, B_s, digest bytes, bytes of tau, bytes of Sigma
MORE = {1: (99, 328, 30190, 4022, 32, 935, 1766), 2: (113, 306, 30352, 3939, 32, 944, 1804), 3: (81, 306, 31754, 3691, 32, 944, 1905),
        4: (119, 300, 40662, 3954, 32, 1009, 1836), 5: (165, 963, 125308, 13274, 48, 1139, 2169), 6: (207, 887, 130265, 12453, 48, 1153, 2240)}
PRIMES = (8380417, 8378369)      # 1 modulo 512; products are exact below half their product
ORDER = (-3, -2, -1, 4, 3, 2, 1, 0)   # grid steps with computed weights; the last takes the remainder
UNIT, FRAC, STEP = 14, 10, 5     # the pick counts in 2^-14; exponents have 10 fractional bits, of which the table drops 5
CTX, SC = 16, 16                 # contexts of the hint; bits of the coder's frequencies
hi32 = lambda a, b: a * b >> 32
cen = lambda v, p: (v + p // 2) % p - p // 2
zsum = lambda w: mp.sqrt(mp.pi * 2 ** 28 / (w * mp.log(2)))   # sum of 2^(-w x^2 / 2^28) over Z, to a factor 1 + 2^-1120


def ntt(a, p, z):
    a, d, k = list(a), len(a), 0
    l = d // 2
    while l:
        for s in range(0, d, 2 * l):
            k += 1
            for j in range(s, s + l):
                t = a[j + l] * z[k] % p
                a[j], a[j + l] = (a[j] + t) % p, (a[j] - t) % p
        l //= 2
    return a


def freqs(p):
    """Cumulative frequencies out of 2^SC; every symbol keeps at least 1."""
    t = sum(p)
    f = [1 + int(x / t * (2 ** SC - len(p))) for x in p]
    f[max(range(len(p)), key=lambda i: p[i])] += 2 ** SC - sum(f)
    return [int(sum(f[:i])) for i in range(len(f) + 1)]


class Build:
    def __init__(b, i, hash):
        b.i, b.hash = i, hash
        b.d, b.k, b.l1, b.lk, b.l2, b.q, b.w1, b.w2, b.J, b.NL, M, b.M0 = SETS[i]
        b.a0, b.delta, b.B, b.Bs, b.lam, b.taulen, b.siglen = MORE[i]
        d, k, q, J = b.d, b.k, b.q, b.J
        b.m1, b.n, b.Jr, b.qbits, b.L = b.l1 * d, b.l2 * d, q // b.delta, q.bit_length(), 4 * b.NL
        b.s1, b.s2 = [float(zsum(w) / mp.sqrt(2 * mp.pi)) for w in (b.w1, b.w2)]
        b.R = ceil(Fr(str(M)) * b.L * 2 ** UNIT)                       # M L in units of the pick
        b.nT = 128 * b.M0 * b.R // (256 * b.L * 2 ** UNIT)
        b.filter, b.U = filters()[i], weight(i) << 6
        b.out = {'blake3': d, 'shake': 136 * d // 128}[hash]            # bytes of one hash output, shared by three queries
        b.part = b.out // 3
        x = hashlib.shake_256(b'list rejection, set %d' % i).digest(12 * b.n * (b.l1 + 2))
        v = np.frombuffer(x, '<u4') & (2 ** b.qbits - 1)
        v = v[v < q][:b.n * (b.l1 + 2)].astype(np.int64)
        b.A, b.b, b.bp = v[:b.n * b.l1].reshape(b.l2, b.l1, d), v[-2 * b.n:-b.n], v[-b.n:]
        b.cos = [int(mp.nint(2 ** 16 * mp.cospi(mpf(u) / d))) for u in range(2 * d)]
        b.first(); b.second(); b.pick(); b.coder()
        K = (mpf(q) / J) ** b.n * mpf(2) ** (33 * b.m1 + 32 * b.n) * 256 / b.M0 / zsum(b.w1) ** b.m1 / zsum(b.w2) ** b.n
        b.ke = int(mp.floor(mp.log(K, 2))) - 222
        b.K, b.kw = K, int(mp.floor(K / mpf(2) ** b.ke))
        b.exp2 = [[int(mp.floor(mpf(2) ** (223 - mpf(v * 16 ** j) / 2 ** 28))) for v in range(16)] for j in range(7)]
        words = lambda *a: b''.join(np.asarray(t, '<i8').tobytes() for t in a)
        b.pid = hashlib.shake_256(b'pid ' + hash.encode() + words(SETS[i][:10], MORE[i], b.filter, b.A, b.b, b.bp, [b.zbits, b.zlo, b.hlo], b.zc, b.hc)).digest(b.lam)
        b.ver = struct.unpack('<I', hashlib.shake_256(words([b.R, b.M0, b.nT, b.tail], b.cdf, b.expt, b.up)).digest(4))[0]

    def first(b):
        """P_1: weights W of |x| out of 2^32, and a sign. From nb to t_1 the weight is 1."""
        b.t1 = ceil(15 * b.s1) + 2 * b.k
        assert b.t1 <= 16 * b.s1
        Z = zsum(b.w1)
        D = [int(mp.ceil(mpf(2) ** (128 + (33 if x else 32) - mpf(b.w1 * x * x) / 2 ** 28) / Z)) for x in range(b.t1 + 1)]
        W = lambda e: [-(-v // e) for v in D]
        lo, up = 2 ** 128, 2 ** 128 + 2 ** 120
        while up - lo > 2 ** 90:
            m = (lo + up) // 2
            lo, up = (lo, m) if sum(W(m)) <= 2 ** 32 else (m, up)
        w = W(up)
        w[0] += 2 ** 32 - sum(w)
        b.e1 = float(max(Fr(v, x << 128) for v, x in zip(D, w)) - 1)
        b.nb = w.index(1)
        assert set(w[b.nb:]) == {1} and w[0] * 2.4 * b.s1 <= 2 ** 32
        b.cdf = [int(v) for v in np.cumsum([0] + w[:b.nb + 1])]

    rep = lambda b, j: (2 * j * b.q + b.J) // (2 * b.J)

    def step(b, u):
        """P_2 for the array u: the base index and the cumulative weights of the eight steps."""
        u = np.asarray(u, np.uint64)
        j0 = (u * np.uint64(b.jm) >> np.uint64(32)).astype(np.int64)
        T, f, s = np.array(b.expt, np.uint64), [], np.uint64(32)
        for o in ORDER:
            x = b.rep(j0 + o) - u.astype(np.int64)
            e = (x * x * 16 * b.w2).astype(np.uint64)
            lo = e & np.uint64(2 ** 32 - 1)
            t = T[lo >> np.uint64(23)]
            a = (lo << np.uint64(9) & np.uint64(2 ** 32 - 1)) * np.uint64(b.slope) >> s
            f.append(t - (t * a >> s) >> np.minimum(e >> s, np.uint64(63)))
        S = sum(f)
        e = np.uint64(2 ** 32) - S
        eps = e - np.uint64(b.tail + 16)
        assert (S <= 2 ** 32 - b.tail - 16).all()
        lam = eps + (eps * (e + (e * e >> s)) >> s)
        c = np.cumsum([0 * S] + [v + (v * lam >> s) + np.uint64(2) for v in f[:7]], axis=0)
        return j0, np.vstack([c, 0 * S + np.uint64(2 ** 32 - b.tail)]).astype(np.int64)

    def far(b, r):
        """The step and weight of point r of the tail."""
        return ((-4, 5)[r >> 3], 8) if r < 16 else (6 + (r - 16 >> 1) if r & 1 else -5 - (r - 16 >> 1), 1)

    def second(b):
        q, J = b.q, b.J
        b.jm, b.slope = J * 2 ** 32 // q, int(2 ** 32 * (1 - mpf(2) ** (-mpf(1) / 512)))
        b.reach = ceil((15 * b.s2 + 2 * b.k + 2) / (q // J)) - 1             # steps from -reach to reach + 1
        b.tail = 16 + 2 * (b.reach - 4)
        u = np.arange(q)
        D = lambda x: np.exp2(-b.w2 * x.astype(float) ** 2 / 2 ** 28) * (q / J) / float(zsum(b.w2))
        j0 = u * b.jm >> 32
        b.N = sum(D(b.rep(j0 + o) - u) for o in range(-12, 14))
        top = 2 ** 32 * (1 - mpf(2) ** -20) / b.N.max() * q / J / zsum(b.w2)
        b.expt = [int(top * mpf(2) ** (-mpf(v) / 512)) for v in range(512)]
        j0, c = b.step(u)
        P = {o: c[n + 1] - c[n] for n, o in enumerate(ORDER)}
        for r in range(b.tail):
            o, w = b.far(r)
            P[o] = w + 0 * u
        assert sorted(P) == list(range(-b.reach, b.reach + 2)) and (sum(P.values()) == 2 ** 32).all() and min(p.min() for p in P.values()) > 0
        b.e2 = max((D(b.rep(j0 + o) - u) / b.N * 2 ** 32 / p).max() for o, p in P.items()) * (1 + 1e-12) - 1
        b.t2 = int(min((u - b.rep(j0 - b.reach - 1)).min(), (b.rep(j0 + b.reach + 2) - u).min())) - 1
        b.wmax = sum(np.bincount((j0 + o) % J, p / 2 ** 32 / q, J) for o, p in P.items()).max() * J
        assert b.wmax <= 2 and (5 * q // J + 5) ** 2 * 16 * b.w2 < 2 ** 40

    def pick(b):
        """up[t] bounds 2^-h X_0 for every exponent h whose rounded value lies in cell t."""
        off = mpf(b.k * b.filter[1] * weight(b.i)) / 2 ** 38
        up = lambda t: min(b.R, int(mp.ceil(mpf(2) ** (UNIT - (2 ** STEP * t - mpf(b.k) / 2) / 2 ** FRAC - off))))
        n = 2 ** (15 - STEP)
        b.up, b.down = [up(t) for t in range(n)], [up(~t) for t in range(n)]
        b.kappa = float(mpf(2) ** (mpf(2 ** STEP + b.k) / 2 ** FRAC))
        assert b.R + b.up[0] < 2 ** 31

    def coder(b):
        v1, v2 = b.s1 ** 2 + b.k * (b.a0 ** 2 - 1) / 4, b.s2 ** 2 + b.k * (b.delta ** 2 - 1) / 12
        b.zbits = int(log2(sqrt(v1) / 5.5))
        W, g = 2 ** b.zbits, mpf(b.q) / b.J
        b.zlo, b.hlo = ceil(6 * sqrt(v1) / W), ceil(6 * sqrt(v2) / g) + 1
        b.zc = freqs([mp.ncdf(((s + 1) * W - mpf(1) / 2) / sqrt(v1)) - mp.ncdf((s * W - mpf(1) / 2) / sqrt(v1)) for s in range(-b.zlo, b.zlo)])
        b.hc = [freqs([mp.exp(-((h + mpf(1) / 2 - (x + mpf(1) / 2) / CTX) * g) ** 2 / (2 * v2)) for h in range(-b.hlo, b.hlo + 1)]) for x in range(CTX)]
        b.raw = b.m1 * b.zbits // 8

    def header(b):
        d, q, o = b.d, b.q, []
        arr = lambda t, n, a: o.append('static ' * (n not in ('CDF', 'REP', 'EXPT', 'PAIR')) + 'const %s %s[] = {%s};' % (t, n, ','.join(str(int(v)) + 'u' * (t == 'u32') + 'LL' * (t == 'i64') for v in np.asarray(a, object).ravel())))
        limbs = lambda v: [v >> 32 * j & 2 ** 32 - 1 for j in range(7)]
        R, (p0, p1) = 2 ** 32, PRIMES
        J3 = b.Jr ** 3
        sh = 32 - J3.bit_length()
        for n, v in dict(SET=b.i, D=d, K=b.k, L1=b.l1, LK=b.lk, L2=b.l2, Q=q, W1=b.w1, W2=b.w2, J=b.J, NL=b.NL, A0=b.a0, DELTA=b.delta, JR=b.Jr, BN=b.B, BS=b.Bs,
                         LAM=b.lam, TAULEN=b.taulen, SIGLEN=b.siglen, QBITS=b.qbits, SEG=b.R, NT=b.nT, OUT=b.out, PART=b.part, SHAKE=int(b.hash == 'shake'),
                         NB=b.nb, NBLOG=b.nb.bit_length() - 1, JM=b.jm, SLOPE=b.slope, REACH=b.reach, TAIL=b.tail, KE=b.ke, ZBITS=b.zbits, ZLO=b.zlo, HLO=b.hlo, RAW=b.raw,
                         P0=p0, P1=p1, CRT=cen(pow(p0, -1, p1) * R, p1), RQ=cen(R, q), P0Q=cen(p0 * R, q), R0=cen(R, p0), DIVSH=sh).items():
            o.append('#define %s %s' % (n, v if v >= 0 else '(%d)' % v))
        for n, v in dict(VER=b.ver, QINV=-pow(q, -1, R) % R, P1INV=-pow(p1, -1, R) % R, P0INV=-pow(p0, -1, R) % R, A0REJ=R % b.a0 ** 3, DIVV=(R * R - 1) // (J3 << sh) - R).items():
            o.append('#define %s %du' % (n, v))
        arr('u8', 'PID', list(b.pid))
        zf, zi, ah, sc = [], [], [], []
        for p in PRIMES:
            w = next(w for g in range(2, 99) for w in [pow(g, (p - 1) // (2 * d), p)] if pow(w, d, p) == p - 1)
            z = [pow(w, int(format(j, '0%db' % (d.bit_length() - 1))[::-1], 2), p) for j in range(d)]
            f, r = (lambda j: cen(z[j] * R, p)), (lambda j: cen(pow(z[j], -1, p) * R, p))
            order = passes(d)
            zf.append([p, cen(-pow(p, -1, R), R)] + [f(j) for ps in order for j in ps])
            zi.append([p, cen(-pow(p, -1, R), R)] + [r(j) for ps in order[::-1] for j in ps])
            c = R * pow(d, -1, p) % p
            ah += [cen(v * c, p) for row in b.A for t in zip(*(ntt(a.tolist(), p, z) for a in row)) for v in t]
            sc.append(cen(c * R, p))
        arr('i32', 'ZF', zf); arr('i32', 'ZI', zi); arr('i32', 'SCALE', sc); arr('i32', 'AH', ah)
        arr('i32', 'BV', b.b); arr('i32', 'BP', b.bp); arr('i32', 'COS', b.cos); arr('i64', 'FILTER', [v * b.U for v in b.filter])
        arr('u32', 'CDF', b.cdf); arr('u32', 'EXPT', b.expt); arr('i32', 'REP', [b.rep(j) for j in range(-b.reach, b.J + b.reach + 2)])
        arr('u16', 'UP', b.up); arr('u32', 'PAIR', [x + y for x, y in zip(b.up, b.down)])
        arr('u32', 'EXP2', [limbs(v) for t in b.exp2 for v in t]); arr('u32', 'KW', limbs(b.kw))
        arr('u16', 'ZC', [v & 65535 for v in b.zc]); arr('u16', 'HC', [v & 65535 for t in b.hc for v in t])
        arr('u8', 'ZS', [int(np.searchsorted(b.zc, v << 8, 'right')) - 1 for v in range(256)])
        return '// written by tables.py\n' + '\n'.join(o) + '\n'


def layers(d):
    """The transform's layers, merged into three passes: (first layer, layers)."""
    return [(0, 2), (2, 2), (4, 3)] if d == 128 else [(0, 3), (3, 2), (5, 3)]


def passes(d):
    """Indices of the roots in the order that each pass reads them."""
    return [[(2 ** a + t << e) + c for t in range(2 ** a) for e in range(n) for c in range(2 ** e)] for a, n in layers(d)]


def build(i, hash):
    """The build, kept in ./build with its header."""
    os.makedirs(HERE + '/build', exist_ok=True)
    f = HERE + '/build/set%d_%s' % (i, hash)
    if not os.path.exists(f + '.h') or os.path.getmtime(f + '.h') < os.path.getmtime(__file__):
        b = Build(i, hash)
        pickle.dump(b.__dict__, open(f + '.p', 'wb'))
        open(f + '.h', 'w').write(b.header())
        from reference import Scheme
        open(f + '.h', 'a').write('static const u8 KAT[] = {%s};\n' % ','.join(map(str, Scheme(i, hash).keygen(bytes(32), 0)[2])))
    b = Build.__new__(Build)
    b.__dict__ = pickle.load(open(f + '.p', 'rb'))
    return b

