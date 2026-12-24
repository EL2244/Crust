# Parameter search for keeled nodes: the ledger bound B(p), wallet-proof parameters, keel and cover sizes, bytes per
# transaction.
# Hash bounds follow TurboSHAKE's claim (ePrint 2023/342). Form 'C' is the stated bound t^2(2^-(s+1)+2^-513); form 'W'
# is t over the work factor.
# Times come from the base page's cost model for one core, with the rates of rates.out for the steps that this page
# adds.
# Writes the five parameter sets to sets.json, which covers.py and figures.py read.
from math import *
import functools, json, os, sys
from multiprocessing import Pool

HERE = os.path.dirname(os.path.abspath(__file__))
RATE = {l.split()[0]: float(l.split()[1]) for l in open(HERE + '/rates.out') if l[0] != '#'}
sys.path.append(HERE + '/../registered-escrow-leaves')
from costs import ENCODED_BYTE, NATIVE, GATE, PRODUCT, MAP  # unit times in ns

# ms to prove one hash call: its gates, and committing its trace at rate 1/4
CALL = (19200 * GATE + 4 * 163 * 16 * ENCODED_BYTE) * 1e-6
EXTRA = 700 * 16  # bytes of a segment beside msg: record, roots, nonces and Lagrange values
TE = 2.0**59 * 4 * 2.0**32  # time of the extractor: 2^59 columns of 4 symbols, 2^32 steps per symbol
SHAPE = (368, 7116, 222, 148544)  # lanes m, k0, P, bytes of v, from shared/escrow-ledger-seal/decode.out
U = CALL / 0.045  # body() counts in units of 45 us


def J(n, D, mu):
    A = ceil(sqrt(n * (D - 1)) * (1 + 1 / (2 * mu)))
    return A, floor(n * (A - D + 1) / (A * A - n * (D - 1)))


@functools.lru_cache(None)
def path(size, sb):
    best = None
    a1 = 135 // sb
    a2 = 271 // sb
    for h2 in range(0, 7):
        for h1 in range(0, 18):
            c = ceil(size / (a1**h1 * a2**h2))
            if c > 8:
                continue
            cost = h1 + 2 * h2 + c * sb / 136
            by = (h1 * (a1 - 1) + h2 * (a2 - 1) + c) * sb
            if best is None or cost < best[0]:
                best = (cost, by, h1 + h2 + 1, h1 + 2 * h2, c)
    return best


def WK(s, K):
    k = K + 1
    return min(254, log2(k / e) + s * (1 - 1 / k) - 1 - 2 / k)


def Wc(s):
    return -0.5 * log2(2.0**-s + 2.0**-512) - 1


def adv(form, s, t):
    return t * t * (2.0 ** -(s + 1) + 2.0**-513) if form == 'C' else t / 2.0 ** Wc(s)


def ecx(nt, bt, tau):
    return max(comb(nt - tau + j, j) / 2.0 ** (bt * j) for j in range(tau + 1)) / comb(nt, tau)


NODE = {100: dict(sl=216, Kl=128, bl=12, bw=16, sG=216, eN=105), 120: dict(sl=256, Kl=64, bl=14, bw=18, sG=256, eN=125)}


def terms(
    Q,
    Tp,
    p0,
    form,
    lam,
    m,
    n,
    t,
    D,
    mu,
    A,
    L,
    h,
    b,
    b0,
    s1,
    K,
    sw,
    t2,
    n2,
    A2,
    L2,
    h2,
    s2,
    K2,
    nt,
    bt,
    tau,
    swd,
    rl=140,
    rw=10,
    rT=6,
    NT=2.0**31,
):
    N = NODE[lam]
    Qp = Q * 2.0**-b
    z = {}
    nl = ceil(nt / (1080 // bt))
    R = 2 * m + 143 + 2 * (tau + 1)
    E = 8 / 3 * (R + 1) * n * n * (mu + 0.5) ** 3 / (D - 1)
    z['e1'] = Qp * K * (L * (2 * m + 14) / 2.0**127 + (E + L * 2**19) / 2.0**256)
    z['cx'] = Qp * K * L * ecx(nt, bt, tau)
    z['e2'] = Qp * K2 * L2 * ((A - 1) / n) ** t
    z['lk'] = Q * 2.0**-b0 * ((A2 - 1) / n2) ** t2
    dig = lambda s, K: sqrt(8 * p0 * K * Qp * Tp / 2.0 ** WK(s, K))

    def tr(s, r, Q0, Nn, w):
        return min(
            sqrt(r * Q0 * Nn * adv(form, s, 2 * Tp)),
            sqrt(8 * p0 * r * (4 * sqrt(Nn) + 4 * w + 7) * (Q0 + r) * Tp / 2.0 ** Wc(s)),
        )

    f = 1.5 if sw <= 432 else 2
    z['d1'] = dig(s1, K)
    z['d2'] = dig(s2, K2)
    z['t1'] = tr(sw, 1, Qp, K * f * (n + nl), t * h + tau * 18 + 2)
    z['t2'] = tr(sw, 1, Qp, K2 * f * n2, t2 * h2 + 1)
    z['eN'] = Q * 2.0 ** -N['eN']
    z['nl'] = sqrt(
        8 * p0 * rl * N['Kl'] * (Q * 2.0 ** -N['bl'] + rl) * Tp * (2.0 ** -WK(N['sl'], N['Kl']) + 2.0 ** -Wc(512))
    )
    z['nw'] = sqrt(rw * Q * 2.0 ** -N['bw'] * adv(form, swd, 2 * Tp))
    z['nt'] = tr(512, rT, Q * 2.0 ** -N['bw'], NT, 2**12)
    z['k'] = Q * Q / 2.0 ** N['sG'] + Q * Q / 2.0**249 + adv(form, 256, Tp) + 2.0**-127
    return z


def bits(**kw):
    lo, hi = 40, 140
    for _ in range(40):
        x = (lo + hi) / 2
        if sum(terms(2.0**x, 4 * 2.0**x + TE, **kw).values()) < 0.5:
            lo = x
        else:
            hi = x
    return lo


def opt(a):
    lam, p0, form, s1, s2, sw, swd, nt, bt, tau, (m, k0, P, vb) = a
    b = 22
    sb = sw // 8
    best = None
    pt = path(ceil(nt / (1080 // bt)), sb)
    ct = tau * (1 + pt[3]) + pt[4] * sb / 136 + 4
    for K in (32, 48, 64, 96, 128):
        for K2 in (16, 32, 64, 128, 256):
            for b0 in (11, 12, 13, 14):
                for mu in (16, 32, 64, 128):
                    for t in range(45, 90):
                        k = k0 + t
                        D = k + P
                        n = 65535 // t * t
                        A, L = J(n, D, mu)
                        if 2.0 ** (lam - b) * K2 * 20 * ((A - 1) / n) ** t > 0.5:
                            continue
                        nv = ceil(vb / 2 / (D - 1))
                        rows = 2 * m + 159 + nv + 2 * (tau + 1)
                        col = 2 * rows
                        cc = ceil((col + 2 * sb + 34) / 136)
                        pc, pb, h = path(n // t, sb)[:3]
                        msg = (16 * k + t) * 16 + D * 32 + vb + tau * (5 + t) * 4
                        k2 = ceil(msg / 128)
                        ok = False
                        for mu2 in (3, 4, 8):
                            for t2 in range(25, 55):
                                n2 = 10**6 // t2 * t2
                                A2, L2 = J(n2, k2, mu2)
                                x = lam - b0 + t2 * log2((A2 - 1) / n2)
                                if not -9 < x < -1.5:
                                    continue
                                p2 = path(n2 // t2, sb)
                                kw = dict(
                                    p0=p0,
                                    form=form,
                                    lam=lam,
                                    m=m,
                                    n=n,
                                    t=t,
                                    D=D,
                                    mu=mu,
                                    A=A,
                                    L=L,
                                    h=h,
                                    b=b,
                                    b0=b0,
                                    s1=s1,
                                    K=K,
                                    sw=sw,
                                    t2=t2,
                                    n2=n2,
                                    A2=A2,
                                    L2=L2,
                                    h2=p2[2],
                                    s2=s2,
                                    K2=K2,
                                    nt=nt,
                                    bt=bt,
                                    tau=tau,
                                    swd=swd,
                                )
                                if sum(terms(2.0**lam, 4 * 2.0**lam + TE, **kw).values()) >= 0.5:
                                    continue
                                ok = True
                                calls = t * (cc + pc) + t2 * (p2[0] + 1) + 8 + ct
                                tot = (
                                    calls * CALL
                                    + (
                                        4 * (msg + EXTRA) * ENCODED_BYTE
                                        + NATIVE
                                        + 2.0**b0 * RATE['node_try_ns']
                                        + PRODUCT * t * (m * P + 4 * k)
                                    )
                                    * 1e-6
                                    + t2 * RATE['subtree_us'] * 1e-3
                                )
                                up = msg + t * (col + sb + 32 + pb) + n2 / 256 * sb + tau * (135 + pt[1])
                                if best is None or tot < best[0]:
                                    best = (
                                        tot,
                                        kw,
                                        dict(
                                            ms=tot,
                                            k2=k2,
                                            rows=rows,
                                            calls=round(calls),
                                            tagcalls=round(ct),
                                            upKB=round(up / 1e3),
                                            msg=msg,
                                            D=D,
                                            MB=round(n * col / 1e6),
                                            e2=round(t * log2((A - 1) / n), 1),
                                            posbits=round(t * log2(n / t)),
                                            B=nv * D * 2 + 144 * ceil(calls),
                                        ),
                                    )
                        if ok:
                            break
    return a, best


bq = lambda r, mu=16: r / 2 - log2(1 + 1 / (2 * mu))


# cap of at most 2^c nodes; ms to encode, to hash, for eight products per symbol in K3, and to grind
def keel(B, r, c, b, lam, sg):
    t = ceil((lam + 5 - b) / bq(r))
    N = B * 2**r / 64
    lv = max(0, ceil(log2(N) - c))
    cap = N / 2**lv * sg
    return (
        t,
        lv,
        t * (64 + sg * lv),
        cap,
        B * 2**r * RATE['keel_enc_ns_per_byte'] * 1e-6
        + 2 * N * RATE['keel_hash_ns'] * 1e-6
        + B / 16 * 8 * PRODUCT * 1e-6
        + 2**b * RATE['node_try_ns'] * 1e-6,
        N,
    )


# cost model: minimise parent's work plus later codewords; 64-byte nodes
def body(words, lam, g, front, P=55):
    hb = 64
    q = lambda r, last: ceil((lam + 6 - g + (0 if last else 6)) / bq(r))

    def op(N, qq, leaf):
        lv = max(0, log2(N) - log2(2 * qq))
        return qq * (leaf + lv * hb) + 2 * qq * hb, qq * (ceil((leaf + 1) / 136) + lv) + 2 * qq

    c = U + 0.3

    @functools.lru_cache(None)
    def rec(lg):
        best = (2**lg * 32 / 136 * c, 2**lg * 32, (), 2**lg * 32 / 136, 0) if lg <= 14 else (1e18, 0, (), 0, 0)
        for R in range(2, 8):
            if lg - R < 4:
                continue
            for r in range(2, 5):  # rates 1/4 to 1/16, whose lists have at most 2^6 members
                s = rec(lg - R)
                qq = q(r, s[2] == ())
                by, ca = op(2 ** (lg - R + r), qq, 2**R * 32)
                v = ca * c + 2 ** (lg + r + 5) / 1e6 * P + s[0]
                if v < best[0]:
                    best = (v, by + s[1], ((R, r, qq),) + s[2], ca + s[3], 2 ** (lg + r + 5) + s[4])
        return best

    best = None
    for lc in range(12, 26):
        C = 2**lc
        qq = q(2, False)
        by = ca = 0
        if sum(ceil(x / C) for x in words) > 1024:
            continue
        for x in words:
            a, b = op(C * 4, qq, ceil(x / C) * 16)
            by += a
            ca += b
        s = rec(lc + len(words) - 1)
        v = ca * c + s[0] + 8 * C * 50e-9 / 45e-6
        if best is None or v < best[0]:
            best = (v, by + s[1] + front, ca + s[3] + front / 136 + 140, lc, qq, s[2], s[4])
    return best


lg = lambda x: ceil(log2(x))


# listed rounds, with three variables to a round in the sumchecks of degree 2, and with one
def rounds(s5, s6, words, B, bd):
    lc, lev = bd[3], bd[5]
    rows = lg(max(ceil(x / 2**lc) for x in words))
    last = lc + len(words) - 1 - sum(R for R, _, _ in lev)
    # S8, K3, and the row rounds and last sumcheck of S10
    two = [max(lg(x) for x in words) - s6, lg(B / 16), rows, last] + [R for R, _, _ in lev]
    fixed = 1 + s5 + s6 + 1 + 1  # S4, S5, S6, S7, S9
    return fixed + sum(ceil(x / 3) for x in two), fixed + sum(two)


# a leaf node of n slots: keel (columns, levels, bytes, cap bytes, ms, length), digests, body bytes with the cap, calls
# of Check
def leaf(s, n):
    lam = s['lam']
    N = NODE[lam]
    g = max(18, int(log2(n)) + 11)
    words = ((s['msg'] + EXTRA) / 16 * n, s['calls'] * 163 * n)
    bd = body(words, lam, g, 45e3)
    kl = keel(s['B'] * n, 2, 15, max(20, int(log2(n)) + 12), lam, N['sG'] // 8)
    # the largest cube is the glue's, with 2^15 constraints
    rl = rounds(lg(s['t']) + lg(SHAPE[2]) + lg(s['m'] + 2 * s['tau'] + 2) + 15, lg(n), words, s['B'] * n, bd)
    rw = 5 + len(bd[5]) + 1
    return dict(
        keel=kl,
        rl=rl,
        rw=rw,
        dig=[r * N['sl'] // 8 + rw * (s['swd'] // 8 + 4) + n // 8 for r in rl],
        body=bd[1] + kl[3],
        check=bd[2] + kl[3] / 136,
        levels=bd[3:6],
        ms=kl[4] + (bd[6] * ENCODED_BYTE + (len(bd[5]) + 1) * 2**g * RATE['node_try_ns']) * 1e-6,
        mem=sum(words) * 64 + s['B'] * n * 4,
    )


def cover(s, lf, ch):  # a cover of ch leaf nodes and one older cover of its own size (a fixed point)
    lam = s['lam']
    N = NODE[lam]
    oc = 5000
    for _ in range(6):
        tot = ch * lf['check'] + oc
        cb = body((tot * 163,), lam, 20, 20e3)
        ck = keel(tot * 144, 4, 12, 24, lam, N['sG'] // 8)
        oc = cb[2] + ck[3] / 136
    rl = rounds(lg(tot) + 15, 0, (tot * 163,), tot * 144, cb)
    rw = 3 + len(cb[5]) + 1
    # proved calls, four products for each symbol of the children's bodies, keel, later codewords, grinds
    sec = (
        tot * CALL
        + ck[4]
        + (tot * 136 / 16 * 4 * 4 * PRODUCT + cb[6] * ENCODED_BYTE + (len(cb[5]) + 1) * 2**20 * RATE['node_try_ns'])
        * 1e-6
    ) / 1e3
    return dict(
        keel=ck,
        rl=rl,
        rw=rw,
        dig=[r * N['sl'] // 8 + rw * (s['swd'] // 8 + 4) + 4 * (ch + 1) for r in rl],
        body=cb[1] + ck[3],
        calls=tot,
        check=oc,
        levels=cb[3:6],
        sec=sec,
    )


def gross(s, n, ch):  # bytes on chain per transaction, with few and with many rounds
    lf = leaf(s, n)
    cv = cover(s, lf, ch)
    return [s['stub'] + (lf['keel'][2] + lf['dig'][i]) / n + (cv['keel'][2] + cv['dig'][i]) / ch / n for i in (0, 1)]


def total(s, n, ch=8):  # aggregator's ms per transaction; its share of the keel; its share of the cover
    lf = leaf(s, n)
    a = lf['ms'] / n
    c = cover(s, lf, ch)['sec'] * 1e3 / ch / n
    return s['ms'] + a + c, lf['keel'][4] / n, c


span = lambda g, less=0: [floor(g[0] - less), ceil(g[1] - less)]
KW = 'p0 form lam m n t D mu A L h b b0 s1 K sw t2 n2 A2 L2 h2 s2 K2 nt bt tau swd'.split()


def sets():
    return json.load(open(HERE + '/sets.json'))


if __name__ == '__main__':
    nt = 49 * 3**10
    for tau in (5, 6):
        print('tag error bits', nt, 22, tau, round(-log2(ecx(nt, 22, tau)), 2))
    # bits, p, form, sigma_1, sigma_2, sigma, sigma_w, tags, tag bits, tau
    jobs = [
        (100, 1, 'W', 192, 192, 512, 416, nt, 22, 5, SHAPE),
        (100, 0.5, 'W', 192, 192, 512, 416, nt, 22, 5, SHAPE),
        (100, 0.5, 'C', 192, 192, 336, 320, nt, 22, 5, SHAPE),
        (120, 0.5, 'C', 240, 256, 400, 400, nt, 22, 6, SHAPE),
        (120, 0.5, 'W', 240, 256, 512, 512, nt, 22, 6, SHAPE),
    ]
    with Pool(3) as pl:
        res = pl.map(opt, jobs, 1)
    out = []
    for i, (a, bst) in enumerate(res):
        kw, o = bst[1], bst[2]
        lam = a[0]
        s = {**kw, **o, 'stub': (a[3] + a[4]) // 8 + 20 * a[9]}
        out.append(s)
        print(
            'set',
            i + 1,
            {x: (round(v, 1) if isinstance(v, float) else v) for x, v in s.items()},
            'bits',
            round(bits(**kw), 2),
        )
        for n in (128, 1024, 4096, 8192):
            lf = leaf(s, n)
            cv = cover(s, lf, 8)
            g = gross(s, n, 8)
            tt = total(s, n)
            print(
                '    n',
                n,
                'keel',
                lf['keel'][:3],
                'columns 2^%.1f' % log2(lf['keel'][5]),
                'cap kB',
                round(lf['keel'][3] / 1e3),
                'rounds',
                lf['rl'],
                lf['rw'],
                'digests',
                lf['dig'],
                'body with cap kB',
                round(lf['body'] / 1e3),
                'Check calls',
                round(lf['check']),
                'levels',
                lf['levels'],
                'codewords GB',
                round(lf['mem'] / 1e9, 1),
                '| bytes',
                span(g),
                'net of 85',
                span(g, 85),
                'net of 101',
                span(g, 101),
                '| keel ms',
                round(tt[1], 1),
                'cover ms',
                round(tt[2], 1),
                'total ms',
                round(tt[0]),
            )
    json.dump(out, open(HERE + '/sets.json', 'w'), indent=0)
