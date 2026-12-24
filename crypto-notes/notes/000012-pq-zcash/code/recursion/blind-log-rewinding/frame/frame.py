# One slot of the merge proof of Section 5 at full size: the frame (F0 to F5), the forms for a child's log row, parsing,
# and Check.
# Check calls no oracle, so the coefficients that a log row fixes are drawn at random and a passing body is solved for.
from rows import *

up = lambda a, b: -(-a // b)
ncalls = lambda n: up(n + 8, 136)
ints = lambda b, w=16: [int.from_bytes(b[i : i + w], 'little') for i in range(0, len(b), w)]
byts = lambda l, w=16: b''.join(x.to_bytes(w, 'little') for x in l)
rb = lambda n: bytes(R.getrandbits(8) for _ in range(n))
# h appends 1f 80
pad = lambda m, tag: m + bytes(136 * ncalls(len(m)) - 8 - len(m)) + bytes([tag, 0, 0, 0, 0, 0])
H = lambda m, tag: h(pad(m, tag))
COL, RT, TR, WR, NR, SALT, PHI, FULL = 1, 2, 3, 4, 5, 6, 7, 1  # tags; messages use 10 to 17


def pows(x, n):
    o = [1]
    for _ in range(n - 1):
        o.append(mul(o[-1], x))
    return o


def psum(n, d, wt=None):  # sum over the points z < n of wt[z] z^i, for i < d
    o = [0] * d
    for z in range(n):
        p = 1
        for i in range(d):
            o[i] ^= sB(p, wt[z]) if wt else p
            p = mB(p, z)
    return o


def climb(leaf, sibs, index, tag):
    ss = []
    for x, s in enumerate(sibs):
        ss.append(s + leaf if index >> x & 1 else leaf + s)
        leaf = H(ss[-1], tag)
    return ss, leaf


FROB = [[1 << b for b in range(128)]]
for j in range(15):
    FROB.append([mul(x, x) for x in FROB[-1]])
root2 = lambda x, j: pw(x, 2 ** (128 - j))  # x^(1/2^j)
DUAL0 = next(s for s in range(65536) if all(trB(mB(s, 1 << j)) == (j == 0) for j in range(16)))


# ---------- types and log rows of children
class Row:
    """The log row of a child: type, roots, ranges and all coefficients that its challenges fix. No part of a body."""

    def __init__(s, type, c=0, J=0, w=2, k=0, ell=0, t=0, r=0, sub=0, depth=(), logn=0, loglist=0, salted=False):
        s.__dict__.update(locals())
        s.empty = c == 0
        if s.empty:
            s.strings = [('phi', 0, 128, PHI)]
            return s.place()
        s.m = 196 + c
        s.side = 4 * J + 3 * w
        s.np = 4 + 5 * c
        s.nsym = c * 64 * (4 * J + 2 * w) // 16
        s.steps = (up(ell, sub) - 1).bit_length()
        s.n2 = 5 * (s.side - 1) + 1
        s.len = [
            16 * s.np + 2 * c + 64 * sub,
            8 * (k + r),
            16 * c * 446,
            16 * c * s.n2,
            16 * c * (2 * s.m - 1),
            16 * (4 * c - 3),
            16 * k,
            2 * (k + 127),
        ]
        subs = R.sample(range(ell >> s.steps), t)
        s.pos = [(q << s.steps) + R.getrandbits(s.steps) for q in subs]
        # first leaf of the class of each round
        s.first = [R.getrandbits(d - logn) << logn for d in depth]
        s.psi = [
            [1 << 16 * i for i in range(4)] + [0] + [R.getrandbits(64) for _ in range(s.nsym - 5)] for _ in range(t)
        ]
        s.psh = [[0] * 4 + [1] + [R.getrandbits(16) for _ in range(s.nsym - 5)] for _ in range(t)]
        s.U0 = [[rk() for _ in range(s.np)] for _ in range(c)]
        s.L = [[rk() for _ in range(k)] for _ in range(c)]
        s.a = [R.getrandbits(256) for _ in range(64)]
        x1, x2, s.x3, s.x3p, x4, x5, th = (rk() for _ in range(7))
        s.S1, s.S2 = psum(64, 316), psum(s.side, s.n2)
        s.A0, s.A1 = psum(64, 64, [a % 2**128 for a in s.a]), psum(64, 64, [a >> 128 for a in s.a])
        s.X1, s.X2, s.X4, s.X5 = pows(x1, 316), pows(x2, s.n2), pows(x4, 2 * s.m - 1), pows(x5, 4 * c - 3)
        s.TH = [pows(root2(th, j) if j else th, k + 127) for j in range(16)]
        s.AL = [pows(i + 1, 4 * c - 3) for i in range(c)]
        s.Z = [pows(p, k + max(r, 127)) for p in s.pos]
        s.hank = [R.getrandbits(16) for _ in range(115)]
        s.b = [R.getrandbits(16) for _ in range(32)]
        s.strings = [('m', i, s.len[i], 10 + i) for i in range(8)]
        for p in range(t):
            s.strings += [('col', p, 2 * s.nsym, COL)] + [('rt', (p, x), 128, RT) for x in range(s.steps)]
        for i in range(8):
            s.strings += [('salt', i, 232, SALT)] * salted + [('tr', (i, x), 128, TR) for x in range(depth[i])]
        s.strings += [('wr', x, 128, WR) for x in range(logn)]
        s.strings += [('nr', (e, x), 128, NR) for e in range(c) for x in range(loglist)]
        s.check_calls = sum(ncalls(x[2]) for x in s.strings)
        s.strings += [('phi', x, 128, PHI) for x in range(16)]
        s.place()

    def place(s):
        # call 0 is the register, calls 1 and 2 hold the ports
        s.at, n = {}, 3
        for name, i, ln_, tag in s.strings:
            s.at[name, i] = n
            n += ncalls(ln_)
        s.used = n
        s.chained = {s.at[name, i] for name, i, _, _ in s.strings if name == 'm' and i}

    def split(s, ms):
        c, e = s.c, [ints(m) for m in ms[2:7]]
        return dict(
            z=ints(ms[0][: 16 * s.np]),
            chi=ints(ms[0][16 * s.np : 16 * s.np + 2 * c], 2),
            sub=ms[0][16 * s.np + 2 * c :],
            g=ints(ms[1], 8),
            gp=ints(ms[7], 2),
            Jp=e[3],
            v=e[4],
            P=[e[0][446 * i : 446 * i + 446] for i in range(c)],
            P2=[e[1][s.n2 * i : s.n2 * (i + 1)] for i in range(c)],
            J=[e[2][(2 * s.m - 1) * i : (2 * s.m - 1) * (i + 1)] for i in range(c)],
        )

    def shat(s, v):
        return dot(s.X4, gatesK(v[:1621]) + [dot(l, v) for l in s.L])

    def salted_post(s, d, salt):
        sy = ints(salt, 2)
        return byts([x ^ s.b[i] ^ dot(s.hank[i : i + 84], sy) for i, x in enumerate(ints(d, 2))], 2) + salt


def digests(ms):
    tau, d = b'', []
    for i in range(8):
        tau += pad(ms[i], 10 + i)
        d.append(h(tau))
        tau += b'\x1f\x80'
    return d


wleaf = lambda om: om.to_bytes(32, 'little') + bytes([FULL]) + bytes(31)


def make(row, move=None, point=None):
    """A body that passes Check, and the roots of the row. move: a round whose post stands at another place;
    point: a slot whose table value stands at another position than the pointer."""
    s, c = row, row.c
    g = [R.getrandbits(64) for _ in range(s.k + s.r)]
    gp = [R.getrandbits(16) for _ in range(s.k + 127)]
    cols, sub = [], [rb(64) for _ in range(s.sub)]
    sib = {'rt': [[rb(64) for _ in range(s.steps)] for _ in range(s.t)]}
    for p in range(s.t):
        f = [0] * 5 + [R.getrandbits(16) for _ in range(s.nsym - 5)]
        e = dot(s.Z[p], g) ^ dot(f, s.psi[p])
        f[4] = dot(s.Z[p], gp) ^ dot(f, s.psh[p])
        f[:4] = [e >> 16 * i & 65535 for i in range(4)]
        cols.append(byts(f, 2))
        sub[s.pos[p] >> s.steps] = climb(H(cols[p], COL), sib['rt'][p], s.pos[p], RT)[1]
    z = [rk() for _ in range(s.np)]
    chi = [R.getrandbits(s.loglist) for _ in range(c)]
    j = R.getrandbits(s.logn)
    v = [rk() for _ in range(s.k)]
    v[0] ^= dot([trB(x) for x in gp], s.TH[0]) ^ dot(s.TH[0], v)
    Jp = [rk() for _ in range(4 * c - 3)]
    Jp[0] ^= dot(s.X5, Jp) ^ s.shat(v)
    m3, m4, m5, nv, om = [], [], [], [], 0
    fix = lambda P, S, target: P.__setitem__(
        i := next(i for i, x in enumerate(S) if x), P[i] ^ mul(dot(S, P) ^ target, inv(S[i]))
    )
    for e in range(c):
        P1, Q0, Q1 = ([rk() for _ in range(n)] for n in (316, 64, 64))
        fix(P1, s.S1, dot(s.U0[e], z))
        o = 0
        for x in range(64):
            px = pows(x, 64)
            o ^= mt(s.a[x], dot(px, Q0) | dot(px, Q1) << 128, 8)
        P2 = [rk() for _ in range(s.n2)]
        fix(P2, s.S2, dot(s.X1, P1) ^ mul(s.x3, dot(s.X1, Q0)) ^ mul(s.x3p, dot(s.X1, Q1)))
        J = [rk() for _ in range(2 * s.m - 1)]
        J[s.m - 1] = dot(s.X2, P2)
        nv.append(mul(dot(s.X4, J), inv(dot(s.AL[e], Jp))))
        m3 += P1 + Q0 + Q1 + [o % 2**128, o >> 128]
        m4 += P2
        m5 += J
        om ^= o
    ms = [
        byts(z) + byts(chi, 2) + b''.join(sub),
        byts(g, 8),
        byts(m3),
        byts(m4),
        byts(m5),
        byts(Jp),
        byts(v),
        byts(gp, 2),
    ]
    assert [len(m) for m in ms] == s.len
    salts = [rb(168) for _ in range(8)]
    sib['tr'] = [[rb(64) for _ in range(d)] for d in s.depth]
    sib['wr'] = [rb(64) for _ in range(s.logn)]
    sib['nr'] = [[rb(64) for _ in range(s.loglist)] for _ in range(c)]
    b = dict(
        ms=ms,
        cols=cols,
        sib=sib,
        salts=salts,
        nv=nv,
        j=j,
        jtr=[j ^ (i == move) for i in range(8)],
        jnr=[x ^ (e == point) for e, x in enumerate(chi)],
    )
    reroot(s, b)
    return b


def posts(s, b):
    return [H(s.salted_post(d, b['salts'][i]), SALT) if s.salted else d for i, d in enumerate(digests(b['ms']))]


def omega(s, ms):
    return (
        lambda P: (lambda a, b: a | b << 128)(
            *(__import__('functools').reduce(int.__xor__, (p[444 + u] for p in P)) for u in (0, 1))
        )
    )(s.split(ms)['P'])


def reroot(s, b):  # the roots that a clock and V's tables would have for this body
    s.tr = [climb(p, b['sib']['tr'][i], s.first[i] + b['jtr'][i], TR)[1] for i, p in enumerate(posts(s, b))]
    s.wr = climb(wleaf(omega(s, b['ms'])), b['sib']['wr'], b['j'], WR)[1]
    s.nr = [climb(byts([b['nv'][e]]) + bytes(48), b['sib']['nr'][e], b['jnr'][e], NR)[1] for e in range(s.c)]


def Check(s, j, b):
    """Definition 3, computed directly. Returns the first test that fails."""
    e = s.split(b['ms'])
    for i, p in enumerate(posts(s, b)):
        if climb(p, b['sib']['tr'][i], s.first[i] + j, TR)[1] != s.tr[i]:
            return 'post %d' % (i + 1)
    if climb(wleaf(omega(s, b['ms'])), b['sib']['wr'], j, WR)[1] != s.wr:
        return 'evaluation'
    for c in range(s.c):
        if (
            e['chi'][c] >> s.loglist
            or climb(byts([b['nv'][c]]) + bytes(48), b['sib']['nr'][c], e['chi'][c], NR)[1] != s.nr[c]
        ):
            return 'table'
    for p in range(s.t):
        q = s.pos[p] >> s.steps
        f = ints(b['cols'][p], 2)
        if climb(H(b['cols'][p], COL), b['sib']['rt'][p], s.pos[p], RT)[1] != e['sub'][64 * q : 64 * q + 64]:
            return 'column'
        if dot(s.Z[p], e['g']) != dot(f, s.psi[p]) or dot(s.Z[p], e['gp']) != dot(f, s.psh[p]):
            return '(6)'
    for c in range(s.c):
        P1, Q0, Q1, o = e['P'][c][:316], e['P'][c][316:380], e['P'][c][380:444], 0
        for x in range(64):
            px = pows(x, 64)
            o ^= mt(s.a[x], dot(px, Q0) | dot(px, Q1) << 128, 8)
        if dot(s.S1, P1) != dot(s.U0[c], e['z']) or o != e['P'][c][444] | e['P'][c][445] << 128:
            return '(1)'
        if dot(s.S2, e['P2'][c]) != dot(s.X1, P1) ^ mul(s.x3, dot(s.X1, Q0)) ^ mul(s.x3p, dot(s.X1, Q1)):
            return '(2)'
        if e['J'][c][s.m - 1] != dot(s.X2, e['P2'][c]):
            return '(3)'
        if dot(s.X4, e['J'][c]) != mul(b['nv'][c], dot(s.AL[c], e['Jp'])):
            return '(4a)'
    if s.shat(e['v']) != dot(s.X5, e['Jp']):
        return '(4b)'
    if dot([trB(x) for x in e['gp']], s.TH[0]) != dot(s.TH[0], e['v']):
        return '(5)'


# ---------- the predicate of slot 1. Over a child: a path of 16 free turns from the child's z_0 to the parent's.
# Over the empty entry: z_0 = h(s), and (bit 0 of symbol 0) * (symbol 1) = symbol 2 in s.
def Phi(s, z, loc, bits, child_z0):
    if s.empty:
        y = ints(loc[0], 2)
        return z[4:9] == [0] * 5 and ints(H(loc[0], PHI)) == z[:4] and (y[0] & 1) * y[1] == y[2]
    sel = [ints(x[64 * t : 64 * t + 64]) for x, t in zip(loc, bits)]
    hs = [ints(H(x, PHI)) for x in loc]
    return z[4:9] == [s.type] + child_z0 and sel[0] == z[5:9] and sel[1:] == hs[:-1] and hs[-1] == z[:4]


def local(s, b):
    if s.empty:
        y = [R.getrandbits(16) | 1 for _ in range(64)]
        y[2] = y[1]
        loc = [byts(y, 2)]
        return ints(H(loc[0], PHI)) + [0] * 5 + [rk() for _ in range(5)], loc, [0]
    z0 = b['ms'][0][:64]
    t = R.getrandbits(16)
    loc, top = climb(z0, [rb(64) for _ in range(16)], t, PHI)
    return ints(top) + [s.type] + ints(z0) + [rk() for _ in range(5)], loc, [t >> x & 1 for x in range(16)]


# ---------- the frame: fixed by the parent's type alone
J, W, NP, POOL = 27, 2, 14, 13 * 64 * 27 + 4096
# first entry of the group, and its host
GROUPS = [((0, 1604), ('F5', 0)), ((1, 128), ('F4', 1, 2))]


def fixed(calls, wide, z):
    """The residues of F0 to F2, and the fixed side of F3 to F5."""
    res = {}
    for n, c in enumerate(calls):
        for i in range(4):
            res['F0', n, i] = (c[i] >> 1600 & 15) ^ 1 << i
        for i in range(3):
            d = [a ^ b for a, b in zip(gates(c[i])[73:145], gates(c[i + 1])[1:73])]
            res['F1', n, i] = int(any(d))  # 13 packs, each zero
    for e in range(NP):
        res['F2', e] = z[e] ^ sum(
            x << 16 * u for u, x in enumerate(gates(calls[1 + e // 8][0])[1 + 8 * (e % 8) : 9 + 8 * (e % 8)])
        )
    res['F3',] = calls[0][0] % 2**128
    for i in range(W):
        for e in range(1621):
            res['F4', i, e] = wide[i][e]
    for (i, e), host in GROUPS:
        val = 0
        for j in range(16):
            for b in range(128):
                if wide[i][e + j] >> b & 1:
                    val ^= FROB[j][b]
        res[host] = res.get(host, 0) ^ val
    return res


# ---------- the forms: weights on gates, computed from the child's log row alone. A term is (cell, gate, weight).
def forms(s, drop=()):
    F, count = {}, [1]
    const = lambda x: [(0, 0, x)]

    def sym(key, i, wt=1):  # symbol i of a string
        n = s.at[key] + i // 68
        t = [(4 * n, 1 + i % 68, wt)]
        return t + [(4 * n - 1, 73 + i % 68, wt)] if i >= 68 or n in s.chained else t

    def pack(key, i, wt=1, w=8):
        return [t for u in range(w) for t in sym(key, i + u, mul(wt, 1 << 16 * u))]

    def out(key, ln_, p):
        n = s.at[key] + ncalls(ln_) - 1
        return [(4 * n + 3, 73 + 8 * p + u, 1 << 16 * u) for u in range(8)]

    sel = lambda key, p: pack(key, 8 * p) + [(4 * s.at[key], 191 + p, 1)]
    port = lambda e: [(4 * (1 + e // 8), 1 + 8 * (e % 8) + u, 1 << 16 * u) for u in range(8)]
    index = lambda keys: [(4 * s.at[k], 195, 1 << x) for x, k in enumerate(keys)]
    lin = lambda key, i0, wts, w=8: [t for i, g in enumerate(wts) if g for t in pack(key, i0 + w * i, g, w)]

    def cond(name, terms):
        if name not in drop:
            F['F5', count[0], name] = terms
            count[0] += 1

    def path(name, leaf, keys, root):  # leaf, root: four forms each
        for x, k in enumerate(keys):
            for p in range(4):
                cond(name, sel(k, p) + leaf[p])
            leaf = [out(k, 128, p) for p in range(4)]
        for p in range(4):
            cond(name, leaf[p] + root[p])

    for name, i, ln_, tag in s.strings:  # capacities, filling, tags, padding
        n0, nc = s.at[name, i], ncalls(ln_)
        end = ints(pad(bytes(ln_), tag) + b'\x1f\x80', 2)
        for n in range(n0, n0 + nc):
            for p in range(4):
                cond('sponge', [(4 * n, 69 + p, 1)] + ([(4 * n - 1, 141 + p, 1)] if n > n0 or n in s.chained else []))
        for i0 in range(ln_ // 2, 68 * nc, 8):
            w = min(8, 68 * nc - i0)
            cond('sponge', pack((name, i), i0, 1, w) + const(sum(x << 16 * u for u, x in enumerate(end[i0 : i0 + w]))))
    cs = lambda b: [const(x) for x in ints(b)]
    if s.empty:
        k = ('phi', 0)
        for e in range(4, 9):
            cond('ports', port(e))
        for p in range(4):
            cond('phi', out(k, 128, p) + port(p))
        # bit 0 of a symbol is the trace of DUAL0 times it
        for j in range(16):
            F['F4', 1, 128 + j] = sym(k, 0, DUAL0)
        F['F4', 1, 66] = sym(k, 1)
        cond('phi', [(-2, 147, 1)] + sym(k, 2))
        return F, count[0]
    m = lambda i: ('m', i - 1)
    c = s.c
    o_chi = 8 * s.np
    o_sub = o_chi + c
    for p in range(s.t):  # 1
        prev = [out(('col', p), 2 * s.nsym, u) for u in range(4)]
        for x in range(s.steps):
            k = ('rt', (p, x))
            for u in range(4):
                cond('columns', pack(k, 32 * (s.pos[p] >> x & 1) + 8 * u) + prev[u])
            prev = [out(k, 128, u) for u in range(4)]
        for u in range(4):
            cond('columns', prev[u] + pack(m(1), o_sub + 32 * (s.pos[p] >> s.steps) + 8 * u))
    wk = [('wr', x) for x in range(s.logn)]  # 2
    om = [[t for e in range(c) for t in pack(m(3), 8 * (446 * e + 444 + u))] for u in (0, 1)]
    path('evaluation', om + [const(FULL), []], wk, cs(s.wr))
    for i in range(8):  # 3
        leaf = [out(m(i + 1), s.len[i], p) for p in range(4)]
        if s.salted:
            k = ('salt', i)
            for p in range(4):
                t = leaf[p] + pack(k, 8 * p) + const(sum(s.b[8 * p + u] << 16 * u for u in range(8)))
                cond(
                    'salt',
                    t
                    + [
                        y
                        for l in range(84)
                        for y in sym(k, 32 + l, sum(s.hank[8 * p + u + l] << 16 * u for u in range(8)))
                    ],
                )
            leaf = [out(k, 232, p) for p in range(4)]
        tk = [('tr', (i, x)) for x in range(s.depth[i])]
        path('posts', leaf, tk, cs(s.tr[i]))
        cond('place %d' % (i + 1), index(tk) + index(wk) + const(s.first[i]))
    for e in range(c):  # 4 and 6
        nk = [('nr', (e, x)) for x in range(s.loglist)]
        for p in (1, 2, 3):
            cond('table', sel(nk[0], p))
        path('table', [out(nk[0], 128, p) for p in range(4)], nk[1:], cs(s.nr[e]))
        cond('pointer %d' % (e + 1), index(nk) + sym(m(1), o_chi + e))
        F['F4', 1, e] = sel(nk[0], 0)
        F['F4', 1, 64 + e] = lin(m(6), 0, s.AL[e])
        cond('(4a)', lin(m(5), 8 * (2 * s.m - 1) * e, s.X4) + [(-2, 145 + e, 1)])
        o, o2, X = 8 * 446 * e, 8 * s.n2 * e, s.X1[:64]  # 5
        cond('(1)', lin(m(3), o, s.S1) + lin(m(1), 0, s.U0[e]))
        cond('(1)', lin(m(3), o + 8 * 316, s.A0) + lin(m(3), o + 8 * 380, s.A1) + pack(m(3), o + 8 * 444))
        cond(
            '(1)',
            lin(m(3), o + 8 * 316, s.A1)
            + lin(m(3), o + 8 * 380, [a ^ mul(b, 1 << 64) for a, b in zip(s.A0, s.A1)])
            + pack(m(3), o + 8 * 445),
        )
        cond('(2)', lin(m(4), o2, s.S2) + lin(m(3), o, s.X1 + [mul(s.x3, y) for y in X] + [mul(s.x3p, y) for y in X]))
        cond('(3)', lin(m(4), o2, s.X2) + pack(m(5), 8 * ((2 * s.m - 1) * e + s.m - 1)))
    for p in range(s.t):
        cond('(6)', lin(m(2), 0, s.Z[p][: s.k + s.r], 4) + lin(('col', p), 0, s.psi[p], 1))
        cond('(6)', lin(m(8), 0, s.Z[p][: s.k + 127], 1) + lin(('col', p), 0, s.psh[p], 1))
    for e in range(1621):  # 7 and 8
        F['F4', 0, e] = lin(m(8), 0, s.TH[e - 1604], 1) if 1604 <= e < 1620 else pack(m(7), 8 * e)
    Lw = [dot(s.X4[196 : 196 + c], [l[e] for l in s.L]) for e in range(s.k)]
    cond('(4b)', [(-1, g, s.X4[g]) for g in range(196)] + lin(m(7), 0, Lw) + lin(m(6), 0, s.X5))
    F['F5', 0] = lin(m(7), 0, s.TH[0][: s.k])
    cond('ports', port(4) + const(s.type))  # 9
    for p in range(4):
        cond('ports', port(5 + p) + pack(m(1), 8 * p))
    path('phi', [port(5 + p) for p in range(4)], [('phi', x) for x in range(16)], [port(p) for p in range(4)])
    if 'register' not in drop:
        F['F3',] = index(wk) + [t for e in range(c) for t in sym(m(1), o_chi + e, 1 << 64 + 16 * e)]
    return F, count[0]


def broken(F, calls, wide, z, drop=()):
    """Names of the equations that fail."""
    res = fixed(calls, wide, z)
    G = {4 * n + i: gates(r) for n, c in enumerate(calls) for i, r in enumerate(c)}
    for i in range(W):
        G[-1 - i] = gatesK(wide[i])
    for k, terms in F.items():
        v = res.get(k, 0)
        for cell, g, wt in terms:
            x = G[cell][g]
            if x:
                v ^= mul(wt, x)
        res[k] = v
    return sorted({k[2] if k[0] == 'F5' and len(k) > 2 else k[0] for k, v in res.items() if v and k not in drop})


def lay(s, b, z, loc, bits, mask=0):
    """Rows for a body and local data, as the proof of Lemma 8 fills them."""
    S, sl, reg, wide = (
        {('phi', x): y for x, y in enumerate(loc)},
        {('phi', x): t for x, t in enumerate(bits)},
        0,
        [[0] * 1621 for _ in range(W)],
    )
    if s.empty:
        y = ints(loc[0], 2)
        wide[1][128:144] = [mB(y[0], DUAL0)] * 16
        wide[1][2] = y[0] & 1
        wide[1][66] = y[1]
    else:
        e = s.split(b['ms'])
        ds = digests(b['ms'])

        def put(name, tag, leaf, sibs, idx, key):
            for x, y in enumerate(climb(leaf, sibs, idx, tag)[0]):
                S[name, key(x)] = y
                sl[name, key(x)] = idx >> x & 1

        for i in range(8):
            S['m', i] = b['ms'][i]
            S['salt', i] = s.salted_post(ds[i], b['salts'][i])
            put('tr', TR, posts(s, b)[i], b['sib']['tr'][i], s.first[i] + b['jtr'][i], lambda x: (i, x))
        for p in range(s.t):
            S['col', p] = b['cols'][p]
            put('rt', RT, H(b['cols'][p], COL), b['sib']['rt'][p], s.pos[p], lambda x: (p, x))
        put('wr', WR, wleaf(omega(s, b['ms'])), b['sib']['wr'], b['j'], lambda x: x)
        for c in range(s.c):
            put('nr', NR, byts([b['nv'][c]]) + bytes(48), b['sib']['nr'][c], b['jnr'][c], lambda x: (c, x))
            wide[1][c], wide[1][64 + c] = b['nv'][c], dot(s.AL[c], e['Jp'])
            reg ^= e['chi'][c] << 64 + 16 * c
        reg ^= b['j']
        wide[0] = e['v'][:1621]
        wide[0][1604:1620] = [dot(e['gp'], s.TH[j]) for j in range(16)]
    back = lambda r: un(Linv(chinv(ln(r), Bits), Bits))
    calls = [rows_of(back(reg | mask << 256))] + [
        rows_of(int.from_bytes(byts(z[8 * i : 8 * i + 8]), 'little')) for i in (0, 1)
    ]
    st = 0
    for name, i, ln_, tag in s.strings:
        y = pad(S[name, i], tag) + b'\x1f\x80'
        if len(calls) not in s.chained:
            st = 0
        for o in range(0, len(y), 136):
            st ^= int.from_bytes(y[o : o + 136], 'little')
            calls.append(rows_of(st, sl.get((name, i), 0)))
            st = perm(st)
    assert len(calls) <= 64 * J
    return calls + [rows_of(0)] * (64 * J - len(calls)), wide


def invalid(s, calls, z):
    """Parse the matrix (states and selectors of first rows), then run Check and the predicate. None means valid."""
    ins = [un(Linv(chinv(ln(c[0]), Bits), Bits)) for c in calls[: s.used]]
    S, sl = {}, {}
    if [x for i in (1, 2) for x in ints(ins[i].to_bytes(200, 'little')[:128])][:NP] != z:
        return 'parse: ports'
    for name, i, ln_, tag in s.strings:
        n0, y = s.at[name, i], b''
        for n in range(n0, n0 + ncalls(ln_)):
            d = ins[n] ^ (perm(ins[n - 1]) if n > n0 or n in s.chained else 0)
            if d >> 1088:
                return 'parse: capacity'
            y += d.to_bytes(136, 'little')
        if y != pad(y[:ln_], tag) + b'\x1f\x80':
            return 'parse: padding'
        S[name, i], sl[name, i] = y[:ln_], calls[n0][0] >> 1620 & 1
    nphi = 1 if s.empty else 16
    loc, bits = [S['phi', x] for x in range(nphi)], [sl['phi', x] for x in range(nphi)]
    if s.empty:
        return 'parse: register' if calls[0][0] % 2**128 else None if Phi(s, z, loc, bits, None) else 'phi'
    ms = [S['m', i] for i in range(8)]
    e = s.split(ms)
    j = sum(sl['wr', x] << x for x in range(s.logn))
    if calls[0][0] % 2**128 != j ^ sum(x << 64 + 16 * c for c, x in enumerate(e['chi'])):
        return 'parse: register'
    other = lambda k, t: S[k][64 - 64 * t : 128 - 64 * t]
    sib = dict(
        rt=[[other(('rt', (p, x)), s.pos[p] >> x & 1) for x in range(s.steps)] for p in range(s.t)],
        tr=[[other(('tr', (i, x)), sl['tr', (i, x)]) for x in range(d)] for i, d in enumerate(s.depth)],
        wr=[other(('wr', x), sl['wr', x]) for x in range(s.logn)],
        nr=[[other(('nr', (c, x)), sl['nr', (c, x)]) for x in range(s.loglist)] for c in range(s.c)],
    )
    nv = [ints(other(('nr', (c, 0)), 1 - sl['nr', (c, 0)]))[0] for c in range(s.c)]
    b = dict(
        ms=ms,
        cols=[S['col', p] for p in range(s.t)],
        sib=sib,
        nv=nv,
        salts=[S['salt', i][64:] if s.salted else b'' for i in range(8)],
    )
    return Check(s, j, b) or (None if Phi(s, z, loc, bits, e['z'][:4]) else 'phi')
