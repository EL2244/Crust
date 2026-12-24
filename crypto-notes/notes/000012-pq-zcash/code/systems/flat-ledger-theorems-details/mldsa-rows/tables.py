# Lays out the tables of a type of class 2 that verifies ML-DSA (S6), checks their form, and evaluates them on bits.
# usage: tables.py 44|65|87. The gadgets are those of rows.py, traced into circuits that read a row only by position.
# A row has 1,664 bits. No symbol reads the first 64, so the masking bits H are free for any t' <= 62. Keccak rows are those of S1.
# Addresses: local (strip, row block, place, i; j), link (level, group, index; j), chain (number; j) and tie (number; j), with j < 128.
import os, random, hashlib
import numpy as np
import rows as m
from rows import SET, K, L, TAU, OM, G1, MD, CB, VW, NB, NP, ZB, WB, B0, L1, NG, NH, q, I2, H23, H24, MM, Z, val, cst
u8 = np.uint8

# ---- tracing: a wire has values on all rows of its kind, the degree that rows.py assigns, and a node of the kind's circuit
class Wire:
    def __init__(s, v, d, n): s.v, s.d, s.n = v, d, n; assert d <= 4
    def __xor__(s, o): return Wire(s.v ^ o.v, max(s.d, o.d), Row.cur.node('x', s.n, o.n))
    def __and__(s, o): return Wire(s.v & o.v, s.d + o.d, Row.cur.node('a', s.n, o.n))
    def __invert__(s): return s ^ m.ONE
m.ZERO, m.ONE = Wire(u8(0), 0, 0), Wire(u8(1), 0, 1)
ZERO, ONE = m.ZERO, m.ONE
class Row(m.R):
    def __init__(s, N):
        s.N, s.bits, s.pubs, s.eqs, s.outs = N, [], [], [], []
        s.nodes, s.ix = [('c', 0, 0), ('c', 1, 0)], {}; Row.cur = s
    def node(s, op, a, b):
        if op in 'xa': a, b = min(a, b), max(a, b)
        if op == 'x' and (a == 0 or a == b): return b if a == 0 else 0
        if op == 'a' and a < 2: return b if a else 0
        if (op, a, b) not in s.ix: s.ix[op, a, b] = len(s.nodes); s.nodes.append((op, a, b))
        return s.ix[op, a, b]
    def com(s, v): s.bits.append(np.broadcast_to(np.asarray(v, dtype=u8), (s.N,))); return Wire(s.bits[-1], 1, s.node('b', 63 + len(s.bits), 0))
    def pubw(s, x, n):
        o = []
        for i in range(n): s.pubs.append((x >> i & 1).astype(u8)); o.append(Wire(s.pubs[-1], 1, s.node('p', len(s.pubs) - 1, 0)))
        return o
    def eq(s, f, a, b=ZERO): s.eqs.append((a ^ b).n)
    def out(s, w):
        "registers wires as symbols that other rows read, and returns their numbers"
        s.outs += [x.n for x in w]; return np.arange(len(s.outs) - len(w), len(s.outs))
    def pos(s, w): return np.array([s.nodes[x.n][1] for x in w])
    def ge(s, f, x, c):
        "the comparison of rows.py, with the same polynomials and set bits. A step is g -> A g + B, and a third step is joined to the second, so that the depth stays 2"
        g, old = ONE, None
        for i, b in enumerate(x):
            if g.d == 4: g = s.fix(f, g)
            A, B = (b, ZERO) if c >> i & 1 else (~b, b)
            if g is ONE and not c >> i & 1: continue
            new = Wire(*(lambda w: (w.v, 4, w.n))(((A & old[1]) & old[0]) ^ (A & old[2]) ^ B)) if g.d == 3 else (A & g) ^ B
            old, g = (g, A, B), new
        return g
    def shape(s):
        "degree, depth and products of the symbols, read off the circuit"
        dg, dp, use = [], [], [0] * len(s.nodes)
        for op, a, b in s.nodes:
            dg.append(0 if op == 'c' else 1 if op in 'bp' else max(dg[a], dg[b]) if op == 'x' else dg[a] + dg[b])
            dp.append(0 if op in 'cbp' else max(dp[a], dp[b]) + (op == 'a'))
        sy = s.eqs + s.outs
        for n in sy: use[n] = 1
        for n in range(len(s.nodes) - 1, 1, -1):
            if use[n] and s.nodes[n][0] in 'xa': use[s.nodes[n][1]] = use[s.nodes[n][2]] = 1
        low = min(a for op, a, b in s.nodes if op == 'b')
        return max(dg[n] for n in sy), max(dp[n] for n in sy), sum(u and x[0] == 'a' for u, x in zip(use, s.nodes)), low
    def run(s, rows, pubs):
        "the symbols on the given rows and public rows"
        r, p, v = np.packbits(rows.T, axis=1), np.packbits(pubs.T, axis=1), []
        for op, a, b in s.nodes: v.append(np.full(r.shape[1], 255 * a, u8) if op == 'c' else r[a] if op == 'b' else p[a] if op == 'p' else v[a] ^ v[b] if op == 'x' else v[a] & v[b])
        f = lambda l: np.unpackbits(np.array([v[n] for n in l]), axis=1)[:, :len(rows)] if l else None
        return f(s.eqs), f(s.outs)

# ---- Keccak on lanes: arrays [25, N] of 64-bit words
RC, x = [], 1
for _ in range(24):
    c = 0
    for j in range(7):
        c |= (x & 1) << (1 << j) - 1
        x = (x << 1 ^ (x >> 7) * 0x71) & 255
    RC.append(c)
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
PI = [i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5) for i in range(25)]
rol = lambda a, r: a if r % 64 == 0 else a << np.uint64(r % 64) | a >> np.uint64(64 - r % 64)
def lin(A):
    C = A[0:5] ^ A[5:10] ^ A[10:15] ^ A[15:20] ^ A[20:25]; B = A.copy()
    for i in range(25): B[PI[i]] = rol(A[i] ^ C[(i + 4) % 5] ^ rol(C[(i + 1) % 5], 1), RHO[i])
    return B
def linv(B):
    A = np.array([rol(B[PI[i]], -RHO[i]) for i in range(25)]); P = A[0:5] ^ A[5:10] ^ A[10:15] ^ A[15:20] ^ A[20:25]
    C = np.array([P[i] ^ P[(i + 2) % 5] ^ P[(i + 3) % 5] for i in range(5)])
    for t in range(6): C = np.array([C[i] ^ C[(i - (1 << t)) % 5] ^ rol(C[(i + (1 << t)) % 5], 1 << t) for i in range(5)])
    return np.array([A[i] ^ C[i % 5] ^ P[i % 5] for i in range(25)])
nxt = lambda A, k: A[[i // 5 * 5 + (i + k) % 5 for i in range(25)]]
chi = lambda B: B ^ (~nxt(B, 1) & nxt(B, 2))
chinv = lambda Y: Y ^ (~nxt(Y, 1) & nxt(chi(Y), 2))
lanes = lambda b: np.packbits(b, axis=1, bitorder='little').view('<u8').T.copy()
bits = lambda A: np.unpackbits(np.ascontiguousarray(A.T).view(u8), axis=1, bitorder='little')
tobits = lambda by: np.unpackbits(np.frombuffer(by, u8), bitorder='little')
def keccak_symbols(rows, pubs):
    "Fw, L Fw, the inverse of chi, and In, on rows whose public rows hold three round constants"
    r, c = lanes(rows[:, 64:]), lanes(pubs[:, :192]); s = r.copy(); s[0] ^= c[0]
    for i in (1, 2): s = chi(lin(s)); s[0] ^= c[i]
    y = chinv(r); return dict(fw=bits(s).T, lfw=bits(lin(s)).T, inv=bits(y).T, inp=bits(linv(y)).T)

# ---- the grid and its tables
class Type:
    def __init__(s, blocks):
        s.G = np.zeros((8192 * blocks, 1664), u8); s.P = np.zeros((8192 * blocks, 713), u8)
        s.free, s.first = [32] * (64 * blocks), []; s.kinds, s.krows, s.E, s.slot, s.count = {}, [], [], {}, dict(chain=0, tie=0)
    def places(s, n):
        "n neighbouring places in one strip; a row is numbered 4 (32 strip + place) + o"
        t = next(t for t, f in enumerate(s.free) if f >= n); s.free[t] -= n; return 32 * t + 32 - s.free[t] - n
    def put(s, name, r, at):
        assert len(r.bits) <= 1600
        s.G[at, 64:64 + len(r.bits)] = np.array(r.bits).T
        if r.pubs: s.P[at, :len(r.pubs)] = np.array(r.pubs).T
        if name in s.kinds: k = s.kinds[name]; assert k[0].nodes == r.nodes and k[0].outs == r.outs; s.kinds[name] = (k[0], np.concatenate([k[1], at]))
        else: s.kinds[name] = (r, at)
        e = np.arange(len(r.eqs)); assert len(e) <= 2048
        s.add(name, 'local', (at // 4 * 64 + at % 4 * 16)[:, None] + e // 128, e % 128, [('eq.' + name, at[:, None], e)])
    def rows(s, n): return np.concatenate([4 * s.places(1) + np.arange(4) for _ in range(-(-n // 4))])[:n]
    def add(s, fam, kind, addr, j, terms, const=0):
        "bit equations: the XOR of the terms, each (symbols, row, number), equals const"
        s.E.append((fam, kind, *np.broadcast_arrays(addr, j), terms, const))
    def local(s, fam, row, n, terms, const=0):
        p = row // 4; a = s.slot.get(p, 0); s.slot[p] = a + -(-n // 128); assert s.slot[p] <= 64; e = np.arange(n)
        s.add(fam, 'local', 64 * p + a + e // 128, e % 128, terms, const)
    def number(s, fam, kind, shape, terms, const=0):
        "shape (groups, n): each group of n bit equations takes the next addresses of its kind"
        g, n = shape; w = -(-n // 128); e = np.arange(n); a = s.count[kind]; s.count[kind] += g * w
        s.add(fam, kind, a + w * np.arange(g)[:, None] + e // 128, e % 128, terms, const)
    def sponge(s, data, rounds, calls):
        "runs the calls on the padded blocks of data, then squeezes; returns the first and last row of each call, and the outputs"
        h = rounds // 12; st = np.zeros((25, 1), np.uint64); F, T, O = [], [], []; e = np.arange(1600)
        for c in range(calls):
            if c % (32 // h) == 0: p = s.places(h * min(calls - c, 32 // h))
            blk = data[136 * c:136 * c + 136].ljust(200, b'\0'); st = st ^ np.frombuffer(blk, '<u8')[:, None]; a = 4 * p; p += h
            for r in range(rounds):
                st = chi(lin(st))
                if r % 3 == 0: s.G[a + r // 3, 64:] = bits(st)[0]; s.P[a + r // 3, :192] = tobits(np.array(RC[24 - rounds + r:][:3], '<u8').tobytes()); s.krows.append(a + r // 3)
                st[0] ^= np.uint64(RC[24 - rounds + r])
            for o in range(1, 4 * h): s.local('junction', a + o, 1600, [('lfw', a + o - 1, e), ('inv', a + o, e)])
            F.append(a); s.first.append(a); T.append(a + 4 * h - 1); O.append(st.tobytes())
        return np.array(F), np.array(T), O
    def fixed(s, fam, F, T, c, e, const):
        "bits e of the block that call c absorbs are constants or public"
        t = [('inp', F[c], e)] + ([('fw', T[c - 1], e)] if c else [])
        if c and F[c] // 128 != T[c - 1] // 128: s.number(fam, 'chain', (1, len(e)), t, const)
        else: s.local(fam, F[c], len(e), t, const)
    def absorbed(s, F, T, b):
        "the terms that read bit b of a sponge's input, for an array b"
        c, e = b // 1088, b % 1088; return [('inp', F[c], e), ('fw', np.where(c > 0, T[c - 1], -1), e)]
    def values(s):
        V = {}
        for name, (r, at) in s.kinds.items():
            ix = np.full(len(s.G), -1); ix[at] = np.arange(len(at)); e, o = r.run(s.G[at], s.P[at]); V['eq.' + name], V['out.' + name] = (e, ix), (o, ix)
        kr = np.array(s.krows); ix = np.full(len(s.G), -1); ix[kr] = np.arange(len(kr))
        for k, v in keccak_symbols(s.G[kr], s.P[kr]).items(): V[k] = (v, ix)
        return V
    def false(s):
        "the families with a false bit equation. A term on row -1 is absent"
        V, bad = s.values(), set()
        for fam, kind, addr, j, terms, const in s.E:
            x = np.zeros(addr.shape, u8) ^ const
            for sy, row, n in terms:
                v = s.G[row, n] if sy == 'bit' else V[sy][0][n, V[sy][1][row]]
                x = x ^ np.where(np.asarray(row) >= 0, v, 0).astype(u8)
            if x.any(): bad.add(fam)
        return bad
    def form(s):
        "tests that each bit equation is alone at its address and that local ones read one strip; counts equations, addresses and pairs (row, address)"
        o = {}
        for kind in ('local', 'link', 'chain', 'tie'):
            E = [e for e in s.E if e[1] == kind]; key = np.concatenate([(e[2] * 128 + e[3]).ravel() for e in E]); assert len(np.unique(key)) == len(key) and max(e[3].max() for e in E) < 128
            ad = np.unique(key // 128); ends = set()
            for fam, _, addr, j, terms, c in E:
                for sy, row, n in terms:
                    row = np.broadcast_to(row, addr.shape); live = row >= 0
                    if kind == 'local': assert (row[live] // 128 == addr[live] // 2048).all()
                    else: ends.update(np.unique(addr[live].astype(np.int64) << 20 | row[live]).tolist())
            w = int(ad.max()).bit_length(); pop = max(bin(int(a)).count('1') for a in ad)
            o[kind] = dict(equations=len(key), addresses=len(ad)) if kind == 'local' else dict(equations=len(key), addresses=len(ad), bits=w, degree=pop + (kind != 'link'), pairs=len(ends))
        assert min(e[2].min() for e in s.E if e[1] == 'link') > 0
        seen = np.zeros((len(s.G), 1600), bool)   # every input bit of every call stands in an equation
        for fam, _, addr, j, terms, c in s.E:
            for sy, row, n in terms:
                if sy == 'inp': row, n = np.broadcast_arrays(row, n); seen[row[row >= 0], n[row >= 0]] = True
        assert seen[s.first].all()
        return o

tail = lambda tag, n: (n | tag << 51 | 0x9f << 56).to_bytes(8, 'little')     # the last lane of a call of h; the tags are those of the toy chain
VK, ST = 1, 22
def hpad(d, tag, n): return d + bytes(-(len(d) + 8) % 136) + tail(tag, n)
def spad(d): d = bytearray(d + b'\x1f' + bytes(-(len(d) + 1) % 136)); d[-1] |= 0x80; return bytes(d)
REST = 108   # calls of S1 for two inputs and the plan, less vk and st: 1 + 2 * 50 + 2 + 4 + 1
def build(blocks, tr, B, Mp, ct, u, h, k, port=None):
    t = Type(blocks); ar = np.arange
    for _ in range(-(-REST // 16)): t.places(32)   # sixteen calls to a strip, each beside a place of copies and AND rows
    def consts(fam, F, T, data, lo, hi=None):
        "the input bits outside [lo, hi) and all capacities are fixed"
        b = tobits(data)
        for c in range(len(F)):
            e = ar(1600); g = 1088 * c + e; keep = (e >= 1088) | (g < lo) | (g >= (lo if hi is None else hi)); e = e[keep]
            t.fixed(fam, F, T, c, e, np.where((e < 1088) & (1088 * c + e < len(b)), b[np.minimum(1088 * c + e, len(b) - 1)], 0).astype(u8))
    # the stream, the key hashes and their tree
    nct = CB + 32 * ZB * L + 32 * K; d = hpad(k, ST, 0); sF, sT, sO = t.sponge(d, 12, -(-nct // 136)); consts('stream in', sF, sT, d, 0, 256)
    stream = b''.join(o[:136] for o in sO)[:nct]
    plain = ct + m.pack(u.flatten(), ZB) + m.pack(h.flatten(), 1)
    if port is None: port = bytes(a ^ b for a, b in zip(plain, stream))
    kh = []
    for s4 in range(64):
        d = hpad(m.pack(B[:, :, 4 * s4:4 * s4 + 4].flatten(), 24), VK, s4); F, T, O = t.sponge(d, 12, len(d) // 136); consts('key pad', F, T, d, 0, 96 * K * L1); kh.append((F, T, O))
    lv = [(T[-1], O[-1][:64]) for F, T, O in kh]; n = 64; e = ar(512)
    while True:
        top = len(lv) == 1; nx = []
        for i in range(0, len(lv), 2):
            d = hpad((tr if top else lv[i][1]) + lv[i + 1 - top][1], VK, n); n += 1; F, T, O = t.sponge(d, 12, 1); consts('node pad', F, T, d, 0, 1024)
            if not top: t.number('tree', 'tie', (1, 512), [('inp', F[0], e), ('fw', lv[i][0], e)])
            t.number('tree', 'tie', (1, 512), [('inp', F[0], 512 + e), ('fw', lv[i + 1 - top][0], e)]); nx.append((T[0], O[0][:64]))
        lv = nx
        if top: rootF = F[0]; break
    # one row of copies holds k and the root, for the cross equations of S1
    cp = t.rows(4)[0]; t.G[cp, 64:320] = tobits(k); t.G[cp, 320:832] = tobits(lv[0][1])
    t.number('k', 'tie', (1, 256), [('bit', cp, 64 + ar(256)), ('inp', sF[0], ar(256))]); t.number('root', 'tie', (1, 512), [('bit', cp, 320 + e), ('fw', lv[0][0], e)])
    # mu, and the sampler's stream
    d = spad(tr + Mp); mF, mT, mO = t.sponge(d, 24, 1); consts('mu in', mF, mT, d, 0, 512); t.number('tr', 'tie', (1, 512), [('inp', mF[0], e), ('inp', rootF, e)])
    d = spad(ct); bF, bT, bO = t.sponge(d, 24, 2); consts('ball in', bF, bT, d, 0, 8 * CB)
    # byte rows
    s, st, c, _ = m.ball(ct); r = Row(264); Cs = np.array([x[0] for x in st]); Tn = np.array([x[1] for x in st]); by = np.frombuffer(s[8:], u8).astype(np.int64)
    nz = [r.com(Cs[:, x] != 0) for x in range(256)]; sg = [r.com(Cs[:, x] < 0) for x in range(256)]; T_ = [r.com(Tn == i) for i in range(TAU + 1)]
    sb = [r.com(s[i // 8] >> (i % 8) & 1) for i in range(TAU)]; j = r.word(by, 8); lit = lambda b, v: b if v else ~b
    oh = lambda b, v: (lit(b[0], v & 1) & lit(b[1], v & 2)) & (lit(b[2], v & 4) & lit(b[3], v & 8))
    lo = [r.fix('', oh(j[:4], v)) for v in range(16)]; hi = [r.fix('', oh(j[4:], v)) for v in range(16)]; rej, Gs = T_[TAU], ZERO
    for i in range(TAU - 2, -1, -1): x = B0 + 1 + i; Gs = Gs ^ (hi[x >> 4] & lo[x & 15]); rej = rej ^ (T_[i] & Gs)
    ac = r.fix('', ~rej); gh = [r.fix('', ac & x) for x in hi]; O = [gh[x >> 4] & lo[x & 15] for x in range(256)]
    P = r.fix('', m.X(o & a for o, a in zip(O, nz))); Ps = r.fix('', m.X(o & a for o, a in zip(O, sg))); s1 = r.fix('', m.X(a & b for a, b in zip(T_, sb)))
    nz2 = [nz[x] ^ (O[x] & ~nz[x]) ^ (T_[x - B0] & P if x >= B0 else ZERO) for x in range(256)]
    sg2 = [sg[x] ^ (O[x] & (sg[x] ^ s1)) ^ (T_[x - B0] & Ps if x >= B0 else ZERO) for x in range(256)]
    T2 = [T_[i] ^ (ac & (T_[i] ^ (T_[i - 1] if i else ZERO))) for i in range(TAU + 1)]
    bo = r.out(nz2 + sg2 + T2); ba = t.rows(264); t.put('byte', r, ba); sp = r.pos(nz + sg + T_); ns = len(sp)
    t.number('byte chain', 'chain', (263, ns), [('bit', ba[1:, None], sp), ('out.byte', ba[:-1, None], bo)])
    t.number('byte start', 'chain', (1, ns), [('bit', ba[0], sp)], (ar(ns) == 512).astype(u8)); t.number('byte end', 'chain', (1, 1), [('out.byte', ba[-1], bo[-1:])], u8(1))
    g = np.concatenate([64 + 8 * ar(264)[:, None] + ar(8), np.broadcast_to(ar(TAU), (264, TAU))], 1)
    t.number('byte stream', 'tie', g.shape, [('bit', ba[:, None], r.pos(j + sb)), ('fw', bT[g // 1088], g % 1088)])
    cw = np.array([int(a.v[-1] ^ b.v[-1]) + (q - 1) * int(b.v[-1]) for a, b in zip(nz2, sg2)], np.int64)
    # response and hint rows
    r = Row(16 * L); uu = u.reshape(-1, 16); zo = [m.zrow(r, uu[:, i]) for i in range(16)]; zs = np.array([r.out(x[1]) for x in zo]); zp = np.array([r.pos(x[0]) for x in zo])
    za = t.rows(16 * L); t.put('response', r, za); zw = np.array([val(x[1]) for x in zo]).T.reshape(L, 256)
    xh = m.ntt(np.vstack([zw, cw[None]]) % q); v0 = -m.intt(((2 * B - (1 << 24) + 1) % q * xh[None] % q).sum(1) % q) % q
    Wv = np.where((v0 > (q - 1) // 2) ^ (h == 1), v0, v0 + q); nh = 256 * K // VW
    r = Row(nh); vo = [m.vrow(r, Wv.reshape(-1, VW)[:, i]) for i in range(VW)]; hv = np.array([x[1].v for x in vo]).T.astype(np.int64)
    ai = r.word(127 - OM + np.concatenate([[0], np.cumsum(hv.sum(1))[:-1]]), 7); ao = r.heap('', [(ai, 0)] + [([x[1]], 0) for x in vo], 8); r.eq('', ao[7])
    ws = r.out(ao[:7]); w1s = np.array([r.out(x[2]) for x in vo]); wp = np.array([r.pos(x[0]) for x in vo]); hp = r.pos([x[1] for x in vo]); ha = t.rows(nh); t.put('hint', r, ha)
    t.number('weight chain', 'chain', (nh - 1, 7), [('bit', ha[1:, None], r.pos(ai)), ('out.hint', ha[:-1, None], ws)])
    t.number('weight start', 'chain', (1, 7), [('bit', ha[0], r.pos(ai))], (127 - OM >> ar(7) & 1).astype(u8))
    # the hash of mu and w1, and the encryption
    w1 = np.array([val(x[2]) for x in vo]).T.flatten(); d = spad(mO[0][:64] + m.pack(w1, WB)); cF, cT, cO = t.sponge(d, 24, len(d) // 136); nb = 256 * K * WB
    consts('c~ pad', cF, cT, d, 0, 512 + nb); t.number('mu', 'tie', (1, 512), [('inp', cF[0], e), ('fw', mT[0], e)])
    g = ar(nb); x = g // WB; t.number('w1', 'tie', (1, nb), t.absorbed(cF, cT, 512 + g) + [('out.hint', ha[x // VW], w1s[x % VW, g % WB])])
    g = ar(8 * CB); t.number('c~', 'tie', (1, 8 * CB), [('inp', bF[0], g), ('fw', cT[-1], g)])
    g = ar(8 * nct); a, b = g - 8 * CB, g - 8 * CB - 256 * L * ZB; x = np.clip(a, 0, 256 * L * ZB - 1); y = np.maximum(b, 0)
    t.number('encryption', 'tie', (1, 8 * nct), [('fw', sT[g // 1088], g % 1088), ('inp', np.where(a < 0, bF[0], -1), g % 1088),
        ('bit', np.where((a >= 0) & (b < 0), za[x // ZB // 16], -1), zp[x // ZB % 16, x % ZB]), ('bit', np.where(b >= 0, ha[y // VW], -1), hp[y % VW])], tobits(port))
    # links: src gives, for each polynomial, index and bit, the terms that level lv reads
    pl, ix, bt = np.meshgrid(ar(K + L1), ar(256), ar(31), indexing='ij'); isz, isc, isw = pl < L, pl == L, pl > L
    zr, wr = (256 * np.minimum(pl, L - 1) + ix), (256 * np.maximum(pl - L1, 0) + ix); b24 = np.minimum(bt, 23)
    src = [('out.response', np.where(isz & (bt < 24), za[zr // 16], -1), zs[zr % 16, b24]), ('bit', np.where(isw & (bt < 24), ha[wr // VW], -1), wp[wr % VW, b24]),
           ('out.byte', np.where(isc & (bt == 0), ba[-1], -1), bo[ix]), ('out.byte', np.where(isc & ((bt == 0) | (bt >= 13) & (bt <= 22)), ba[-1], -1), bo[256 + ix])]
    link = lambda lv, snk: t.add('link %d' % lv, 'link', lv << 10 | pl // NB << 8 | ix, 31 * (pl % NB) + bt, src + snk)
    Y = np.vstack([zw, cw[None], Wv])
    for lv in range(8):
        ln = 128 >> lv; p = ar(128); ja = p // ln * 2 * ln + p % ln; ze = np.tile(np.array([Z[(1 << lv) + x] for x in p // ln]), NG); r = Row(128 * NG); tb = []; c0 = 0
        for i in range(15):
            x = ze * pow(4, i, q) % q; t0 = (H23 - 3 * x * I2) % q; c0 = (c0 + 3 * x * I2 - H23) % q; tb.append((r.pubw(t0, 23), r.pubw(t0 ^ (H23 - x * I2) % q, 23)))
        c0 = r.pubw(c0, 23); Y2 = Y.copy(); ip, op = np.zeros((NB, 2, 31), int), np.zeros((NB, 2, 31), int)
        for sl in range(NB):
            a = r.word(Y[sl::NB][:, ja].flatten(), 30); b = r.word(Y[sl::NB][:, ja + ln].flatten(), 30)
            pp = [([x ^ ((b[2 * i] ^ b[2 * i + 1]) & y) ^ b[2 * i + 1] for x, y in zip(*tb[i])], 0) for i in range(15)]
            y0 = r.heap('', pp + [(c0, 0), (a, 0)], 31); y1 = r.heap('', [(a, 1), ([~x for x in y0], 0), (cst(MM + 1, 31), 0)], 31)
            ip[sl, 0, :30], ip[sl, 1, :30], op[sl] = r.pos(a), r.pos(b), (r.out(y0), r.out(y1))
            Y2[sl::NB][:, ja] = val(y0).reshape(NG, 128); Y2[sl::NB][:, ja + ln] = val(y1).reshape(NG, 128)
        at = t.rows(128 * NG); t.put('butterfly', r, at); side = ix // ln & 1; row = at[128 * (pl // NB) + ix // (2 * ln) * ln + ix % ln]
        link(lv + 1, [('bit', np.where(bt < 30, row, -1), ip[pl % NB, side, bt])]); src = [('out.butterfly', row, op[pl % NB, side, bt])]; Y = Y2
    # reduction and product rows
    r = Row(256); X1 = np.zeros((L1, 256), np.int64); X3 = X1.copy(); yp, xp = [], []
    for l in range(L1):
        y = r.word(Y[l], 31); a = r.word((val(y) + H24) % q, 24); b = r.word((3 * val(a) + 2 * q - 2 * H24) % q, 24); yp.append(r.pos(y)); xp.append(r.pos(a + b))
        r.modq('', [(y, 0), (cst(H24, 23), 0)], val(y) + H24, a, 8, 32); r.modq('', [(a, 0), (a, 1), (cst(2 * q - 2 * H24, 24), 0)], 3 * val(a) + 2 * q - 2 * H24, b, 3, 27); X1[l], X3[l] = val(a), val(b)
    ra = t.rows(256); t.put('reduction', r, ra); yp, xp = np.array(yp), np.array(xp)
    pa = t.rows(256 * K * NH).reshape(-1, NH); acc = Y[L1:].flatten(); kk, nn = ar(256 * K)[:, None] // 256, ar(256 * K)[:, None] % 256
    kF, kT = np.array([x[0] for x in kh]), np.array([x[1] for x in kh])
    for hf in range(NH):
        r = Row(256 * K); a = r.word(acc, 50 if hf else 31); ops = [(a, 0)]; dp, cp_ = [], []
        for l in range(NP * hf, NP * hf + NP):
            dg = r.word(B[:, l].flatten(), 24); x1 = r.word(np.tile(X1[l], K), 24); x3 = r.word(np.tile(X3[l], K), 24); dp += dg; cp_ += x1 + x3
            ops += [([x ^ (~(dg[2 * i] ^ dg[2 * i + 1]) & (x ^ y)) ^ ~dg[2 * i + 1] for x, y in zip(x1, x3)], 2 * i) for i in range(12)]
        if hf == 0: ops.append((cst(-L1 * H24 * ((4 ** 12 - 1) // 3) % q, 23), 0)); ap = r.pos(a)
        else:   # the first row's heap, in the same place: the last local address of this row
            t.add('heap', 'local', (pa[:, 1] // 4 * 64 + pa[:, 1] % 4 * 16 + 15)[:, None], ar(50), [('bit', pa[:, 1:], r.pos(a)), ('out.product 0', pa[:, :1], ho)])
        if hf < NH - 1: hw = r.heap('', ops, 50); ho = r.out(hw); acc = val(hw)
        else: r.modq('', ops, sum(val(b) << sh for b, sh in ops), [], 28, 52)
        at = pa[:, hf]; t.put('product %d' % hf, r, at)
        g = ar(24 * NP); b = 24 * (4 * (L1 * kk + NP * hf + g // 24) + nn % 4) + g % 24; c_, e_ = b // 1088, b % 1088
        t.number('key', 'tie', b.shape, [('bit', at[:, None], r.pos(dp)), ('inp', kF[nn // 4, c_], e_), ('fw', np.where(c_ > 0, kT[nn // 4, c_ - 1], -1), e_)])
        g = ar(48 * NP); t.number('X', 'tie', (256 * K, 48 * NP), [('bit', at[:, None], r.pos(cp_)), ('bit', ra[nn], xp[NP * hf + g // 48, g % 48])])
    link(9, [('bit', np.where(pl < L1, ra[ix], -1), yp[np.minimum(pl, L), bt]), ('bit', np.where(pl >= L1, pa[wr, 0], -1), ap[bt])])
    return t, port

if __name__ == '__main__':
    from cryptography.hazmat.primitives.asymmetric import mldsa
    PK, SK = getattr(mldsa, f'MLDSA{SET}PublicKey'), getattr(mldsa, f'MLDSA{SET}PrivateKey'); random.seed(1); blocks = 1 if SET == 44 else 2
    def ver(pk, msg, sig, ctx):
        try: PK.from_public_bytes(pk).verify(sig, msg, ctx); return True
        except Exception: return False
    sk = SK.generate(); pk = sk.public_key().public_bytes_raw(); pid, msg, k = os.urandom(31), os.urandom(32), os.urandom(32); sig = sk.sign(msg, pid)
    tr, B = m.expand(pk); Mp = bytes([0, 31]) + pid + msg; ct, u, h = m.decode(sig); t, port = build(blocks, tr, B, Mp, ct, u, h, k)
    print(f'ML-DSA-{SET}: row blocks {blocks}, places used {sum(32 - f for f in t.free)} of {2048 * blocks}, with {128 * -(-REST // 16)} rows for the rest of the relation; Keccak rows {len(t.krows)}')
    tot = sy = 0
    for name, (r, at) in t.kinds.items():
        dg, dp, pr, low = r.shape(); assert dg <= 4 and dp <= 2 and low >= 64; tot += pr; sy += len(r.eqs) + len(r.outs)
        print(f' {name}: rows {len(at)}, bits {len(r.bits)}, public bits {len(r.pubs)}, symbols {len(r.eqs) + len(r.outs)}, degree {dg}, depth {dp}, products {pr}')
    print(' new symbols', sy, 'products', tot); f = t.form()
    for kind, x in f.items(): print('', kind, x)
    print(' new challenges', f['link']['bits'] + f['chain']['bits'] + f['tie']['bits'] + 2, 'largest degree of a weight', max(4, *(f[x]['degree'] for x in ('link', 'chain', 'tie'))))
    print(' honest: false families', sorted(t.false()))
    n = dis = 0
    for it in range(8):   # altered signatures and messages, filled in as for an honest one
        c2, u2, h2, M2 = bytearray(ct), u.copy(), h.copy(), bytearray(Mp)
        if it % 4 == 0: c2[random.randrange(CB)] ^= 1 << random.randrange(8)
        if it % 4 == 1: u2[random.randrange(L), random.randrange(256)] ^= 1 << random.randrange(ZB)
        if it % 4 == 2: h2[random.randrange(K), random.randrange(256)] ^= 1
        if it % 4 == 3: M2[random.randrange(33, 65)] ^= 1
        a = not build(blocks, tr, B, bytes(M2), bytes(c2), u2, h2, k)[0].false(); s2 = m.encode(bytes(c2), u2, h2); n += a; dis += a != (s2 is not None and ver(pk, bytes(M2[33:]), s2, pid))
    print(' altered: 8, accepted', n, 'differ from the library', dis)
    p2 = bytearray(port); p2[random.randrange(len(port))] ^= 4; print(' altered port: false families', sorted(build(blocks, tr, B, Mp, ct, u, h, k, bytes(p2))[0].false()))
    miss = n = 0
    for name, (nb, at) in {**{x: (len(y[0].bits), y[1]) for x, y in t.kinds.items()}, 'keccak': (1600, t.krows)}.items():
        for _ in range(6):
            a, b = random.choice(list(at)), 64 + random.randrange(nb); t.G[a, b] ^= 1; miss += not t.false(); n += 1; t.G[a, b] ^= 1
    t.G[:, :64] = 1; print(' flipped bits', n, 'unnoticed', miss, '; with the first lane set, false families', sorted(t.false()))
