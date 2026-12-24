"""robust.py OUT [small] [CASE..]: one holder is started by batch and its store is set to chosen outputs before the reply to loaded. True, failing and changed calls of
all steps of a phase are compared (reply, reveals, state, stores) with a holder written here after Model/Vault.lean and Moulin/Spec.lean, Wire.lean. Each line ends with a digest of the store."""
import sys, os, struct, hashlib, random, copy, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + '/..', H + '/../../ref']
import numpy as np, num, moulin; from moulin import mldsa; from cproc import Lib
P, Q = 16291530649, 8380417; out = sys.argv[1]; L = Lib(out); Z = Lib(out, 'size.so') if os.path.exists(out + '/size.so') else L; bad = calls = 0
C0 = hashlib.new('KECCAK-KMAC-256'); C0.update((bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-87 v1').ljust(136, b'\0'))
def cs(l, x, n, b=0): h = C0.copy(); h.update(bytes([l, b & 255, b >> 8]) + x); return h.digest(n)
stream = lambda l, x, n: b''.join(cs(l, x, 4096, b) for b in range(-(-n//4096)))[:n]
sh = lambda x: hashlib.shake_256(x).digest(64); xor = lambda a, b: bytes(np.frombuffer(a, np.uint8) ^ np.frombuffer(b[:len(a)], np.uint8)); A = lambda v: np.asarray(v, np.int64)
def encP(v):
    v = A(v).astype(np.uint64); n = len(v)//2; b = np.zeros((n, 16), np.uint8); w = b.view('<u8'); w[:, 0] = v[0:2*n:2] | v[1:2*n:2] << np.uint64(34); w[:, 1] = v[1:2*n:2] >> np.uint64(30)
    return b[:, :9].tobytes() + (int(v[-1]).to_bytes(5, 'little') if len(v) % 2 else b'')
encQ = lambda v: A(v).astype('<u4').view(np.uint8).reshape(-1, 4)[:, :3].tobytes(); six = lambda v: b''.join(int(x).to_bytes(5, 'little') for x in v)
def F(c, u, g):
    cc = [sum(c[i]*(c[i - k] if i >= k else -c[i - k]) for i in range(256) if c[i]) for k in range(128)]
    return lambda u, g: -(sum(c[i]*int(u[i]) for i in range(256) if c[i]) + cc[0]*int(g[0]) + 2*sum(cc[k]*int(g[k]) for k in range(1, 128))) % P
LO, HI = 2149932420, 7385635176; adm = lambda v, j: LO <= (v - min((j + 1) << 27, P) + 1) % P <= (v - (j << 27)) % P < HI
def sizes(hd):
    def least(f):
        a, b = 0, 2**33
        while a < b: c = (a + b)//2; a, b = (a, c) if f(c) else (c + 1, b)
        return a
    return least(lambda a: Z.proc('j_room', [a, 2**39], [hd.copy()])), least(lambda b: Z.proc('j_room', [2**39, b], [hd.copy()]))
def dec(b, n):
    """n values modulo P in canonical form, or None"""
    if len(b) != 9*(n//2) + 5*(n % 2): return None
    v = [int.from_bytes(b[9*(k//2):9*(k//2) + 9], 'little') >> 34*(k % 2) & (1 << 34) - 1 for k in range(n)]
    return v if max(v, default=0) < P and encP(v) == b else None
def weights(xs, ys):
    """rows of Lagrange weights on the nodes xs at the points ys"""
    den = []
    for a in xs:
        d = 1
        for b in xs: d = d*(a - b) % P if a != b else d
        den.append(pow(d, -1, P))
    out = []
    for y in ys:
        if y in xs: out.append([int(a == y) for a in xs]); continue
        n = 1
        for a in xs: n = n*(y - a) % P
        out.append([n*pow(y - a, -1, P)*d % P for a, d in zip(xs, den)])
    return np.array(out, object).reshape(len(ys), len(xs))
O = lambda v: np.array([[int(x) for x in r] for r in v], object); code = lambda c: b''.join(struct.pack('<H', x) for x in c)
mask = lambda l: sum(1 << j for j in l).to_bytes(16, 'little'); bits = lambda m: [j for j in range(128) if int.from_bytes(m, 'little') >> j & 1]
def case(N, f, T, b_, m, kap, w, pos, void, fill, cap, per):
    """void: 0 none, 1 some, 2 two valid kits, 3 none valid. cap: most phases. per: changed calls before each true one"""
    global bad, calls
    tag = 'N %d f %d T %d b %d m %d kappa %d w %d pos %d void %d fill %d' % (N, f, T, b_, m, kap, w, pos, void, fill); R = random.Random(tag); g = np.random.default_rng(R.randrange(2**32)); K = 32
    val = lambda n, p: np.full(n, p - 1, np.int64) if fill == 1 else np.zeros(n, np.int64) if fill == 2 else g.choice(A([0, 1, p - 1, p - 2, p//2, p//2 + 1, (p >> 22 << 22) - 1]), n) if fill == 3 else g.integers(0, p, n)
    S = sorted(R.sample(range(N), m)); W = S[:w]; me = W[pos]; G = [j for j in W if j != me]; need = max(T, 2*f + 1, (w + b_ + 1)//2)
    key = {j: R.randbytes(64) for j in range(N) if j != me}; sp, sq = val(3968, P), val(1792, Q); name, pk = R.randbytes(64), R.randbytes(2592); rho = pk[:32]
    hd = np.zeros(608, np.uint8); hd[[1, 3, 4, 5, 6, 7, 8]] = 4, f, f, K, kap, w, m - w; a0, b0 = sizes(hd); st = [np.zeros(a0, np.uint8), np.zeros(b0, np.uint8)]; pub, sec = st
    def wrong(*x):
        global bad
        bad += 1; print('BAD', tag, *x, flush=True)
    def raw(e, inp, msg=b'', priv=b'', coins=b''):
        global calls
        o = L.entry(e, st, inp, msg, priv, coins, inplace=True); calls += 1
        if L.replies != 1 or o[1]: wrong(e, 'replies', L.replies)
        return o[0]
    args = (name + bytes([K, kap, w, m] + S), R.randbytes(1568) + name + pk + encQ(val(2048, Q)) + bytes(8) + bytes([T, 192 + f, N, b_, me]),
            R.randbytes(1632) + encP(sp) + encQ(sq) + b''.join(key.get(j, bytes(64)) for j in range(128)), R.randbytes(72))
    if not raw('j_batche', *args) or raw('j_batche', *args) or pub[0] != 1: return wrong('start')
    nt = 80; put = lambda z, o, x: z.__setitem__(slice(o, o + len(x)), np.frombuffer(x, np.uint8)); sx = sec[85672:]; px = pub[108800:]; h = pub[8736:9344]
    fl = [1]*nt if void == 0 else [int(R.random() < .8) for _ in range(nt)] if void == 1 else [0]*(nt - 2) + [1]*2 if void == 2 else [0]*nt; vt = [i for i in range(nt) if fl[i]]; nv = min(24, len(vt)//3)
    x, u1, yh, tu, ex = val(3840*K, P).reshape(K, 3840), val(648*K, P).reshape(K, 648), val(3840*K, Q).reshape(K, 3840), val(246*nt, P).reshape(nt, 2, 123), val(240, P).reshape(24, 10)
    s_, wh, wp = val(3840, P), val(2048*K, Q), g.integers(0, Q, 2048*K); rid, th, sk = R.randbytes(64), R.randbytes(64), R.randbytes(64)
    sec[:1568] = 0; sec[1576:1640] = 0; sec[18088:46760] = 0; put(sec, 1640, sk); put(h, 480, rid + th); h[9] = 20; pub[0] = 3; put(px, 0, bytes(fl)); put(px, 30752, wp.astype('<u4').tobytes())
    put(sx, 8192, val(3840, P).tobytes()); put(sx, 38912 + 35904*K, yh.astype('<u4').tobytes()); put(sx, 38912 + 51264*K, tu.tobytes() + ex.tobytes())
    for a in range(K): put(sx, 38912 + 35904*a, x[a].tobytes() + u1[a].tobytes())
    def sym(v, y, p):
        v = np.concatenate([v, np.zeros(-len(v) % (f + 1), np.int64)]).reshape(-1, f + 1); s = np.zeros(len(v), np.int64)
        for r in range(f, -1, -1): s = (s*y + v[:, r]) % p
        return s
    ln = struct.pack('<II', -(-3840//(f + 1)), -(-2048*K//(f + 1))); ent = {j: encP(sym(s_, j + 1, P)) + encQ(sym(wh, j + 1, Q)) for j in W}
    put(h, 304, struct.pack('<QQ', *struct.unpack('<II', ln))); put(sx, Z.proc('j_hold', [], [h.copy()]), ent[me])
    Cm = bytes(8) + struct.pack('<H', w) + b''.join(bytes([j]) + ln + ent[j] for j in W) + b'\0'
    V = bytes(22) + struct.pack('<H', w - 1) + b''.join(bytes([j]) + cs(74, key[j] + th + bytes([j, me, 10]) + ln + ent[j], 32) for j in G)
    rc = b''.join(cs(85, bytes([64]) + sk + V, 64) if j == me else R.randbytes(64) for j in W); th = cs(66, th + Cm + b'\1' + rc, 64)
    sl = np.ascontiguousarray(num.slots(s_)[:, num.NEG]); u = A([num.unslots((u1[a] + num.mul(np.ascontiguousarray(num.slots(x[a])), sl).sum(axis=0)) % P)[0] for a in range(K)]); wf = ((wp + wh) % Q).reshape(K, 2048)
    oa, en, sc = (int(v) for v in h[272:296].view(np.uint64)); parts = lambda: (pub[:401696], pub[108800 + oa:][:420000], sec[:85672 + en], sx[sc:sc + 420000]); snap = lambda: [z.copy() for z in parts()]
    def back(s):
        for z, y in zip(parts(), s): z[:] = y
    # the holder, after Moulin/Spec and Wire
    pt = lambda l: [j + 1 for j in l]; wfit = weights(pt(W[:f + 1]), [0] + pt(W)); wA = weights([0] + pt(G[:f]), pt([me] + G[f:])); wZ = weights([0] + pt(G[:2*f]), pt([me] + G[2*f:]))
    vtag = lambda a, c, y: cs(81, key[a + c - me] + y + bytes([a, c, 2]), 64); etag = lambda a, c, y, nm, v: cs(74, key[a + c - me] + y + bytes([a, c]) + nm + struct.pack('<II', len(v), 0) + encP(v), 32)
    late = lambda l, k, p: num.digits(np.frombuffer(cs(75, key[l + k - me] + rid + bytes([min(l, k), max(l, k), 0]), 1024, (512 if l < k else 1024) + 16*p + 15), '<u8'), 128, P, 8)
    rows = {}
    def row(p):
        if p not in rows: o = O([late(me, k, p) for k in G]); rows[p] = o[:, :60].sum(axis=0) % P, o[:, 60:120], O([late(k, me, p)[60:120] for k in G])
        return rows[p]
    def keyO(p, j, s): xi = row(p)[0]; return list((s*xi[20*j:20*j + 10] + sum(xi[20*k + 10:20*k + 20] for k in range(j + 1))) % P)
    def part(p, j, v):
        xi, own, far = row(p); a, z = slice(20*j, 20*j + 10), slice(20*j + 10, 20*j + 20)
        cA = wA.dot(np.vstack([xi[a], own[:f, a]])) % P; cZ = wZ.dot(np.vstack([xi[z], own[:2*f, z]])) % P
        return [v] + [int(y) % P for r in (far[:, a]*v + far[:, z], cA[0]*v + cZ[0], cA[1:] - own[f:, a], cZ[1:] - own[2*f:, z]) for y in r.reshape(-1)]
    shut = lambda t, c0, k: xor(t, b''.join(sh(bytes([c0 - c//256]) + six(k) + bytes([c % 256])) for c in range(-(-len(t)//64))))
    chal = lambda p, q: keyO(p, q//2, 1 - 2*(q % 2)); encresp = lambda y, q: shut(bytes(64) + encQ((yh[y['I'][q//2] % 32, :1792] + mldsa.mul_c(A(y['ch'][q]), sq)) % Q), 254 - q, chal(y['p'], q))
    wide = lambda ms, l: (lambda X: len(X) >= need and len(X & set(bits(ms[16:]))) >= T)(set(l) & set(W) | {me})
    gv = lambda ch: bytes([16, len(ch)]) + b''.join(bytes(v % 256 for v in c) for c in ch); one = (1).to_bytes(8, 'little'); no = (b'', [bytes(8)], 0)
    M_ = dict(unused=set(range(K)) | {1024 + p for p in range(nv)}, used=set(), ph={}, dead=0)
    def counted(y, n, nm, own, b):
        """the common part and the values at 0, or None"""
        l = 9*(n//2) + 5*(n % 2); c = 11 + w*(9 + l); e = [dec(b[19 + k*(9 + l):][:l], n) for k in range(w)]
        if None in e or len(b) != c + 24 + 33*(w - 1): return None
        tg = {j: b[c + 25 + 33*k:][:32] for k, j in enumerate(G)}
        if b != lists(n, e, tg) or e[pos] != own or sum(tg[j] == etag(j, me, y, nm, e[W.index(j)]) for j in G) < 2*f: return None
        z = wfit.dot(O(e[:f + 1])) % P
        return (b[:c], [int(v) for v in z[0]]) if (z[1:] == O(e)).all() else None
    lists = lambda n, e, tg: bytes(8) + struct.pack('<H', w) + b''.join(bytes([j]) + struct.pack('<II', n, 0) + encP(v) for j, v in zip(W, e)) + bytes(23) + struct.pack('<H', w - 1) + b''.join(bytes([j]) + tg[j] for j in G)
    def model(s, e, inp, M):
        """reply, reveals at most, and whether the state moves"""
        if s['dead']: return no
        if e in ('j_begin', 'j_assist'):
            ms = inp[:32]; I = list(struct.unpack('<%dH' % (len(inp[32:])//2), inp[32:32 + len(inp[32:])//2*2]))
            if len(inp) % 2 or len(ms) < 32 or M[:1] in (b'', b'\xff') or (me in bits(ms[16:])) != (e == 'j_begin') or not 2 <= len(I) <= 4 or I != sorted(set(I)) or not I[-2] < 1024 <= I[-1] or \
                len({c % 32 for c in I[:-1]}) < len(I) - 1 or not set(I) <= s['unused'] or not set(bits(ms[:16]) + bits(ms[16:])) <= set(W) or not wide(ms, bits(ms[:16])): return no
            p = I[-1] - 1024; y = cs(67, th + bytes([len(I)]) + code(I) + ms + M, 64); y2 = cs(66, y + bytes(12), 64); sm = bytes(64)
            for j in bits(ms[:16]): sm = xor(sm, vtag(j, me, y)) if j != me else sm
            t = bytes(64) + encP(ex[p]) + b''.join(etag(me, j, y2, b'\15', ex[p]) for j in G); o = b''.join(vtag(me, j, y) for j in G) + xor(t, stream(82, sm + y + bytes([me, 2]), len(t)))
            s['unused'] -= set(I); s['used'] |= set(I); s['ph'][p] = dict(p=p, I=I, n=len(I) - 1, ms=ms, mu=sh(sh(pk) + M), th1=y, th=y2, r=1, sum=sm, sent=[int(v) for v in ex[p]]); return o, [one, o], 1
        y = s['ph'].get(inp[0]) if inp else None
        if e not in ('j_phase', 'j_free') or y is None or len(inp) < 2: return no
        p, n, r, b = y['p'], y['n'], inp[1], inp[2:]
        if e == 'j_free':
            k = dec(b[1:], 10)
            if k is None or b[0] > 1 or r < 2*n and y['r'] != 3: return no
            if r < 2*n and k != chal(p, r): s['dead'] = 1; return b'', [bytes(8)], 1
            del s['ph'][p]
            if r >= 2*n: return b'', [bytes(8)], 1
            s['unused'] |= {c + 32 for c in y['I'][r//2 + 1:-1] if c < 992} - s['used']; o = encresp(y, r) if b[0] else b''; return o, [one, o], 1
        if r == 0:
            if len(b) != 64*len(G) or y['r'] != 1: return no
            l = [j for k, j in enumerate(G) if b[64*k:64*k + 64] == vtag(j, me, y['th1'])]; o = [mask(l)] + [y['sum']]*wide(y['ms'], l); return b''.join(o), o, 0
        if r == 3:
            v = dec(b[1:], 11*len(G)); own = row(p)[1]
            if v is None or y['r'] != 3 or b[0] >= n: return no
            j = b[0]; o = b''
            for k, l in enumerate(G):
                z = v[11*k:11*k + 11]; ok = z[1:] == list((own[k, 20*j:20*j + 10]*z[0] + own[k, 20*j + 10:20*j + 20]) % P)
                o += bytes(32) if ok else cs(74, key[l] + rid + bytes([me, me, 14]) + struct.pack('<II', 14, 0) + encP([l, p, j] + z), 32)
            return o, [o], 0
        if r != y['r']: return no
        if r == 1:
            c = counted(y['th'], 10, b'\15', y['sent'], b[:-64]) if b[-64:] == y['sum'] else None
            if c is None: return no
            pk_ = moulin.picks(rho, y['mu'], wf[[a % 32 for a in y['I'][:-1]]], A(c[1]))
            if pk_ is None: seen['no pair'] += 1; return b'', [one], 2      # too rare here
            ch = [[int(v) for v in k[3]] for k in pk_]; v = [(F(ch[q], 0, 0)(u[y['I'][q//2] % 32], sp[3840:]) + int(tu[vt[3*p + q//2], q % 2, 0])) % P for q in range(2*n)]
            y.update(th=cs(66, y['th'] + c[0] + b'\0', 64), r=2, sent=v, ch=ch); o = encP(v) + b''.join(etag(me, j, y['th'], gv(ch), v) for j in G); return o, [one, o], 1
        c = counted(y['th'], 2*n, gv(y['ch']), y['sent'], b[1:]) if b and b[0] < 4**n else None
        if c is None: return no
        B = [sum(int(tu[vt[3*p + q//2], q % 2, 1 + k]) for k in range(122) if adm(c[1][q], k)) for q in range(2*n)]; pa = [encP(part(p, j, (B[2*j] - B[2*j + 1]) % P)) for j in range(n)]
        o = pa[0] + b''.join(shut(bytes(64) + pa[j], 250 - 2*j, keyO(p, j - 1, 0)) for j in range(1, n)) + b''.join(encresp(y, q)[:5440 if b[0] >> q & 1 else 64] for q in range(2*n)); y['r'] = 3; return o, [one, o], 1
    def call(e, inp, msg=b'', what='', must=None, undo=False):
        old = snap(); s = copy.deepcopy(M_) if undo else M_; want, rev, moved = model(s, e, inp, msg); o = raw(e, inp, msg); got = [z for z in L.reveals if z]; rev = [z for z in rev if z]
        seen[e[2:] + (' %d' % min(inp[1], 4) if e == 'j_phase' and len(inp) > 1 else '') + (' answered' if o else ' moved' if moved else ' still')] += 1
        if must is not None and must != bool(want): wrong(e, what, 'the driver missed its case')
        if o != want or pub[0] != (6 if s['dead'] else 4): wrong(e, what, 'length', len(o), len(want), 'first', next((i for i, (a, c) in enumerate(zip(o, want)) if a != c), None), 'state', pub[0])
        if got != rev[:len(got)] or o and got != rev: wrong(e, what, 'reveals', [len(z) for z in got], [len(z) for z in rev])
        if not moved and not all(np.array_equal(old[k], parts()[k]) for k in ((0, 2) if o else (0, 1, 2))): wrong(e, what, 'the store has changed')
        if s['dead'] and sec.any(): wrong(e, what, 'not wiped')
        if undo: back(old)
        return o
    def change(e, inp, msg=b''):
        for _ in range(per):
            k = R.randrange(8); z = bytearray(inp); e2 = e
            if k == 0: z[R.randrange(len(z))] ^= 1 << R.randrange(8)
            elif k == 1: z[R.randrange(min(len(z), 40))] ^= 1 << R.randrange(8)
            elif k == 2: z[R.randrange(3)] = R.choice([0, 1, 2, 3, 4, 5, 6, 15, 16, 23, 24, 31, 32, 63, 64, 255])
            elif k == 3: z = z[:R.choice([0, 1, 2, 3, len(z) - 1, len(z) - 2, R.randrange(len(z))])]
            elif k == 4: z += bytes(R.choice([1, 2, 33, 64]))
            elif k == 5: e2 = R.choice(['j_begin', 'j_assist', 'j_phase', 'j_free', 'j_stepe', 'j_closee', 'j_handede', 'j_firste'])
            elif k == 6: i = R.randrange(len(z)); z[i:i + 5] = b'\xff'*len(z[i:i + 5])
            else: z[-1 - R.randrange(min(len(z), 60))] ^= 1 << R.randrange(8)
            call(e2, bytes(z), msg, 'changed %d' % k, undo=True)
    def true(e, inp, msg=b'', what='', must=True): change(e, inp, msg); return call(e, inp, msg, what, must)
    old = snap(); z = bytearray(Cm + V + sk + rc); z[len(Cm + V) + 63*(pos % 2)] ^= 1; full = mask(W)*2
    if raw('j_stepe', bytes(z)) or nv and (raw('j_begin', full + code([0, 1024]), b'\0\0') or pub[0] != 6 or sec.any()): wrong('a failure kept from the last reply')
    back(old)
    if raw('j_stepe', Cm + V + sk + rc) or pub[0] != 4 or raw('j_batche', *args): return wrong('ready')
    call('j_begin', full + code([0, 1024 + nv]), b'\0\0', 'no such phase', False)
    for p in (0, 23, 24, 255):
        call('j_free', bytes([p, 6, 0]) + bytes(45), what='never begun'); call('j_free', bytes([p, 0, 1]) + bytes(45)); call('j_phase', bytes([p, 0]) + bytes(64*len(G))); call('j_phase', bytes([p, 3, 0]) + encP([0]*11*len(G)))
    wl = weights([0, me + 1] + pt(G[:f - 1]), pt(W)); rv = lambda n: R.choice([[0]*n, [P - 1]*n, [R.randrange(P) for _ in range(n)], [R.randrange(P) for _ in range(n)]])
    def echo(y, nm, z, send):
        """failing replies on the values z, then a true one"""
        n = len(z); e = [[int(v) for v in r] for r in wl.dot(O([z, y['sent']] + [rv(n) for _ in range(f - 1)])) % P]
        def tags(e, c, rest): on = R.sample(G, c); return {j: etag(j, me, y['th'], nm, e[W.index(j)]) if j in on else rest(j) for j in G}
        junk = R.choice([lambda j: bytes(32), lambda j: R.randbytes(32), lambda j: etag(me, j, y['th'], nm, e[W.index(j)]), lambda j: etag(j, me, y['th1'], nm, e[W.index(j)])])
        send(lists(n, e, tags(e, 2*f - 1, junk)), '2f - 1 tags', False)
        k = W.index(R.choice([G[0], G[-1], R.choice(G)])); e2 = [list(v) for v in e]; e2[k][R.choice([0, n - 1])] = (e2[k][0] + e2[k][-1] + 1) % P
        if e2 != e: send(lists(n, e2, tags(e2, w - 1, junk)), 'Fit', False)
        c = R.choice([0, n - 1]); e2 = [v[:c] + [(v[c] + 1) % P] + v[c + 1:] for v in e]; send(lists(n, e2, tags(e2, w - 1, junk)), 'Own', False)
        return lists(n, e, tags(e, R.choice([2*f, 2*f, w - 1]), junk))
    def phase(p, I):
        n = len(I); M = b'\0\0' + R.randbytes(R.randrange(3)); ins = R.random() < .6 or T == w; rest = R.sample(G, len(G)); U = rest[:R.choice([need - 1, need - 1, w - 1])]
        ins |= len(U) < T; a = U[:T - ins] + [me]*ins; A2 = a + R.sample(rest[len(U):], R.randrange(w - len(U))); e = 'j_begin' if ins else 'j_assist'; c = code(I + [1024 + p]); own = [me]*R.randrange(2)
        out_ = [j for j in range(128) if j not in W]
        call(e, mask(U[:need - 2] + [me]) + mask(W if ins else G) + c, M, 'U one short', False); call(e, mask(U + own) + mask(A2[1:]) + c, M, 'A one short', False)
        call('j_assist' if ins else 'j_begin', mask(U + own) + mask(A2) + c, M, 'the other entry', False); call(e, mask(U) + mask(A2) + c, b'\xff' + M, 'first byte 255', False); call(e, mask(U + own) + mask(A2) + c, b'', 'empty', False)
        for j in out_[:1] + out_[-1:]: call(e, mask(U + [j]) + mask(A2) + c, M, 'U outside W', False); call(e, mask(U) + mask(A2 + [j]) + c, M, 'A outside W', False)
        true(e, mask(U + own) + mask(A2) + c, M, 'message 1'); y = M_['ph'][p]; call(e, mask(U + own) + mask(A2) + c, M, 'again', False); yield
        slots = lambda l: bytes([p, 0]) + b''.join(vtag(j, me, y['th1']) if j in l else R.choice([bytes(64), vtag(me, j, y['th1']), vtag(j, me, y['th1'])[:48] + bytes(16), vtag(j, me, y['th1'])[:63] + bytes([vtag(j, me, y['th1'])[63] ^ 128])]) for j in G)
        for l in ([], rest[::-1][:need - 2], rest[::-1][:need - 1], [j for j in G if j != a[0]], G): call('j_phase', slots(l), what='unseal', must=True)
        true('j_phase', slots(U), what='unseal'); notice = lambda: true('j_free', bytes([p, R.choice([2*n, 6, 255]), R.randrange(2)]) + encP(rv(10)), what='notice', must=False); stop = R.randrange(12)*(p != nv - 1)
        chk = lambda j, t: bytes([p, 3, j]) + encP([int(v) for k in range(len(G)) for v in t(k, row(p)[1][k, 20*(j % 3):][:10], row(p)[1][k, 20*(j % 3) + 10:][:10], rv(1)[0])])
        good = lambda k, a, z, v: [v] + list((a*v + z) % P)
        if stop == 1: return notice()
        yield
        for t in range(9):
            z = rv(10) if t < 2 else [R.randrange(P) for _ in range(10)]
            b = echo(y, b'\15', z, lambda b, *k: call('j_phase', bytes([p, 1]) + b + y['sum'], b'', *k)); r1 = bytes([p, 1]) + b + y['sum']
            call('j_phase', r1[:-64] + bytes(64), what='false sum', must=False); call('j_phase', r1[:-1] + bytes([r1[-1] ^ 128]), what='last bit of the sum', must=False); call('j_free', bytes([p, 0, 1]) + encP(chal(p, 0)), what='early key', must=False); call('j_phase', chk(0, good), what='early check', must=False)
            if true('j_phase', r1, what='message 2', must=None): break
        call('j_phase', r1, what='reply 1 again', must=False); call('j_phase', slots(G), what='late unseal', must=False)
        if stop == 2: return notice()
        yield
        z = [R.choice([0, P - 1, LO, LO + 2**27 - 1, HI, HI - 1, R.randrange(P), R.randrange(P)]) for _ in range(2*n)]; lk = R.choice([0, 4**n - 1, R.randrange(4**n)])
        b = echo(y, gv(y['ch']), z, lambda b, *k: call('j_phase', bytes([p, 2, lk]) + b, b'', *k)); call('j_phase', bytes([p, 2, 4**n]) + b, what='lk too large', must=False)
        true('j_phase', bytes([p, 2, lk]) + b, what='message 3'); call('j_phase', bytes([p, 2, lk]) + b, what='reply 2 again', must=False); call('j_phase', r1, what='late reply 1', must=False); yield
        for j in range(n):
            def some(k, a, z, v): t = good(k, a, z, v); i = R.randrange(16); t[i % 11] = (t[i % 11] + (i < 11)) % P; return t
            call('j_phase', chk(j, good), what='true terms', must=True); true('j_phase', chk(j, some), what='some false terms')
        call('j_phase', chk(n, good), what='position n', must=False); yield
        q = R.randrange(2) if n > 1 and R.random() < .7 else R.randrange(2*n); k = chal(p, q); call('j_free', bytes([p, q, 2]) + encP(k), what='bit 2', must=False)
        if stop == 3: return notice()
        if stop < 6: call('j_free', bytes([p, q, 1]) + encP(R.choice([k[:9] + [(k[9] + 1) % P], chal(p, q ^ 1), keyO(p, q//2, 0)])), what='false key', must=False, undo=True)
        bit = R.randrange(2); call('j_free', bytes([p, q, bit]) + encP(k), what='free', must=bool(bit)); call('j_free', bytes([p, q, 1]) + encP(k), what='free again', must=False); call('j_phase', chk(0, good), what='check after free', must=False)
    ps = list(range(nv)); R.shuffle(ps); ps.sort(key=lambda p: p != nv - 1); live = []; done = 0; left = lambda: sorted(c for c in M_['unused'] if c < 1024)
    while live or left() and ps and done < cap:             # up to three phases side by side
        if left() and ps and done < cap and len(live) < 3 and (not live or R.random() < .4):
            l = left(); live.append(phase(ps.pop(0), sorted(set(l[:2 if done == 0 else R.randrange(3)] + l[-1:])))); done += 1; next(live[-1])
        else:
            k = R.randrange(len(live))
            if next(live[k], 1): live.pop(k)
    for c in range(0, 1024, 7):
        if ps and c not in left(): call('j_begin', full + code([c, 1024 + ps[0]]), b'\0\0', 'spent code', False)
    print(tag, '|', done, 'phases, store', a0, b0, hashlib.sha256(b''.join(z.tobytes() for z in parts())).hexdigest()[:16], flush=True)
#        N, f, T, b, m, kappa, w, position, void, fill, phases, changes
SMALL = [(4, 1, 3, 3, 4, 1, 4, 0, 0, 0, 24, 1), (3, 1, 2, 2, 3, 1, 3, 1, 1, 1, 5, 2), (3, 1, 3, 3, 3, 1, 3, 2, 2, 0, 1, 1), (5, 1, 2, 2, 5, 2, 5, 4, 3, 3, 1, 1), (5, 1, 3, 3, 5, 2, 5, 2, 1, 2, 5, 3), (5, 1, 5, 2, 5, 2, 5, 0, 0, 3, 4, 2),
    (9, 1, 2, 2, 9, 4, 9, 8, 0, 0, 8, 3), (9, 2, 3, 5, 8, 2, 7, 3, 1, 0, 8, 3), (9, 2, 7, 4, 9, 3, 8, 0, 0, 1, 5, 3), (12, 3, 4, 4, 11, 3, 7, 6, 0, 3, 5, 3), (128, 1, 2, 3, 9, 4, 4, 3, 0, 0, 6, 3), (128, 2, 6, 6, 15, 6, 10, 5, 1, 0, 6, 3)]
LARGE = [(25, 8, 17, 17, 25, 5, 25, 12, 1, 0, 24, 1), (25, 8, 9, 9, 25, 5, 21, 20, 0, 3, 4, 1), (33, 16, 17, 33, 33, 1, 33, 0, 0, 1, 3, 1), (100, 33, 67, 67, 100, 16, 100, 99, 0, 0, 3, 1), (128, 63, 64, 64, 127, 1, 127, 63, 0, 1, 2, 1),
    (128, 63, 128, 128, 128, 1, 128, 127, 0, 0, 2, 1), (128, 1, 2, 2, 128, 63, 128, 0, 0, 1, 3, 1), (128, 1, 128, 2, 128, 63, 128, 127, 1, 0, 2, 1), (128, 1, 3, 3, 128, 63, 3, 1, 0, 0, 3, 1), (128, 32, 33, 65, 128, 32, 128, 64, 0, 3, 4, 1)]
ALL = SMALL + LARGE; pick = [int(x) for x in sys.argv[2:] if x.isdigit()]; seen = collections.Counter()
hd = np.zeros(608, np.uint8); hd[[2, 10, 17]] = 1; ks = np.arange(85672, dtype=np.uint32).astype(np.uint8); nd = 1129200; sx = np.ones(8*nd + 8, np.uint8); Z.proc('j_pfill', [0, 1, nd, 2, 1, P], [sx, hd, ks])      # the longest stream: three parties
if sx.tobytes() != num.digits(np.frombuffer(stream(76, ks[18088:18152].tobytes() + bytes([2, 1, 0, 0]), 8*nd), '<u8'), nd, P, 8).tobytes() + b'\1'*8: bad += 1; print('BAD j_pfill')
for c in [ALL[i] for i in pick] or (SMALL if 'small' in sys.argv else ALL): case(*c)
print(sorted(seen.items())); print(calls, 'calls,', bad, 'bad'); sys.exit(bad > 0 or not calls)
