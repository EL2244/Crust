"""beside.py OUT N [PLAY..]: batches in which up to f parties cheat (N = 5: 3 of 5, f = 1; N = 7: 5 of 7, f = 2; kappa 2), under the coordinator in C. On the stores of the honest holders it then tests
Up, Agreed (from the coordinator's record), Shares of Coordinator/Stmt.lean and fit, items, pair keys, commit, round (less the false tells) of Honest/Stmt.lean, with a spoiled store as control for each, and runs phases on them."""
import sys, os
sys.path.insert(0, os.environ.get('TESTS', os.path.dirname(os.path.abspath(__file__)))); from stage import *; from faults import lie as false
PK, L1, K6, KS, VT, DQ, ETA, H2, NF, CAP = 1952, 1280, 1536, 75048, 64, 32, 4, 9, 44, (114679, 1045557020, 9204, 11500000)
D = L1 + K6; HD = PK + 3 * K6; CODES, PX = (13312, 104704) if PK < 2000 else (17408, 108800); WO = PX + 32 + 8 * D; SQ = KS - 4 * L1; SH = SQ - 8 * (D + 128); SEEDS = SH - 12288; PKEY = SEEDS - 32768
UP = 1184 if PK < 2000 else 1568; X0 = KS + 8192 + 8 * D; XL = 8 * D + 5184; YH = X0 + 32 * XL; TU = YH + 128 * D; PSI = TU + 157440
out, N = sys.argv[1], int(sys.argv[2]); W = World(CBack(out, inplace=True), Coord(out + '/thaw.so'), seed=b'beside' + os.environ.get('SEED', '').encode()); T, f = (3, 1) if N == 5 else (5, 2); S = list(range(N)); nD = 2 * f + 1; l = W.r.l
W.committee(1, T, f, N, 3); fp = W.keygen(1); W.judge = True; K = DisputeCoord(l, fp, lambda m, x: W.hear((1, m), x)); K.rows(); rho = fp[64:96]; head = fp[64 + HD:76 + HD]; R.picks(rho, bytes(64), np.zeros((1, K6), np.int64), np.zeros(10, np.int64))
l.coord_sheet.argtypes = [C.c_void_p, C.c_int, C.c_char_p, C.c_char_p, C.c_char_p]; l.coord_freeze.argtypes = [C.c_void_p, C.c_char_p]; core = C.CDLL(out + '/core.so'); bad = 0
q3 = lambda b: np.frombuffer(b, np.uint8).reshape(-1, 3).astype(np.int64) @ [1, 256, 65536]; up = lambda p: p.store[0][0] == 4 and p.store[1][UP] == 1
def ledger(h, I):
    o, y = C.create_string_buffer(30000), C.create_string_buffer(9 * L1); n = l.coord_sheet(h, len(I) - 1, bytes(32) + hand.code(*I), o, y); return o.raw[:n], q3(y.raw).reshape(3, L1)
def zero(ps, get, m):
    a = np.array([get(p) for p in ps], dtype=np.int64); x = tuple(p.who[1] + 1 for p in ps)
    return (a < m).all() and (R.mat(R.lagm(x[:f + 1], x[f + 1:], m), a[:f + 1], m) == a[f + 1:]).all(), R.mat(R.lagm(x[:f + 1], (0,), m), a[:f + 1], m)[0]
k_ = np.arange(256); star = lambda b: np.where(k_[:, None] >= k_, 1, -1) * b[(k_[:, None] - k_) % 256]      # a @ star(b) = a b*
w8 = lambda o, n, s=0, c=1: lambda p: np.concatenate([p.store[1][o + s * a:o + s * a + 8 * n].view('<u8') for a in range(c)]); w4 = lambda o, n, s=0, c=1: lambda p: np.concatenate([p.store[1][o + s * a:o + s * a + 4 * n].view('<u4') for a in range(c)])
def clauses(ps, g):
    "the clauses that fail on the stores ps (fit is trivial on f + 1 stores); g holds what was read before the erasures"
    r = {}; pub = [p.store[0] for p in ps]; z = C.create_string_buffer(208 + 256 * (K6 + D)); l.coord_freeze(g.h, z); g.cold = z.raw; yp = np.frombuffer(z.raw[208 + 256 * K6:], '<u8').astype(np.int64); val = [t for t in range(80) if z.raw[128 + t]]; nv = min(24, len(val) // 3)
    r['up'] = all(map(up, ps)) and len(ps) == g.w - sum(i < g.w for i in g.bad) - len(g.bad) * (g.name == 'tag20'); r['agreed'] = all(ledger(g.h, I + [1024])[0] == sheet(x, head, I) + bytes(x[HD + 16:][:x[HD + 7]]) == sheet(x, head, I) + bytes(S[:g.w]) and bytes(x[1:HD + 1]) == fp[64:64 + HD] for I in [[a, (a + 1) % 32, (a + 2) % 32][:32 - a] for a in range(0, 32, 3)] for x in pub)
    r['codes'] = l.coord_phases(g.h) == nv and all(list(np.flatnonzero(x[CODES:CODES + 1056])) == list(range(32)) + list(range(1024, 1024 + nv)) and x[CODES:CODES + 1056].max() == 1 and list(x[CODES + 1056:][:len(val)]) == val for x in pub)
    r['pairs'] = all(bytes(p.store[1][PKEY + 64 * o.who[1]:][:64]) == bytes(o.store[1][PKEY + 64 * p.who[1]:][:64]) == pairkey(W.files[p.who][0][1], o.who[1]) for p in ps for o in ps if o is not p)
    v = [zero(ps, a, m) for a, m in ((w8(SH, D + 128), P), (w4(SQ, L1), Q), (w8(X0 + 8 * D, 256, XL, 32), P), (w4(YH, L1, 4 * D, 32), Q), (w8(TU, 19920), P), (lambda p: g.x[p.who[1]], P), (lambda p: g.y[p.who[1]], Q))]
    r['fit'] = all(a for a, b in v); key, s1, u, y1, tu, x, y = (b for a, b in v); s = R.cen(key[:D], P); m = [star(b) for b in s.reshape(-1, 256)]; a = [b @ c for b, c in zip(s.reshape(-1, 256), m)]; G1 = sum(a[:L1 // 256]); G = 2 * G1 + H2 * sum(a[L1 // 256:])
    r['key'] = abs(s).max() <= ETA and (G[:128] % P == key[D:]).all() and (s[:L1] % Q == s1).all() and all(i <= j for i, j in zip((G[0], (G[1:128] ** 2).sum(), G1[0], (G1[1:128] ** 2).sum()), CAP)) and (R.abar(rho, s % Q) % Q == q3(fp[64 + PK:64 + HD])).all()
    xc = R.cen(x, P).reshape(32, -1, 256); r['u'] = (sum(xc[:, i] @ m[i] for i in range(D // 256)).reshape(-1) % P == u).all(); g.top = int(abs(xc).max())
    t = tu[:19680].reshape(80, 2, 123)[val]; c = t[:, :, 1:]; r['kits'] = c.max() <= 1 and c.sum(2).max() <= 1 and c.sum((1, 2)).min() >= 1 and (((t[:, :, 0] - (c.argmax(2) << 27)) % P < (NF << 27) + (18 << 23)) | (c.sum(2) == 0)).all()
    y = y.reshape(32, D); e = (y + yp.reshape(32, D)) % Q; r['commit'] = (y[:, :L1].reshape(-1) == y1).all() and (R.abar(rho, e) % Q == pub[0][WO:WO + 128 * K6].view('<u4')).all()
    r['round'] = all(abs(R.cen((e[a] - R.rnd(x[D * a:D * a + D]) - g.err[g.live[a]] - np.rint(sum(g.dither(i, g.live[a]) / P for i in range(nD))).astype(np.int64)) % Q, Q)).max() <= f + 2 for a in (0, 9, 10, 20, 21, 31))
    r['erased'] = not any(p.store[1][X0 - 8 * D:X0].any() or w8(X0, D, XL, 32)(p).any() or w4(YH + 4 * L1, K6, 4 * D, 32)(p).any() or p.store[1][PKEY + 16384:SH].any() for p in ps)
    return [k for k in r if not r[k]]
def controls(ps, g):
    o = []
    for k, part, at_, who in (('up', 1, UP, 1), ('agreed', 0, HD + 550, 1), ('agreed', 0, WO + 128 * K6 - 4, 1), ('codes', 0, CODES + 40, 1), ('codes', 0, CODES + 1060, 1), ('pairs', 1, PKEY + 64 * ps[-1].who[1], 1), ('fit', 1, PSI + 1912, 1), ('fit', 1, YH, 1),
                              ('key', 1, SH + 8 * D + 8, 9), ('key', 1, SQ, 9), ('u', 1, YH - 5184, 9), ('kits', 1, TU + 1968 * int(ps[0].store[0][CODES + 1056]) + 16, 9), ('commit', 1, YH + 4, 9), ('commit', 0, WO, 9), ('erased', 1, X0 + 9, 1)):
        a = [p.store[part][at_:at_ + 4].view('<u4') for p in ps[:who]]; [b.__iadd__(2) for b in a]; o.append(k in clauses(ps, g)); [b.__isub__(2) for b in a]
    a = [p.store[1][TU + 1968 * int(p.store[0][CODES + 1056]):][:992].view('<u8')[::123] for p in ps]; b = [x.copy() for x in a]
    for x in a: x[:] = (x + (60 << 27)) % P
    o.append(clauses(ps, g) == ['kits'])
    for x, y in zip(a, b): x[:] = y
    g.err[g.live[9], 5] += 9; o.append('round' in clauses(ps, g)); g.err[g.live[9], 5] -= 9; return o
def heard(F, B, off):
    g = K.judge(Findings.from_buffer_copy(F)).show() if F.nk else F.show(); return set(g['cheat']) <= set(B) and set(g['silent']) <= set(B) | off and all(set(p) & set(B) for p in g['pairs']), g
def phases(B, g, n):
    "the coordinator's moves on its record and on the stores; the cheaters answer truly, not at all, or falsely by kind"
    c_ = collections.Counter(); rnd = random.Random(g.name); hon = [p for p in B['procs'] if p.who[1] not in g.bad and up(p)]; off = {p.who[1] for p in B['procs'] if p.who[1] not in g.bad and not up(p)}
    for t in range(n):
        how = (None, 'silent', 'shares', 'tags', 'terms', 'responses')[t % 6]; o = sorted(B['left'], key=lambda x: (x < 32 if t % 6 < 2 else not set(g.bad) & set(B['W']) <= set(B['has'].get(x, S)), rnd.random())); I = sorted(o[:3]); B['left'] = I; p = B['ph'][0]; M = b'\0\0' + rnd.randbytes(8)
        X = [a for a in hon if all(a.who[1] in B['has'].get(x, S) for x in I)]; seen, yp = ledger(B['h'], I + [1024 + p]); want = outcome(X, seen[:-g.w], yp, I, p, M); did = set()
        def tam(r, x, y):
            for j in range(g.w) if y and how else ():
                if j in g.bad and y[j]: z = false(how, x[j], y[j], g.w, f, len(I), j); did.add(z != y[j]); y[j] = z
        s = W.sign(B, M, silent=g.bad if how == 'silent' else (), tamper=tam); B['left'] += o[3:]; ok, F = heard(W.found, g.bad, off | set(S) - {a.who[1] for a in X})
        ok &= all(map(up, hon)) and (s is not None or len(X) < B['t']) and (s is None or W.chal == want[0] and bool(s) >= bool(want[1]) and all(verify(B['pk'], M, y) for y in s)); a = I[W.chal // 2] % 32 if s is not None and W.chal < 6 else None
        c_['phases'] += 1; c_['lied'] += True in did; c_['FAILED'] += not ok; c_['named'] += len(F['cheat']); c_['returned'] += I[-1] > 31; c_['none' if s is None else 'empty' if a is None else ('signed' if s else 'refused') + ' false' * bool(g.err[g.live[a]].any())] += 1
    return c_
class Play:
    def __init__(g, name, w, bad): g.name, g.w, g.bad, g.err, g.x, g.y, g.rnd, g.late = name, w, bad, np.zeros((40, D), np.int64), {}, {}, np.random.default_rng(len(name)), []
    @functools.lru_cache(None)
    def dither(g, i, c): return R.dither(g.seeds[i][64 * c:64 * c + 64], g.rid, g.salt[:64], i, c, f)
    def tell(g, m, i, e):
        o = VT * N; k = R.xors([m[j][VT * (i - (i > j)):][:VT] for j in S if j != i]); z = hand.cs(82, k + bytes(W.procs[i].store[0][HD + 544:HD + 608]) + bytes([i, 0]), VT + 120 * D); assert z[:VT] == m[i][o - VT:o]
        m[i] = m[i][:o] + xor(R.encQ((q3(xor(m[i][o:o + 120 * D], z[VT:])) + e.reshape(-1)) % Q), z[VT:]) + m[i][o + 120 * D:]; g.err += e
    def __call__(g, r, m, rep):
        global bad
        n, B = g.name, g.bad; e = np.zeros((40, D), np.int64); put = lambda i, o, y: m.__setitem__(i, m[i][:o] + y + m[i][o + len(y):]); flip = lambda i, o: put(i, o % len(m[i]), bytes([m[i][o] ^ 1]))
        if rep is not None:
            if r == 20:
                for p in W.procs[:g.w]: g.x[p.who[1]], g.y[p.who[1]] = w8(X0, D, XL, 32)(p), w4(YH, D, 4 * D, 32)(p)
                for i in B if n == 'declines' else (): rep[i] = None
            return
        for k, x in list(g.late):
            if k == r:
                if os.fork() == 0: g.name, g.late = x, []; return g(r, m, rep)
                bad += os.wait()[1] != 0
        if r == 1:
            g.salt = hashlib.shake_256(W.seed + struct.pack('<Q', W.n)).digest(128)
            for i in B if n == 'chosen' else (): m[i] = m[0] if i == B[0] else bytes(64); W.procs[i].store[0][HD + 416:HD + 480] = list(m[i]); W.procs[i].store[1][UP + 8:UP + 72] = 0
        if r == 2:
            g.rid = bytes(W.procs[0].store[0][HD + 480:HD + 544]); g.seeds = [bytes(p.store[1][SEEDS:SEEDS + 2560]) for p in W.procs[:nD]]; g.aud, g.live = R.audit_draw(type('T', (), dict(Kc=40, Ka=8)), g.rid, g.salt[64:])[:2]
            for i in B if n in ('unread', 'read') else ():      # hashes of seeds that stay shut, hashes between cheaters, offsets of masks of audited pairs (control: of a kept pair)
                for c in g.live if i < nD else (): flip(i, -192 * (N - 1 + 40 - c))
                for j in B: j != i and put(i, len(m[i]) - 192 * (N - 1 - j + (j > i)), bytes(192))
                wd = N - f; c = D // 2; a = len(m[i]) - 192 * (N - 1 + 40 * (i < nD)) - 3 * -(-(40 * D + 2 * DQ) // wd) * (g.w - f - 1 - (i < g.w)); a = a // 9 * 2 + (a % 9 > 0) + -(128 * (4128 if PK < 2000 else 5600) + 96 * c + 80000) // wd + -(40 * c + 9840) // wd
                for v in g.aud if n == 'unread' else g.live[7:8]: u = a + c * v // wd + 5; put(i, 9 * (u // 2), bytes([m[i][9 * (u // 2)] ^ 1]))
        if r == 3:
            for k, i in enumerate(i for i in B if i < nD):
                e = np.zeros((40, D), np.int64)
                if n == 'small': e = g.rnd.choice((-2, 2), (40, D))
                if n == 'one': e[range(40), g.rnd.integers(D, size=40)] = 100 // f
                if n == 'cancel': e = np.random.default_rng(1).integers(Q, size=(40, D)) * (1 - 2 * k)
                if n == 'large': e[g.live[:10]] = g.rnd.integers(Q, size=(10, D)); e[g.live[10:21], g.rnd.integers(D, size=11)] = 1 << 17
                if n == 'bare': e[g.live] = [-np.rint(g.dither(i, c) / P) for c in g.live]
                if n == 'audited': e[g.aud[3]] = g.rnd.integers(Q, size=D)
                if e.any(): g.tell(m, i, e)
        if (r, n) == (18, 'unread') and g.w < N: put(N - 1, VT * (N - 1), bytes(64 * (N - 1)))
        for k, i in enumerate(B):
            if (r, n) in ((19, 'tag19'), (20, 'tag20')): flip(i, -1 - 32 * (g.w - 2) * k)
            if (r, n) in ((19, 'entry19'), (20, 'entry20')): flip(i, VT * g.w)
            if (r, n) == (20, 'view20'): flip(i, 0)
            if (r, n) in ((12, 'empty12'), (20, 'empty20'), (50, 'declines')): m[i] = b''
            if r == 50 and n in ('silent', 'complains', 'junk'): m[i] = {'silent': None, 'complains': b'\0', 'junk': b'xy'}[n]
def play(name, w, B, late=()):
    g = Play(name, w, B); g.late = late; W.seed += name.encode()
    for i in B if name == 'chosen' else ():      # no hedge, no seed, a pair key of zeros between cheaters, false shares of Gamma and of s_1 modulo q
        W.sk[1, i] = W.sk[1, i][:-64] + bytes(64); x = bytearray(W.files[1, i][0][1]); x[9 * D // 2] ^= 1; x[9 * (D + 128) // 2 + 1] ^= 1
        for j in B: o = len(x) - 8192 + 64 * j; x[o:o + 64] = bytes(64)
        W.files[1, i] = [(W.files[1, i][0][0], bytes(x))]
    st = W.start; W.start = lambda p, *a: st(p, *a, bytes(72) if name == 'chosen' and p[1] in B else None)
    e = W.batch(1, fp, S, 2, w, g); g.h = W.h; took = isinstance(e, dict); ps = [p for p in W.procs[:w] if p.who[1] not in B and up(p)]; ok, F = heard(W.found, B, set()); F = {k: v for k, v in F.items() if v and k != 'claims'}
    ok &= (0 if took else e[0]) == dict(audited=4, read=17, empty12=12, entry19=19, tag19=20, entry20=20, empty20=20, view20=20 * (f % 2), tag20=50, silent=50, complains=50, junk=50).get(g.name, 0)      # the round where it ends
    if not took and e[0] < 50: print('ok  ' if ok and not ps else 'FAIL', N, g.name, 'stops in round', e[0], 'code', e[1], 'ready', len(ps), F, flush=True); os._exit(not ok or len(ps) > 0)
    miss = clauses(ps, g); c = controls(ps, g) if g.name == 'honest' else []; ok &= not miss and all(c); n = collections.Counter()
    if all(map(up, W.procs[:w])) and g.name != 'chosen':      # the stage of stage.py, with the same cheaters
        H = hand.Batch(W, 1, fp, dict(procs=[lite(p) for p in W.procs[:w]])); H.fp, H.cold = fp, g.cold; H.yp = np.frombuffer(g.cold[208 + 256 * K6:], '<u8').reshape(32, D)[:, :L1].astype(np.int64)
        for t in range(int(os.environ.get('STAGE', 3))):
            rnd = random.Random(g.name + str(t))
            try: phase(W, H, lambda pre, *a: Printed(core, pre, *a), rnd, n, {i: {k: rnd.choice(v.split()) for k, v in KINDS.items() if rnd.random() < .5} for i in B if i < w})
            except AssertionError as x: n['FAILED'] += 1; print('FAIL stage', x)
    r = phases(e if took else dict(h=W.h, procs=W.procs[:w], W=S[:w], t=max(T, nD, (w + 4) // 2), pk=fp[64:64 + PK], left=list(range(32)), ph=list(range(l.coord_phases(W.h))), has={}), g, int(os.environ.get('PHASES', 12)) // (1 + (g.name != name)))
    ok &= not r['FAILED'] and not n['FAILED']; print('ok  ' if ok else 'FAIL', N, g.name, 'w', w, 'cheaters', B, 'taken' if took else 'dropped %s' % F, 'ready', len(ps), 'clauses fail', miss, 'controls %d of %d' % (sum(c), len(c)), 'max x', g.top, dict(+r),
          'stage', {k: n[k] for k in ('phases', 'signed', 'failed', 'named', 'disputes') if n[k]}, flush=True); os._exit(not ok or bad > 0)
B = (1,) if f == 1 else (1, 4); late = [(12, 'empty12'), (19, 'tag19'), (19, 'entry19'), (20, 'tag20'), (20, 'entry20'), (20, 'view20'), (20, 'empty20'), (20, 'declines'), (50, 'silent'), (50, 'complains'), (50, 'junk')]
ran = set()
for a in [(x, N, B) for x in 'large small chosen bare one'.split()] + [('unread', N - f + 1, (1, N - 1)[:f])] + [('cancel', N, B)] * (f > 1) + [('honest', N, B, late), ('audited', N, B), ('read', N - f + 1, (1, N - 1)[:f])]:
    if sys.argv[3:] and a[0] not in sys.argv: continue
    ran.add(a[0])
    if os.fork() == 0: play(*a)
    bad += os.wait()[1] != 0
print(bad, 'failed'); sys.exit(bad > 0 or not set(sys.argv[3:]) <= ran)
