"""stage.py OUT READY SEED COUNT [py|c|both]: the stage of lean/Coordinator/Stage.lean on printed parties and ready stores. Up to f holders lie with all secrets at hand, other honest
ones are late, decline or are not ready, answers come in any order. Tested are the claims of Coordinator/Stmt.lean and DisputeCoordStmt.lean, on the model (ref/phasecoord.py), the printed coordinator (CORE: another build of core.c) or both in step."""
import sys, os, pickle, random, collections, functools
H_ = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H_, H_ + '/../ref']
from world import *; import hand, phasecoord; from phasecoord import R, P, Q, encP, lenP, xor, at
class Printed:
    "the entries of the coordinator through core.c (pre is r or h); TRACE keeps the calls for fuzz/"
    log = os.environ.get('TRACE') and open(os.environ['TRACE'], 'wb')
    def __init__(s, L, pre, *a): s.L, s.pre, s.z = L, pre, [np.zeros(1 << 20, np.uint8), np.zeros(1 << 25 if pre == 'r' else 0, np.uint8)]; L.core.restype = C.c_void_p; assert s.go('open', *a) == b''
    def go(s, e, *a):
        e = 'open take next call claim'.split().index(e) + 5 * (s.pre == 'h'); a += (b'',) * (4 - len(a)); n = C.c_uint64(); U = C.c_uint64
        if s.log: s.log.write(struct.pack('<5I', e, *map(len, a)) + b''.join(a))
        p = s.L.core(e, *[U(y) for x in s.z for y in (x.ctypes.data, x.size)], *[y for x in a for y in (x, U(len(x)))], C.byref(n)); r = C.string_at(p, n.value); libc.free(p); return r
    def take(s, k, a): assert s.go('take', a, bytes([k])) == b''
    def next(s, b): return s.go('next', bytes([b]))
    def call(s, k, lk): return s.go('call', bytes([k, lk]))
    def claim(s, *a): return s.go('claim', bytes(a))
class Both:
    def __init__(s, *d): s.d = d
    def __getattr__(s, e):
        def f(*a): r = [getattr(d, e)(*a) for d in s.d]; assert r[0] == r[-1], ('model and print differ', e, a[:1], r[0][:24], r[-1][:24], len(r[0]), len(r[-1])); return r[0]
        return f
class Stage:
    def __init__(s, D, serve, w, X, first): s.D, s.serve, s.w, s.X, s.q, s.told, s.full, s.lates, s.kept, s.waves = D, serve, w, X, [list(first) for _ in range(w)], b'', 0, 0, True, 0; s.p, s.made = first and first[0][-2] or (0 if first else None), 0
    def take(s, k): c = s.q[k].pop(0); a = s.serve(k, c); s.kept &= not (k in s.X and c[0] == 7 and not a); s.D.take(k, a)
    def skip(s, k): s.q[k].pop(0); s.D.take(k, b'')
    def next(s, h):
        al = not any(s.q[k] for k in s.X); s.told = s.D.next(h[0]); s.full += al; s.lates += h[0] == 1; s.kept &= al or h[0] != 1; s.waves += 1
        for k in range(s.w): s.q[k] += [c for c in [s.D.call(k, h[k + 1])] if c]
        assert WILD or all(c[0] == 13 if s.p is None else c[0] == 7 or c[0] in (8, 11) and c[1] == s.p for q in s.q for c in q), 'a call off the case'
    marks = lambda s, o: {k for k in range(s.w) if s.told[o + k:o + k + 1] not in (b'', b'\0')}
    def run(s, rnd, bad, lie, check, end, lk=None):
        "moves at random; late honest parties take or decline at their own rates; lk: in step, with this hint"
        pace = {k: rnd.choice((1, .5) if k in s.X else (1, 1, 1, .5, .1) if k in bad else (1, .3, .05, 0)) for k in range(s.w)}; no = rnd.choice((0, .1, .5)); eager = rnd.choice((0, .1, .5)); dead = rnd.choice((0, .3, 1))
        if lk: pace, eager, dead = {k: k in bad + s.X for k in pace}, 0, 1
        while not end():
            for k in rnd.sample(range(s.w), s.w):
                if k in bad and not lk and rnd.random() < .02: s.D.take(k, rnd.randbytes(rnd.choice((0, 1, 16, 80, 5440))))
                if s.q[k] and rnd.random() < pace[k]:
                    if k in bad:
                        if (a := lie(k, s.q[k].pop(0))) is not None: s.D.take(k, a)
                    elif k not in s.X and rnd.random() < no: s.skip(k)
                    else: s.take(k)
            al = not any(s.q[k] for k in s.X)
            if al and s.told: check()
            if al or rnd.random() < eager: s.next(bytes([al and rnd.random() < dead]) + (lk or rnd.choice((bytes(128), b'?' * 128, rnd.randbytes(128))))); check()
KINDS = {'begin': 'tags alien seal seed along echo cut form junk other empty mute', 0: 'deny sum all junk empty mute', 1: 'v along echo cut form mirror empty mute',
         2: 'x along terms agreed own rests heads content zalong form cut mirror empty mute', 3: 'tickets zeros cut empty mute', 'free': 'content zalong head form empty mute'}
class Liar:
    "false answers of the positions bad; plan[k][step] is the kind, the victims are drawn for each answer"
    def __init__(s, B, procs, req, M, bad, rnd, plan):
        s.B, s.P, s.req, s.M, s.bad, s.rnd, s.plan, s.S = B, procs, req, M, bad, rnd, plan, B.H; s.n, s.p = len(req) // 2 - 17, req[-2]; s.th1, s.th2 = R.phase_th(B.th, req, M); s.L = 11 + 30 * (B.w - 1 - B.f)
        z = rnd.sample([i for k, i in enumerate(s.S) if k not in bad], B.f); s.sh = lambda i, m: int(np.prod([i - u for u in z], dtype=object)) % m; s.fake, s.th3, s.did, s.seen = {}, None, set(), []
    def sum(s, i): return R.xors([R.C(81, s.B.key(i, j), s.th1 + bytes([j, i, 2]), 64) for j in s.S if j != i and j in R.unmask(s.req[:16])])
    def tags(s, i, th, nm, v): return b''.join(R.C(74, s.B.key(i, j), th + bytes([i, j]) + nm + R.le(4, len(v)) + bytes(4) + encP(v), 32) for j in s.S if j != i)
    def flip(s, a, o, n, l): a = bytearray(a); [a.__setitem__(x, a[x] ^ 1 + s.rnd.randrange(255)) for u in s.rnd.sample(range(l), s.rnd.choice((1, s.rnd.randint(1, l)))) for x in [o + n * u + s.rnd.choice((0, n - 1))]]; return bytes(a)
    def zed(s, i, g, c, how):
        K = s.B.K(i, s.p, g // 2, 1 - g % 2 * 2); t = R.encresp(g, K, c); u = 64 + 3 * s.p
        return R.encresp(g, K, t[:u] + R.le(3, Q if how == 'form' else (R.num(t[u:u + 3]) + (s.sh(i, Q) if how == 'zalong' else 1 + i)) % Q) + t[u + 3:])
    def __call__(s, k, c):
        i, g, rnd, B = s.S[k], s.B.w - 1, s.rnd, s.B; step = 'begin' if c[0] == 7 else 'free' if c[0] == 11 else c[2]; how = s.plan[k].get(step) if rnd.random() < .8 or 'all' in s.plan[k] else None
        if step == 1: s.th3 = R.C(66, b'', s.th2 + c[3:14 + 54 * B.w] + b'\0'); c = c[:-64] + s.sum(i)
        if how in ('empty', 'mute'): s.did.add((k, step, how)); return b'' if how == 'empty' else None
        a = serve(s.P[k], c, s.M)
        if step == 0 and k in s.fake and a[16:]: a = a[:16] + s.fake[k]
        if not a or not how or WILD and step != 'begin' and c[1] != s.p: return a
        s.did.add((k, step, how))
        if how == 'cut': return a[:-1]
        if how == 'other': return serve(lite(B.P[i]), c, s.M + b'?')      # from a clone, on another message
        if how == 'mirror': return next((y for y in s.seen if len(y) == len(a)), a)      # the answer of another holder
        if how == 'junk': return rnd.randbytes(len(a))
        if step == 'begin':
            if how == 'tags': return s.flip(a, 0, 64, g)
            if how == 'alien': return b''.join(R.C(81, bytes(64), s.th1 + bytes([i, j, 2]), 64) for j in s.S if j != i) + a[64 * g:]      # under another key
            st = lambda x: R.C(82, x, s.th1 + bytes([i, 2]), 109 + 32 * g); t = xor(a[64 * g:], st(s.sum(i))); v = hand.dec(t[64:109], 10); v[3] = (v[3] + (s.sh(i, P) if how == 'along' else 1 + i)) % P
            if how == 'seal': s.fake[k] = rnd.randbytes(64)
            t = {'seal': t, 'echo': s.flip(t, 109, 32, g), 'form': t[:64] + b'\xff' * 9 + t[73:]}.get(how) or t[:64] + encP(v) + s.tags(i, s.th2, b'\15', v)
            return a[:64 * g] + xor(t, st(s.fake.get(k) or s.sum(i)))
        if step == 0:
            V = [j for j in s.S if j != i and (how == 'all' or j in R.unmask(a[:16]) and rnd.random() < .7)]
            return a[:16] + rnd.randbytes(64) if how == 'sum' else mask(V) + (s.fake.get(k) or s.sum(i)) * (len(V) + 1 >= B.t and len(set(V + [i]) & R.unmask(s.req[16:32])) >= B.T)
        if step == 1:
            m = 9 * s.n; v = hand.dec(a, 2 * s.n); v[1] = (v[1] + (s.sh(i, P) if how == 'along' else 1 + i)) % P; pub = s.P[k].store[0]; d = 24832 + 2048 * int(pub[18560 + s.p])
            return s.flip(a, m, 32, g) if how == 'echo' else b'\xff' * 9 + a[9:] if how == 'form' else encP(v) + s.tags(i, s.th3, bytes([16, 2 * s.n]) + bytes(pub[d:d + 512 * s.n]), v)
        if step == 3: return bytes(len(a)) if how == 'zeros' else s.flip(a, 0, 32, g)
        if step == 'free': return s.flip(a, 0, 1, 64) if how == 'head' else s.zed(i, c[2], a, how)
        m, out = lenP(s.L), b''; only = None if 'all' in s.plan[k] else rnd.choice((None, 0, 1, 2))
        for j in range(s.n):
            K = j and B.K(i, s.p, j - 1, 0); t = R.shut(j, K, a[(64 + m) * j - 64:(64 + m) * j + m])[64:] if j else a[:m]; v = hand.dec(t, s.L)
            if only in (None, j):
                if how in ('x', 'along'): v[0] = (v[0] + (s.sh(i, P) if how == 'along' else 1 + i)) % P
                for u in {'terms': rnd.sample(range(g), rnd.randint(1, g)), 'own': [g], 'rests': rnd.sample(range(g + 1, s.L // 10), 1)}.get(how, []): v[1 + 10 * u + j] = rnd.randrange(P)
                if how == 'agreed': v[1:1 + 10 * g:10] = [(y + s.sh(i, P) ** 2 * (i + 9)) % P for y in v[1:1 + 10 * g:10]]
                t = t[:-1] + b'\xff' if how == 'form' else encP(v)
            out += R.shut(j, K, bytes(63) + bytes([how == 'heads' and only in (None, j)]) + t) if j else t
        for u in range(2 * s.n):
            y = a[len(out):][:5440 if c[3] >> u & 1 else 64]; out += s.flip(y, 0, 1, 64) if how == 'heads' and only in (None, u // 2) else s.zed(i, u, y, how) if y[64:] and how in ('content', 'zalong') else y
        return out
def serve(p, c, M): return p.call('phase' if c[0] == 8 else 'free' if c[0] != 7 else 'begin' if p.who[1] in R.unmask(c[17:33]) else 'assist', c[1:], M if c[0] == 7 else b'')[0] if p else b''
def sheet(pub, head, I): return bytes(pub[1:2593]) + head + bytes(pub[9216:9344]) + b''.join(bytes(pub[139552 + 8192 * (a % 32):][:8192]) for a in I)
def outcome(ps, seen, yp, I, p, M):
    "challenge and signature from the values at 0 of the stores, by the places in Coordinator/Stmt.lean"
    x = [q.who[1] + 1 for q in ps]; v = lambda o, n, b=8: np.array(at(x, [q.store[1][o:o + b * n].view('<u%d' % b).astype(object) for q in ps], 0, P if b == 8 else Q), dtype=np.int64)
    key = v(46760, 3968); s1 = v(78504, 1792, 4); assert np.abs(R.cen(key[:3840], P)).max() <= 2 and (R.cen(key[:1792], P) == R.cen(s1, Q)).all(); mu = R.H(R.H(seen[:2592]) + M)
    L = R.picks(seen[:32], mu, np.frombuffer(seen[2732:], '<u4').astype(np.int64).reshape(-1, 2048), v(1922472 + 80 * p, 10))
    if L is None: return 7, b''
    def ok(g):
        t = v(1765032 + 1968 * int(ps[0].store[0][18464 + 3 * p + g // 2]) + 984 * (g % 2), 123); assert set(t[1:]) <= {0, 1} and t[1:].sum() <= 1
        return t[1:][R.window(int((t[0] - R.formF(L[g][3], v(155304 + 35904 * (I[g // 2] % 32), 256), key[3840:])[0]) % P))].sum()
    g = next((g for g in range(len(L)) if ok(g) and not ok(g ^ 1)), 6)
    return g, b'' if g == 6 else phasecoord.assemble(seen[:2592], mu, L[g], v(1273512 + 15360 * (I[g // 2] % 32), 1792, 4) + R.mldsa.mul_c(L[g][3], R.cen(s1, Q)) + yp[g // 2])
VAL = [(46760, 3968, 8), (78504, 1792, 4), (1765032, 19920, 8)] + [x for a in range(32) for x in ((155304 + 35904 * a, 256, 8), (1273512 + 15360 * a, 1792, 4))]
def lite(s):
    "a clone of a ready process, without the room of the engine"
    p = CProc(s.B); p.who = s.who; p.store = [np.zeros(x, np.uint8) for x in (900000, 2600000)]; p.store[0][:401696] = s.store[0][:401696]; p.store[0][9008:9032].view(np.uint64)[:] = 292896, 1949312, 1949312
    for o, n, b in VAL + [(0, 46760, 1), (1924392, 2048, 1)]: p.store[1][o:o + n * b] = s.store[1][o:o + n * b]
    return p
def deal(W, ps, fp, T, f, N, b, w):
    "the values of the stores ps, shared anew among the last w of N parties, with fresh pair keys"
    g = np.random.default_rng(N); h = fp[8800:8808] + bytes([T, 192 + f, N, b]); K = lambda i: b''.join(R.H(bytes([min(i, j), max(i, j)])) if j < N and j != i else bytes(64) for j in range(128)); out = []
    c = [[np.array(at([q.who[1] + 1 for q in ps], [q.store[1][o:o + z * n].view('<u%d' % z).astype(object) for q in ps], 0, m), dtype=np.int64)] + list(g.integers(m, size=(f, n))) for o, n, z in VAL for m in [P if z == 8 else Q]]
    for i in range(N):
        q = lite(ps[0]); q.who = 1, i; x, y = q.store; x[[8738, 8739, 8740, 8743, 8744, 8746]] = i, f, f, w, 0, max(i + w - N, 0); x[8752:8752 + w] = range(N - w, N); x[9072:9085] = list(h + bytes([i])); y[1704:9896] = list(K(i))
        for (o, n, z), l in zip(VAL, c): y[o:o + n * z] = functools.reduce(lambda s, u: (s * (i + 1) + u) % (P if z == 8 else Q), l[::-1]).astype('<u%d' % z).view(np.uint8)
        W.files[1, i] = [(fp[:8800] + h + bytes([i]), bytes(23232) + K(i))]; out += [q] * (i >= N - w)
    W.com[1] = T, f, N, b; return out, fp[:8800] + h + b'\0'
def load(W, file):
    "FILE, or FILE:T,f,N,b,w for its values dealt anew"
    file, _, new = file.partition(':'); W.com[1], fp, W.files, S, kap, w, cold, l = pickle.load(open(file, 'rb')); ps = []
    for who, size, cut in l:
        q = W.b.proc(); q.who = who; q.store = [x for k, a, x in cut[:2]]; ps.append(lite(q))
    if new: ps, fp = deal(W, ps, fp, *map(int, new.split(',')))
    B = hand.Batch(W, 1, fp, dict(procs=ps)); B.fp, B.cold = fp, cold; B.yp = np.frombuffer(cold[524496:], '<u8').reshape(32, 3840)[:, :1792].astype(np.int64); return B
WILD = os.environ.get('WILD')      # outside the premises: more than f liars and bent inputs; model and print are compared, nothing else is claimed
def bent(rnd, l, at):
    if WILD and rnd.random() < .3: k, o = rnd.choice(at); x = bytearray(l[k]); x[o] = rnd.choice((x[o] ^ 1, x[o] + 1 & 255, 0, 128, 192, 255)); l[k] = rnd.choice((bytes(x), bytes(x), bytes(x), l[k][:-1], l[k] + b'\0'))
    return l
def disputecall(W, B, mk, rnd, bad, inp, true, n):
    "one dispute; true: the value is true at j"
    N, fp = B.N, B.fp; hon = [m for m in range(N) if m not in bad]; X = rnd.sample(hon, rnd.randint(min(2 * B.f + 1, len(hon)) * (rnd.random() < .6), len(hon))); i, j = (inp * 67)[65:67]; how = {m: rnd.choice(('code', 'mute', 'form', 'forge', 'junk', 'deny', 'split')) for m in bad}
    hear = lambda m, c: W.hear((1, m), c[1:]) or b''; key = lambda a, b: pairkey(W.files[1, a][0][1], b); note = lambda *a: R.note(key(*a[1:3]), 1, fp[:64], *a); good = rnd.sample(range(N), rnd.randint(0, N))
    def lie(m, c):
        k, h, x = c[66], how[m], c[1:]
        if h in ('code', 'mute', 'form'): return {'mute': None, 'form': b'xyz'}.get(h, hear(m, c))
        if k == 0: y = hear(m, c); return y[:64 * N - 64] + b''.join(y[64 * N - 64 + 32 * u:][:32] if l in good else bytes(32) for u, l in enumerate(l for l in range(N) if l != m))
        if k == 1: dg = R.C(71, b'', x[66:len(x) - 32 * (x[197] == 3)]); return b''.join(note(dg, m, l, m) if h != 'split' or l in good else bytes(32) for l in range(N) if l != m)
        if k == 2: return b'\0' if h == 'deny' else b'\1' + (b'' if x[67] == m else rnd.randbytes(32) if h == 'junk' else note(x[68:132], m, x[67], x[66]))
        return key(m, x[131]) if h == 'forge' else rnd.randbytes(64) if h == 'junk' else bytes(64)
    s = Stage(mk('h', *bent(rnd, [inp, fp], [(0, x % len(inp)) for x in (0, 9, 65, 66, 131, 196, 197, 202)] + [(1, 8809), (1, 8810)])), hear, N, X, []); can = len(inp) == 1 or hear(i, b'\15' + fp[:64] + bytes([i, 1]) + inp); full = len(X) > 2 * B.f
    def check():
        if WILD: return
        nm, la = s.marks(4), s.marks(132); assert nm <= set(bad), 'an honest party is named in a disputecall'
        assert not full or not any(k in la and (k != j or true) for k in X), 'a good party is left out'
        assert not (len(inp) > 1 and s.told[:3] == b'\1\0\1') or i in nm or j in nm | la, 'no finding'
        assert s.told[2] or s.lates < (2 if not s.told[0] else 3 if len(inp) == 1 else 4), 'no end'; assert s.told[0] >= s.made, 'made is taken back'; s.made = s.told[0]
        assert not (full and len(inp) == 1 and s.told[:3] == b'\1\0\1' and how.get(i, 'code') != 'code' and len(set(X) - set(good)) > B.f) or i in nm, 'a denied row does not name'
        assert not (full and i in X and can and s.told[2]) or s.told[0], 'not heard'
        assert not (full and j in X and true and s.told[:3] == b'\1\0\1') or i in nm, 'a false accuser is not named'
    s.run(rnd, bad, lie, check, lambda: s.waves > 12 or s.told[2:3] == b'\1'); n['disputes'] += 1; n['named in disputes'] += len(s.marks(4)); n['leftout'] += len(s.marks(132)); return can
def unpair(ps, j, I, p, M, rnd):
    "moves the commitment of position j in all stores until it has no pair (as nopair in ref/selftest.py)"
    pk = bytes(ps[0].store[0][1:2593]); mu = R.H(R.H(pk) + M); t0, t1 = R.mldsa.pick_tables(pk[:32]); w = [q.store[0][139552 + 8192 * (I[j] % 32):][:8192].view('<u4') for q in ps]; h = ps[:len(ps) // 2]
    s = R.mldsa.mul_a(pk[:32], R.shift_d(at([q.who[1] + 1 for q in h], [q.store[1][1922472 + 80 * p:][:80].view('<u8').astype(object) for q in h], 0, P), j)); v, now, c = w[0].astype(np.int64), -1, None
    while now < 32:
        y = v.copy()
        if now >= 0: u = rnd.choice(np.flatnonzero((c[now] < 12) | (c[now] > 1011))); y[u] = (y[u] + 512 * (-c[now, u] - 1 if c[now, u] < 12 else 1024 - c[now, u])) % Q
        b = R.mldsa.rd14((y + s) % Q).astype(np.uint16); top = [int(k) for k in np.argsort(R.scores(b, t0, t1, R.mldsa._COST), kind='stable')[:32]]; g = R._pick(pk[:32], mu, b.tobytes())
        if now <= (new := top.index(g[1][0]) if g else 32): v, now, c = y, new, np.array([(b.astype(np.int64) + t0[k % 512] + t1[k // 512] + 512) % 1024 for k in top])
    for x in w: x[:] = v
def phase(W, B, mk, rnd, n, plan=None, few=0, lk=None):
    w, S, f = B.w, B.H, B.f; bad = list(plan) if plan else rnd.sample(range(w), rnd.randint(0, w - f) if WILD else rnd.choice((f, f, rnd.randint(0, f)))); hon = [k for k in range(w) if k not in bad]; ps = [lite(B.P[i]) for i in S]
    X = hon[:B.t if few else w] if plan else rnd.sample(hon, min(len(hon), rnd.choice((B.t, B.t, w, rnd.randint(0, w))))); I = sorted(rnd.sample(range(32), 3 if plan else rnd.randint(1, 3))); p = rnd.randrange(min(24, len(B.valid) // 3) - 1)
    M = b'\0\0' + rnd.randbytes(8)
    if not plan and w < 12 and rnd.random() < .3:      # an earlier phase reclaims items at some
        h = hand.Phase(B, dict(zip(S, ps)), M + b'!', I, p + 1).whole(False); lack = [k for k in range(w) if k not in X and rnd.random() < .5]
        [h.call(i, 'free', h.notice() if k in lack else h.freeing(i)) for k, i in enumerate(S)]; I = sorted([(I[0] + 31) % 32][:(I[0] + 31) % 32 not in I] + h.back()) or [next(a for a in range(32) if a not in I)]
    A = S if plan else set(rnd.sample(S, rnd.randint(0, w))) | {S[k] for k in list(dict.fromkeys(X + hon + bad))[:B.T]}; U = S if plan else set(rnd.sample(S, rnd.randint(B.t, w))) | set(list(A)[:B.T]); req = mask(U) + mask(A) + hand.code(*I, 1024 + p)
    if os.environ.get('NOPAIR'): unpair(ps + list(B.P.values()), rnd.randrange(len(I)), I, p, M, rnd)
    for k in hon:      # not good: no process, the request is spent, or the store was put back
        if k not in X and (y := rnd.random()) < .2: ps[k] = None if y < .05 else lite(B.P[S[k]]) if y < .1 else (serve(ps[k], b'\7' + req, M), ps[k])[1]
    def honest(k, c):      # a clone goes on; outside the premise, a store is put back by one call
        y = rnd.random(); old = ps[k] and y < .1 and lite(ps[k]); a = serve(ps[k], c, M); lie.seen.append(a)
        if old: n['copies'] += 1; ps[k] = old if y < .05 and k not in X else lite(ps[k])
        return a
    seen = sheet(B.P[S[0]].store[0], B.fp[8800:8812], I); yp = np.zeros((3, 1792), np.int64); yp[:len(I)] = B.yp[[a % 32 for a in I]]; wide = lambda L: len(L) >= B.t and sum(S[k] in A for k in L) >= B.T
    assert all(sheet(q.store[0], seen[2592:2604], I) == seen for q in ps if q) and seen[2604:2732] == B.cold[:128]
    want = wide(X); got = len(X) > f and outcome([ps[k] for k in X], seen, yp, I, p, M); was = {k: ps[k].store[0][17408:18464].copy() for k in hon if ps[k]}; waves = 4 if len(X) == w else 8 if bad else 5
    plan = plan or rnd.random() < .4 and dict.fromkeys(bad, {'all': 1, **rnd.choice(({'begin': 'alien', 1: 'echo', 2: 'agreed', 'free': 'zalong'}, {rnd.choice(('begin', 1, 2)): 'along'}, {2: 'zalong', 'free': 'zalong'}))}) or {k: {e: rnd.choice(v.split()) for e, v in KINDS.items() if rnd.random() < d} for d in [rnd.choice((.15, .4, 1))] for k in bad}
    D = mk('r', *bent(rnd, [req, M, seen + bytes(S), R.encQ(yp.reshape(-1))], [(0, 32 + rnd.randrange(4)), (2, 2600 + rnd.randrange(4)), (2, -1), (2, 2735), (2, 2670), (3, 2)])); s = Stage(D, honest, w, X, [b'\7' + req]); lie = Liar(B, ps, req, M, bad, rnd, plan)
    def check():
        if WILD: n['void'] += s.told[3:4] == b'\1'; n['refused'] += len(s.told) == 3; return
        t = s.told; assert s.kept, 'a slip of this script'; assert s.marks(4) <= set(bad), 'an honest holder is named'; assert not s.marks(132) & set(X), 'a good holder is late'; assert not t[3], 'void'
        assert not t[516:] or verify(seen[:2592], M, t[516:]), 'a false signature'
        assert t[2] or s.lates < 9, 'no end'; assert not (got and t[1]) or t[0] == got[0] and (t[516:] or not got[1]), 'another outcome'
        if want and t[1] and not hasattr(s, 'at'): s.at = s.full; n['done at full wave %d' % s.at] += 1
        assert all(set(np.flatnonzero((x == 1) & (ps[k].store[0][17408:18464] != 1))) <= {*I, 1024 + p} for k, x in was.items()), 'an item is lost'
        if any(s.q[k] for k in X): return
        later = [c + 32 for c in I[t[0] // 2 + 1:] if c < 992]; pub = [ps[k].store[0] for k in X]; assert all(was[k][c] or ps[k].store[0][17408 + c] == 1 for k in s.marks(388) & set(X) for c in later), 'no return'
        assert not t[2] or all(x[18560 + p] == 0 or x[18433 + 256 * int(x[18560 + p])] == 1 for x in pub), 'a phase stays open'
        assert not (want and (t[2] or s.full >= waves)) or t[1] and (not later or set(X) <= s.marks(388)) and (t[2] or len(X) < w), 'no outcome, key or end'; n['waves %d' % waves] += want and s.full == waves
    s.run(rnd, bad, lie, check, lambda: s.full >= 10 or s.told[2:3] == b'\1' and not want, lk)
    while not s.told[2]: [s.take(k) for k in X for _ in list(s.q[k])]; s.next(b'\1' + bytes(128)); check()
    for k in hon:
        while s.q[k]: s.take(k)
        assert WILD or not ps[k] or ps[k].store[0][0] == 4 and ps[k].store[1][1568] == 1, 'an honest process has ended'
    check(); cl = {(i, u, k): c for i in range(w) for u in range(w) for k in range(6) if (c := D.claim(i, u, k))}; Y = set(range(w)) - s.marks(4) - s.marks(132); out = s.marks(4) | s.marks(132)
    owes = lambda i: any((i, u, k) in cl for u in Y for k in (0, 3, 4, 5)) or any(sum((i, u, k) in cl for u in X) >= 2 * f for k in (1, 2)); back = any(c < 992 for c in I[s.told[0] // 2 + 1:])
    assert WILD or len(X) <= 2 * f or not wide(Y) or any(i in X and u in Y and k == 0 for i, u, k in cl) or s.told[1] and not (back and any(not owes(i) for i in Y - s.marks(388))), 'no finding'
    def plaint(i, u, k): a, b = S[i], S[u]; st = b'\5' + B.fp[:64] + bytes([a, b]) + R.prog_hash(B.key(a, b), B.fp[:64], a, b)[:64] + cl[i, u, k]; y = R.read_claim(R.Reader(st), B.fp[:64], B.N); return st, y[6](B.key(a, b)) == y[5]
    assert WILD or all(sum(plaint(*y)[1] for y in cl if y[::2] == (i, k)) < 2 * f for i in X for k in (1, 2)), 'a good holder keeps 2f true tags'
    for i, u, k in rnd.sample(sorted(cl), min(len(cl), 3)):
        st, true = plaint(i, u, k)
        can = disputecall(W, B, mk, rnd, [S[z] for z in bad], st, true, n); assert WILD or u in bad or true, 'a false claim on an honest holder'; assert WILD or i in bad or k in (1, 2) or can, 'an honest holder cannot claim'
    n['phases'] += 1; n['wide'] += bool(want); n['challenge %d' % s.told[0]] += 1; n['signed'] += len(s.told) > 516; n['failed'] += not s.told[1]; n['named'] += len(s.marks(4)); n['claims'] += len(cl); n['most waves'] = max(n['most waves'], s.waves)
    return lie.did, s.marks(4), out, {x for i, u, k in cl for x in (i, u)}
if __name__ == '__main__':
    out, file, seed, count, how = (sys.argv[1:] + ['py'])[:5]; W = World(CBack(out, inplace=True), None); B = load(W, file); L = how != 'py' and C.CDLL(os.environ.get('CORE', out + '/core.so')); n = collections.Counter()
    mk = lambda pre, *a: Both(*[(phasecoord.PhaseCoord if pre == 'r' else phasecoord.DisputeCoord)(*a)] * (how != 'c'), *[Printed(L, pre, *a) for _ in range(how != 'py')])
    for t in range(int(os.environ.get('FROM', 0)), int(count)):
        rnd = random.Random('%s %d' % (seed, t))
        try:
            phase(W, B, mk, rnd, n); m = rnd.randrange(B.N); disputecall(W, B, mk, rnd, rnd.sample(range(B.N), B.f), bytes([m]), False, n)
        except AssertionError as e: n['FAILED'] += 1; print('FAIL', t, e, flush=True)
    if os.environ.get('KINDS'):      # controls: one kind at one holder; it is named, late or in a claim
        for e, v in KINDS.items():
            for k in v.split():
                pre = {0: {'begin': 'seal'}, 3: {2: 'own'}}.get(e, {}); hit = []
                for t in range(int(os.environ['KINDS'])): j = t % 2; did, g, o, c = phase(W, B, mk, random.Random('%s %s %s %d' % (seed, e, k, t)), n, {j: {**pre, e: k, 'all': 1}}, t % 4 // 2, b'?' * 128 if e == 2 else bytes(128)); hit += ['-' if (j, e, k) not in did else 'named' if j in g else 'late' if j in o else 'claim' if j in c else 'free']
                print('control', e, k, dict(collections.Counter(hit)), flush=True)
    print(file, how, dict(sorted(n.items()))); sys.exit(n['FAILED'] > 0)
