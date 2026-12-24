"""hunt.py OUT PART...: the holes and mutants woven into OUT against honest traces and changed or forged calls (the parts are at the end). Replies and reveals are compared with those of the unchanged code, call by call, until the stores agree again. State: OUT/state.bin."""
import sys, os, json, mmap, struct, random, zlib, signal, hashlib, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); from world import *
O = sys.argv[1]; TR = os.environ.get('TRACES', ''); LST = json.load(open(O + '/list.json')); n = len(LST); END = time.time() + float(os.environ.get('SECS', 1e9))
if not os.path.exists(O + '/state.bin'): open(O + '/state.bin', 'wb').write(bytes(4 * n))
S = np.frombuffer(mmap.mmap(os.open(O + '/state.bin', os.O_RDWR), 4 * n), np.uint8).reshape(4, n)    # caught by, reached, store differs, tries
B = CBack(O, inplace=True); on, inf = (np.ctypeslib.as_array((C.c_uint8 * n).in_dll(B.L.l, x)) for x in ('on', 'inf')); FN = [x.get('fn') if x['kind'] == 'hole' else None for x in LST]
R = random.Random(os.environ.get('SEED', 1))
def call(st, c): r = B.L.entry(B.name(c[0]), st, *c[1:], inplace=True); return r, B.L.reveals, B.L.commits, B.L.replies, len(st[0]) and st[0][0] == 5 and bytes(st[0][:1313])
crc = lambda st: (zlib.crc32(st[0]), zlib.crc32(st[1]))
def trial(st, seq, exp, i, ks):
    pid = os.fork()
    if not pid:
        signal.alarm(int(os.environ.get('ALARM', 40))); on[ks] = 1
        for j in range(i, len(seq)):
            if call(st, seq[j]) != exp[j][0]: os._exit(1)
            if exp[j][1] and crc(st) == exp[j][1]: os._exit(0)
        os._exit(2 if exp[0][1] else 0)
    r = os.waitpid(pid, 0)[1]; return os.WEXITSTATUS(r) if os.WIFEXITED(r) else 1
def split(st, seq, exp, i, ks, kind):
    r = trial(st, seq, exp, i, ks)
    if r and len(ks) > 1: split(st, seq, exp, i, ks[:len(ks) // 2], kind); split(st, seq, exp, i, ks[len(ks) // 2:], kind)
    elif r == 1: S[0, ks[0]] = kind; print('caught', kind, seq[i][0], LST[ks[0]].get('name') or (LST[ks[0]]['fn'], LST[ks[0]]['line'], LST[ks[0]]['how']), flush=True)
    elif r == 2: S[2, ks[0]] = min(S[2, ks[0]] + 1, 200)
def test(st, seq, kind, where=None, cap=0):
    """st: a copy of the store before seq; where(i, result, store): whether holes are tried at call i"""
    w = [x.copy() for x in st]; exp, hit = [], []
    for i, c in enumerate(seq): inf[:] = 0; r = call(w, c); exp.append((r, crc(w))); hit.append(np.flatnonzero(inf) if not where or where(i, r, w) else [])
    for i, c in enumerate(seq):
        if len(hit[i]):
            S[1, hit[i]] = 1; ks = [k for k in hit[i] if not S[0, k] and S[2, k] < int(os.environ.get("KEEP", 3 + 3 * kind)) and (not cap or S[3, k] < cap)]; seen = {}; groups = {}
            for k in ks: g = seen[FN[k]] = seen.get(FN[k], 0) + 1 if FN[k] else 0; groups.setdefault(g + 99 * int(S[2, k] > 0) * k, []).append(k)
            for g in ([[k] for k in ks] if os.environ.get('SINGLE') else groups.values()):
                if time.time() < END: split(st, seq, exp, i, g, kind); S[3, g] += bool(cap)
        if i + 1 < len(seq) and any(len(h) for h in hit[i + 1:]): call(st, c)
        else: break
def blank(c): a, b = B.sizes(c[0], c[1], c[2]); return [np.zeros(a, np.uint8), np.zeros(b, np.uint8)]
def read(f):
    d, k, P = open(f'{TR}/{f}.bin', 'rb').read(), 0, {}
    while k < len(d):
        e, h = NAMES[d[k]], struct.unpack_from('<I', d, k + 1)[0]; k += 5; x = []
        for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
        if e in NAMES[:5]: P[h] = []
        P[h].append((e, *x[:4]) if e in NAMES[:5] else (e, x[0], x[1], b'', b''))
    return [p for p in P.values() if p[0][0] != 'make']
C0 = hashlib.new('KECCAK-KMAC-256'); C0.update((bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-44 v1').ljust(136, b'\0'))
def parts(x, o):
    u = lambda o, n: int.from_bytes(x[o:o + n], 'little'); lp = lambda n: 9 * (n // 2) + 5 * (n % 2); cuts = [o]; o += 8 + lp(u(o, 4)) + 3 * u(o + 4, 4); cuts.append(o); c = u(o, 2); o += 2
    for _ in range(c): o += 9 + lp(u(o + 1, 4)) + 3 * u(o + 5, 4); cuts.append(o)
    cuts.append(o); o += {0: 1, 1: 65, 2: 5 + 3 * u(o + 1, 4), 3: 5 + lp(u(o + 1, 4))}[x[o]]; return cuts, o
def poke(x, a, b):
    if b <= a: return
    i = R.choice([R.randrange(a, b), b - 1 - R.randrange(min(b - a, 40)), a + R.randrange(min(b - a, 24))]); k = R.randrange(4)
    if k < 3: x[i] ^= 1 << R.randrange(8 if k else 2)
    else: x[i:i + 9] = R.choice([b'\xff', b'\0']) * len(x[i:i + 9])
code = lambda *c: b''.join(struct.pack('<H', v % 65536) for v in c)
def changes(c, st, prev):
    e, x, m = c[:3]; pub = st[0]; out = [prev] if prev else []; z = lambda e, x, m=b'': out.append((e, bytes(x), m, b'', b''))
    z(e, x + b'\0', m); z(e, x[:-1], m); z(e, b'', m); z('close', b''); g = int(pub[4391]) + int(pub[4392]) - 1; z('handed', R.randbytes(48 * g)); z('handed', R.randbytes(48 * (int(pub[4391]) - 1))); z(R.choice(NAMES[5:]), x, m)
    if e == 'step':                                         # the true view tags
        y = b''
        for j in pub[4400:4401 + g]:
            if j != pub[4386]: h = C0.copy(); h.update(bytes([81, 0, 0]) + bytes(st[1][1312 + 64 * int(j):][:64]) + bytes(pub[4928:4992]) + bytes([j, pub[4386], 0])); y += h.digest(48)
        z('handed', y)
    if e == 'first':
        n = g + 1
        for a, b in ((0, 64 * n), (64 * int(pub[4394]), 64 * int(pub[4394]) + 64), (64 * n, len(x) - 64 * n), (len(x) - 64 * n, len(x))): y = bytearray(x); poke(y, a, b); z(e, y)
    if e in ('step', 'phase'):
        s = e == 'phase'; cuts, o = parts(x, s); n = 0 if s else int(pub[4391]) + (0 if pub[4385] == 4 and pub[4393] > 18 else int(pub[4392])); t = len(x) - 64 * n; k = (48 if pub[10880 + 256 * x[0]] == 1 else 0) if s else 0 if pub[4393] == 2 else 48
        for a, b in list(zip(cuts, cuts[1:] + [o])) + [(o, t - k), (o, t - k), (max(o, t - k - 33 * g), t - k), (t - k, t), (t, len(x))]:
            for fix in (1, 0) if a >= o else (1,):
                y = bytearray(x); poke(y, a, b)
                if fix and n: h = C0.copy(); h.update(bytes([85, 0, 0, k]) + y[t - k:t] + y[o:t - k]); p = t + 64 * int(pub[4394]); y[p:p + 64] = h.digest(64)
                if y != x: z(e, y)
        if s: z(e, bytes([x[0] + 1]) + x[1:]); [z(e, bytes([j]) + x[1:]) for j in range(x[0])]; z('begin', code(R.randrange(32), 1024 + R.randrange(24)), b'\0\0x'); [z('free', bytes([x[0], j]) + bytes(45)) for j in (0, 1, 2, 5, 6)]
    if e == 'begin' and len(x) > 3:
        K = int(pub[4389])
        p = x[-2] + 1024; c0 = x[0] + 256 * x[1]
        for y in ([K, p], [c0, c0, p], [K - 1, K - 2, p], [0, p], [1, p], [], [p], [c0], [c0, c0 + 32, p], [c0 + 32, p], [c0, p - 1], [c0, p + 1], [c0, p, p + 1], [c0, 1056], [c0, 1055], [c0, 65535], [c0, 1023],
                  [c0, K - 1], [K - 2, K - 1], list(range(4)) + [p], list(range(K - 4, K)) + [p], list(range(K - 3, K)) + [p], [K - 1, 1047], [K - 1, 1048], [p, p + 1], [c0 + 256, p], [K - 1, 32, p], [K - 1, 33, 34, p]): z(e, code(*y), m)
        z(e, x, b'\xff' + m); z(e, x, b'')
    if e == 'free':
        for j in range(8): z(e, x[:1] + bytes([j]) + x[2:])
        for j in range(x[0] + 2): z(e, bytes([j]) + x[1:])
        for o in (2, 7, 12, 24, 40, 45, 46): y = bytearray(x); y[o] ^= 1; z(e, y)
        z(e, x[:2] + b'\xff' * 45); z(e, x[:38] + b'\xff' * 9); z(e, x[:1] + b'\6' + b'\xff' * 45); z('phase', x)
    return out
def forged(c, st):
    """replies with changed values under valid tags, as peers that hold the keys could send them: one entry off the line, or all entries moved along a line"""
    e, x = c[:2]; pub, sec = st; s = e == 'phase'; me = int(pub[4386]); u = lambda o, n: int.from_bytes(x[o:o + n], 'little'); lp = lambda n: 9 * (n // 2) + 5 * (n % 2)
    def lst(o):
        r = {}; c = u(o, 2); o += 2
        for _ in range(c): r[x[o]] = (o + 9, u(o + 1, 4), u(o + 5, 4)); o += 9 + lp(u(o + 1, 4)) + 3 * u(o + 5, 4)
        return r, o
    S_ = (s + 8, u(s, 4), u(s + 4, 4)); E, o = lst(S_[0] + lp(S_[1]) + 3 * S_[2]); Wd = (o + 5, u(o + 1, 4), 0) if x[o] == 3 else None; v0 = parts(x, s)[1]
    Y, o = lst(lst(lst(v0)[1])[1]); o += 8 + lp(u(o, 4)); o += 8 + lp(u(o, 4)) + 3 * u(o + 4, 4); tags = {x[o + 2 + 33 * i]: o + 3 + 33 * i for i in range(u(o, 2))}
    n = 0 if s else (len(x) - o - 2 - 33 * len(tags)) // 64; t = len(x) - 64 * n; k = 0 if s or pub[4393] == 2 else 48; a = 10880 + 256 * x[0]; th = bytes(pub[a + 136:a + 200] if s else pub[4928:4992]); A = Y or E
    def get(y, v, i, m):
        if m: return int.from_bytes(y[v[0] + lp(v[1]) + 3 * i:][:3], 'little')
        return int.from_bytes(y[v[0] + 9 * (i // 2):][:9 if i | 1 < v[1] else 5], 'little') >> 34 * (i % 2) & (1 << 34) - 1
    def put(y, v, i, m, z):
        if m: o = v[0] + lp(v[1]) + 3 * i; y[o:o + 3] = z.to_bytes(3, 'little'); return
        o, l = v[0] + 9 * (i // 2), 9 if i | 1 < v[1] else 5; w = int.from_bytes(y[o:o + l], 'little'); y[o:o + l] = (w & ~((1 << 34) - 1 << 34 * (i % 2)) | z << 34 * (i % 2)).to_bytes(l, 'little')
    def tag(y, j, nm):
        o, p, q_ = A.get(j, (0, 0, 0)); h = C0.copy(); h.update(bytes([74, 0, 0]) + bytes(sec[1312 + 64 * j:][:64]) + th + bytes([j, me]) + nm + struct.pack('<II', p, q_) + y[o:o + lp(p) + 3 * q_]); return h.digest(32)
    d = 19072 + 2048 * x[0]; m_ = 2 * int(pub[a + 2]); nm = next((z for z in [bytes([i]) for i in range(16)] + [bytes([16, m_]) + bytes(pub[d:d + 256 * m_])] for j in list(tags)[:1] if tag(x, j, z) == x[tags[j]:tags[j] + 32]), None)
    out = []
    def done(y, spoil=()):
        for j in tags: y[tags[j]:tags[j] + 32] = tag(y, j, nm) if nm else y[tags[j]:tags[j] + 32]
        for j in spoil: y[tags[j]] ^= 1
        if n: h = C0.copy(); h.update(bytes([85, 0, 0, k]) + y[t - k:t] + y[v0:t - k]); p = t + 64 * int(pub[4394]); y[p:p + 64] = h.digest(64)
        out.append((e, bytes(y), b'', b'', b''))
    if len(tags) > 1: done(bytearray(x), list(tags)[:2])
    for v in (S_, Wd):
        for z, l in ((0, 1), (0, 8), (2, 1), (0, 5), (1, 8)) if v and v[1] else (): y = bytearray(x); [put(y, v, i, 0, z) for i in range(min(l, v[1]))]; done(y)
        if v and v[2]: y = bytearray(x); put(y, v, 0, 1, 8380417 + get(x, v, 0, 1)); done(y)
    pt = lambda j: j % 128 + 1
    def line(y, i, m, to, root, side):
        p = 8380417 if m else 16291530649; js = [j for j in A if A[j][1 + m] > i and j // 128 == side]
        if len(js) < 2: return
        a, b = js[:2]; z = (get(x, A[a], i, m) * pt(b) - get(x, A[b], i, m) * pt(a)) * pow(pt(b) - pt(a), -1, p) % p; c = (to - z) % p if to is not None else 1
        for j in js: put(y, A[j], i, m, (get(x, A[j], i, m) + (c * (pt(me) - pt(j)) * pow(pt(me), -1, p) if root else c)) % p)
    for m in (0, 1):
        L = max((A[j][1 + m] for j in A), default=0); p = 8380417 if m else 16291530649
        for i in sorted({0, 1, 2, 5, 8, 9, 16, 24, 31, 33, 50, 55, L // 2, L - 50, L - 49, L - 48, L - 1} & set(range(L))):
            for j in {min(set(A) - {me}), max(set(A) - {me}), max(j for j in A if j < 128 or min(A) > 127)} - {me}:
                if A[j][1 + m] > i: y = bytearray(x); put(y, A[j], i, m, (get(x, A[j], i, m) + 1) % p); done(y)
            for to, root, side in ((None, 1, 0), (0, 1, 0), (None, 0, 0), (p - 1, 1, 0), (None, 1, 1)): y = bytearray(x); line(y, i, m, to, root, side); y != x and done(y)
        if m and L: j = max(set(A) - {me}); y = bytearray(x); put(y, A[j], 0, 1, 8380417 + get(x, A[j], 0, 1)); done(y)
        if not m and 8 <= L <= 16:
            for o in range(0, L, 8):
                for z in (0, 1, 2): y = bytearray(x); [line(y, o + i, 0, z * (i == 0), 1, 0) for i in range(8)]; done(y)
    return out
def starts(c):
    e, x, m, p, co = c; out = []
    for j, spots in ((1, [0, 64, 65, 66, 67, 68, 69, len(x) - 4000, len(x) - 1]), (2, [1184, 1185, 1192, 1193, 1194, 1195, 1300, 2660, 5632, 5640, 5641, 5642, 5643, 5644, 5652, 5653, 5654, len(m) - 1184, len(m) - 40])):
        for s in spots:
            for d in (1, -1, 2, 0x7d):
                y = bytearray(c[j])
                if 0 <= s < len(y): y[s] = (y[s] + d) % 256; out.append(c[:j] + (bytes(y),) + c[j + 1:])
    if e != 'keygen':
        n = x[67]
        for S_ in (x[68:67 + n], x[69:68 + n], x[68:69] + x[68:67 + n], x[68:68 + n][::-1], x[68:67 + n] + b'\x70'): out.append((e, x[:67] + bytes([len(S_)]) + S_ + x[68 + n:], m, p, co))
        for K, a, w in ((32, 2, 2), (32, 3, 3), (32, 4, 3), (32, 0, 3), (32, 0, 0), (32, 1, 3), (32, 2, 9), (32, 2, n + 1), (0, 0, 0), (36, 2, 3), (33, 2, 3), (31, 2, 3), (28, 2, 3), (4, 2, 3)): out.append((e, x[:64] + bytes([K, a, w]) + x[67:], m, p, co))
        if e != 'batch': y = bytearray(x); y[-3:] = (8380418).to_bytes(3, 'little'); y[-3073] = 255; y[-3074] |= 192; out.append((e, bytes(y), m, p, co))
    y = bytearray(m); y[-1184:-1181] = b'\xff\xff\xff'; out += [(e, x, bytes(y), p, co), (e, x, m, p, co[:-1]), (e, x, m, p[:-1], co), (e, x, m[:-1], p, co), (e, x + b'\0', m, p, co)]
    return out
stop = lambda i, r, w: r[0][0] == b'' or w[0][0] == 6
for part in sys.argv[2:]:
    kind, *a = part.split(':')
    if kind == 'replay':
        for f in a:
          S[3] *= bool(os.environ.get('GOON')); lo, hi = map(int, os.environ.get('FROM', '0,9999').split(',')); [test(blank(p[0]), p[:hi + int(os.environ.get('AHEAD', 9999))], 1, lambda i, r, w: lo <= i < hi, cap=int(os.environ.get('CAP', 2))) for j, p in enumerate(read(f)) if str(j) in os.environ.get('WHO', str(j)).split(',')]; print('done', f, int((S[0] > 0).sum()), flush=True)
    if kind == 'changed':
        for f in a:
            ps = read(f); k = 0
            for p in [ps[int(j)] for j in os.environ.get('WHO', '0').split(',')]:
                for c in starts(p[0]) if os.environ.get('STARTS') else []: test([np.zeros(2 * a, np.uint8) for a in B.sizes(*p[0][:3])], [c], 2); k += 1
                for e in NAMES[5:]: test([np.zeros(0, np.uint8), np.zeros(0, np.uint8)], [(e, b'\0', b'', b'', b'')], 2)
                st = blank(p[0]); call(st, p[0])
                for i in range(1, len(p) + 1):
                    cs = changes(p[i], st, p[i - 1] if i > 1 else None) if i < len(p) else [p[-1], ('close', b'', b'', b'', b''), ('begin', code(0, 1024), b'\0\0m', b'', b'')]
                    if os.environ.get('FORGE'): cs = forged(p[i], st) if i < len(p) and p[i][0] in ('step', 'phase') else []
                    if i < len(p) and p[i][0] in ('phase', 'free', 'begin'): z = [x.copy() for x in st]; z[1][1184] = 0; test(z, [p[i]], 2)          # another phase has failed in silence
                    lo, hi, per = map(int, os.environ.get('CALLS', '0,999,999').split(','))
                    for c in R.sample(cs, min(per, len(cs))) if lo <= i < hi else []:
                        if time.time() < END: test([x.copy() for x in st], [c] + p[i:i + 1 + (st[0][0] > 2)], 2, lambda i, r, w: i == 0 or r[0][0] == b''); k += 1
                    for c in cs if os.environ.get('AFTER') and lo <= i < hi else []: test([x.copy() for x in st], [p[i], c], 2)      # the true reply, then another one for the same round
                    if i < len(p): call(st, p[i])
            print('done', f, k, 'changed calls', int((S[0] > 0).sum()), flush=True)
    if kind == 'rest':                                      # each open site from its first call to the end of the trace, in groups of GROUP; MOD=r,m takes a part; DONE keeps what was tried
        r_, m_ = map(int, os.environ.get('MOD', '0,1').split(',')); dn = os.environ['DONE']; done = set(open(dn).read().split()) if os.path.exists(dn) else set(); g_ = int(os.environ.get('GROUP', 1))
        for f in a:
            ps = read(f)
            for w_ in os.environ.get('WHO', '0').split(','):
                p = ps[int(w_)][:int(os.environ.get('AHEAD', 9999))]; w = blank(p[0]); exp, first = [], {}
                for i, c in enumerate(p): inf[:] = 0; exp.append((call(w, c), None)); [first.setdefault(k, i) for k in np.flatnonzero(inf)]
                st = blank(p[0])
                for i, c in enumerate(p):
                    ks = [k for k in first if first[k] == i and not S[0, k] and k % m_ == r_ and f'{f}.{w_}.{k}' not in done]
                    for j in range(0, len(ks), g_):
                        if time.time() < END: g = [k for k in ks[j:j + g_] if not S[0, k]]; g and split(st, p, exp, i, g, 1); open(dn, 'a').write(''.join(f'{f}.{w_}.{k}\n' for k in ks[j:j + g_]))
                    if time.time() > END: break
                    call(st, c)
            print('done', f, int((S[0] > 0).sum()), flush=True)
    if kind == 'aim':                                       # reclaims, early and false keys, own entries moved with all others, on the first phases of a trace
        for f in a:
            p = read(f)[int(os.environ.get('WHO', 0))]; b = next(i for i, c in enumerate(p) if c[0] == 'begin'); st = blank(p[0]); [call(st, c) for c in p[:b]]; z = lambda e, x, m=b'': (e, x, m, b'', b'')
            for i in range(b, min(len(p), b + int(os.environ.get('AHEAD', 32)))):
                if time.time() > END: break
                c = p[i]; cp = lambda: [x.copy() for x in st]
                if c[0] == 'begin': I = struct.unpack_from('<%dH' % (len(c[1]) // 2), c[1])
                if c[0] == 'free' and c[1][1] < 6:
                    for x in I[:-1]: test(cp(), [c, z('begin', code(x + 32, 1045), b'\0\0y')], 2)
                    y = bytearray(c[1]); y[43] ^= 1; test(cp(), [z('free', bytes(y)), c], 2); test(cp(), [z('free', c[1] + b'\0'), c], 2)
                if c[0] == 'phase' and p[i + 1][0] == 'free' and p[i + 1][1][1] < 6: test(cp(), [p[i + 1], c, p[i + 1]], 2)
                if c[0] == 'phase' and i == b + 1: [test(cp(), [y, c], 2) for y in forged(c, st)[int(os.environ.get('LAST', 0)):] if time.time() < END - 40]
                if c[0] == 'phase' and not os.environ.get('LAST'): test(cp(), [c], 1)
                call(st, c)
            print('done', f, int((S[0] > 0).sum()), flush=True)
    if kind == 'single':                                    # each open site alone, on the online calls of a trace, with further requests and keys after each free
        for f in a:
            for p in read(f)[:int(os.environ.get('PROCS', 2))]:
                b = next((i for i, c in enumerate(p) if c[0] == 'begin'), None)
                if b is None: continue
                st = blank(p[0]); [call(st, c) for c in p[:b - 2]]; seqs = [p[b - 2:]]; K = int(st[0][4389]); z = lambda e, x, m=b'': (e, x, m, b'', b'')
                for i, c in enumerate(p):
                    if c[0] == 'free': seqs.append(p[b - 2:i + 1] + [c] + p[i + 1:]); seqs.append(p[b - 2:i + 1] + [z('begin', code(a + 32 * g, 1024 + q), b'\0\0y') for q in (0, 1, 2, 23, 24) for g in range(3) for a in range(0, K, 3)])
                for seq in seqs:
                    w = [x.copy() for x in st]; inf[:] = 0; exp = [(call(w, c), None) for c in seq]
                    for k in np.flatnonzero(inf):
                        if not S[0, k] and time.time() < END: split(st, seq, exp, 0, [k], 2)
            print('done', f, int((S[0] > 0).sum()), flush=True)
    if kind == 'asm':                                       # inputs of Assemble made in the clear, and changed ones
        sys.path.insert(0, H + '/../ref'); import mldsa; g = np.random.default_rng(5); Q_ = 8380417; rho = g.bytes(32); s_ = g.integers(-2, 3, 2048); pk = mldsa.pk_encode(rho, mldsa.img(rho, s_ % Q_)); t0, t1 = mldsa.pick_tables(rho)
        for j in range(int(a[0])):
            y = np.rint(np.concatenate([g.normal(0, 14000 + 9000 * (j % 4 == 3), 1024), g.normal(0, 3000 + 3000 * (j % 3), 1024)])).astype(np.int64); wt = mldsa.rd14(mldsa.img(rho, y % Q_)); k_ = int(g.integers(8192)); m_ = b'\0\0m%d' % j if j % 5 else b''
            w1 = (wt + t0[k_ % 512] + t1[k_ // 512] + 512) % 45056 // 1024; c_ = np.array(mldsa.sample_in_ball(mldsa.H(mldsa.H(mldsa.H(pk, 64) + m_, 64) + mldsa.pack(6, w1), 32))); z_ = (y[:1024] + mldsa.mul_c(c_, s_[:1024])) % Q_
            x = pk + struct.pack('<H', k_) + wt.astype('<u2').tobytes() + b''.join(int(v).to_bytes(3, 'little') for v in z_); y2 = bytearray(x); y2[1313] |= 32; y3 = bytearray(x); y3[1315] = 255; y4 = bytearray(x); y4[-1] |= 128
            for v in (x, x + b'\0', x[:-1], bytes(y2), bytes(y3), bytes(y4)): test([np.zeros(0, np.uint8), np.zeros(0, np.uint8)], [('asm', v, m_, b'', b'')], 2)
        print('done asm', int((S[0] > 0).sum()), flush=True)
    if time.time() > END: print('out of time', flush=True)
    if kind == 'table':
        for k in range(1, n):
            x = LST[k]; r = ['', 'replay', 'changed'][S[0, k]] or ('store only' if S[2, k] else 'no change seen' if S[1, k] else 'not reached')
            print(k, r, '|', x.get('name') or f"{x['fn']} {x['line']} {x['how']} | {x['text']}")
