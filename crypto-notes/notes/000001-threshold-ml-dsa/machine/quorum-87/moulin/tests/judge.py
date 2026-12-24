"""judge.py OUT [table batch replay cells gaps phase framing glue gaplist pairs sets]: faults of parties 1 and 4 among seven (f = 2), and what the coordinator finds. Each finding is heard
under each conduct of the two in the dispute: no honest party is named or left out as late, no key of two honest parties is shown, and a cheater goes out."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; from disputecoord import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'judge'); res = []; part = lambda x: len(sys.argv) == 2 or x in sys.argv
N, f, BAD = 7, 2, (1, 4); W.committee(1, 5, f, N, 3); fp = W.keygen(1); W.judge = True; S = list(range(N)); K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((1, m), x)); h = 64 * N
key = lambda a, b: pairkey(W.files[1, a][0][1], b)
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
def liar(how, good=()):
    def lie(m, x, y):
        if m not in BAD or how == 'code': return y
        k = x[65]
        if how == 'mute': return None
        if how == 'form': return b'xyz'
        if k == 0: return y if how != 'rows' else W.rnd(64 * (N - 1)) + y[64 * (N - 1):]
        if k == 1: dg = K.hash(71, x[66:len(x) - 32 * (x[197] == 3)]); return b''.join(K.note(key(m, l), dg, m, l, m) if how != 'split' or l in good else bytes(32) for l in S if l != m)
        if k == 2: i, j = x[66:68]; return b'\0' if how != 'junk' and i not in BAD else b'\1' + (b'' if j == m else W.rnd(32) if how == 'junk' else K.note(key(m, j), x[68:132], m, j, i))
        return W.rnd(64) if how == 'junk' else key(m, x[131]) if how == 'forge' else b''
    return lie
WAYS = [('code',), ('mute',), ('form',), ('forge',), ('junk',), ('rows',)] + [('split', g) for g in ((), (0,), (2, 3), (0, 2, 4), (2, 3, 5), (1, 4, 6))]
def heard(name, F, must=True, forged=None):
    """forged: the party that a false claim with valid notes names"""
    keep, bad, first = K.t, [], F.show()
    for w in WAYS if F.nk else WAYS[:1]:
        K.t = table() if w[0] == 'rows' else keep; g = K.judge(Findings.from_buffer_copy(F), lie=liar(*w)).show(); o = set(g['cheat']) | set(g['silent'])
        if not (o <= set(BAD) and all(set(p) & set(BAD) for p in g['pairs'] + K.shown) and (o or g['pairs'] or not must) and not g['open']
                and (forged is None or w[0] != 'forge' or forged in g['cheat'] and sum(i == forged and j not in BAD for i, j in K.shown) < 2)): bad.append((w, g))
    K.t = keep; say(name, not bad, '%s %s' % ({k: v for k, v in first.items() if v}, bad or ''))
def xor(m, *off): b = bytearray(m); [b.__setitem__(o, b[o] ^ 1) for o in off]; return bytes(b)
def flip(*l):
    def t(r, m, rep):
        for n, who, off in l:
            if r == n and rep is None: m[who] = xor(m[who], off) if isinstance(off, int) else off
    return t
if part('table'):
    for w in WAYS[1:3] + WAYS[4:6]: g = K.rows(liar(*w)).show(); say('table: %s' % w, set(g['cheat'] + g['silent']) <= set(BAD) and g['open'] == (w[0] != 'junk'), str(g))
    for good in ((), (0,), (0, 2), (0, 2, 3)):      # the notes of 1 on its row are valid at these and at 4 only
        def lie(m, x, y):
            if m == 1 and x[65] == 0: return y[:384] + b''.join(y[384 + 32 * k:416 + 32 * k] if l in good + (4,) else bytes(32) for k, l in enumerate(l for l in S if l != 1))
            return y
        g = K.rows(lie).show(); kept = [j for j in S if K.keeps(j)]; say('table: notes valid at %s' % (good,), g['cheat'] == [1] if len(good) < 3 else not g['cheat'] and kept == S, '%s kept %s' % (g, kept))
g = K.rows().show(); t0 = K.t.raw; say('table: all rows, all keep', not any(g.values()) and all(K.keeps(j) for j in S), '%d waves' % K.waves)
tb = K.put[0][:64 + 64 * N * (N - 1)]; lie = tb[:64] + W.rnd(len(tb) - 64)
say('table: f + 1 equal values', K.merge([tb, lie, tb, None, lie, None, None]) == 0 and K.merge([tb, lie, tb, None, lie, tb, None]) == 21 and K.t.raw[:-1] == t0[:-1])
def go(t, w=6): e = W.batch(1, fp, S, 2, w, t); W.at = e[0] if isinstance(e, tuple) else 0; W.r.l.coord_free(W.h); return W.found
def aside(m, who, x): m = list(m); m[who] = x; F = Findings(); W.r.round(W.h, m); W.r._go(lambda p, q: W.r.l.coord_failed(W.h, p, q, C.byref(F)), m); return F
if part('batch'):
    def trials(r, m, rep):      # on copies of the messages; the run goes on
        if rep is not None or r in (1, 50): return
        g = 6 if r > 18 else 7; tags = r - 1 in (3, 11, 17, 18, 19)
        for j in (0, 5, 6): F = aside(m, 1, bytes([j])); ok = tags and (j < 6 or r < 20); heard('round %d: a false complaint on %d' % (r, j), F, forged=1); say('round %d: form of a complaint on %d' % (r, j), F.nk == ok and F.nc != ok)      # heard first: for split.py it is then in one case with the reply that is held
        heard('round %d: silence' % r, aside(m, 1, b'')); heard('round %d: a cut message' % r, aside(m, 4, m[4][:-1]), forged=4)
        if r in (3, 8, 18, 19, 20):
            heard('round %d: false view tags' % r, aside(m, 1, xor(m[1], 0, 64 * g - 65))); heard('round %d: a shut seal' % r, aside(m, 4, xor(m[4], 64 * g - 1)), forged=4)
            heard('round %d: false tags in a cut message' % r, aside(m, 1, xor(m[1], 0, 64)[:-40]))
    F = go(lambda r, m, rep: (trials(r, m, rep), flip((20, 4, -1), (50, 1, b'\2'))(r, m, rep))); say('round 20: claims', W.at == 50 and F.nk == 2); heard('a false echo tag in round 20, and a false complaint', F, forged=1)
    heard('a false hash of a run key', go(flip((2, 1, -1))), forged=1); heard('a false echo tag in round 3', go(flip((3, 1, -1), (3, 4, -33))))
    BAD = (1, 6); heard('a helper: hash and seal of its last message', go(flip((18, 6, 384), (18, 6, 768))), forged=6); BAD = (1, 4)
if part('replay'):
    for n in range(int(os.environ.get('FROM', 2)), 18, int(os.environ.get('STEP', 5))): heard('a false value in round %d' % n, go(flip((n, 1, 0 if n == 2 else h + (512 if n == 4 else 460800 if n == 3 else 0)))), forged=1)
    for name, o in (('a false key in', -1), ('a false tag on', 0), ('a shut', 128 * (N - 1)), ('a false hash and a shut', None), ('one byte for the', b'\0'), ('no', b'')):
        heard(name + ' disclosure', go(flip((4, 1, h + 512), *([(99, 1, o)] if o is not None else [(99, 1, 384), (99, 1, 768)]))))
    heard('a false seed in the audit', go(flip((4, 1, h)))); heard('false shares of load', go(flip((19, 1, h + 5), (19, 4, h + 5)), 7))
    heard('six holders: two false shares in one cell, one more in a later one', go(flip((19, 1, 384), (19, 4, 389), (19, 4, 20000))), forged=4)
if part('cells'):
    def cells(r, m, rep):
        for o in (0, 17271, 17280, 213870, 213879, 213882, 213885) if (r, rep) == (19, None) else (): g = aside(m, 4, xor(m[4], h + o)).show(); say('load: a false share at byte %d names' % o, g['cheat'] == [4], str(g))
        for n, x in ((4, 'a false seed'), (20, 'a false symbol')):
            if (r, rep) == (n, None): g = aside(m, 4, xor(m[4], h)).show(); say('round %d: %s names at once' % (n, x), g['cheat'] == [4], str(g))
    go(cells, 7)
if part('gaps'):
    S = [0, 1, 3, 4, 5, 6]; e = W.batch(1, fp, S, 1, 6, flip((4, 3, 896))); heard('kappa 1, a set with a gap: a false value in round 4', W.found, forged=4)
    for name, t in (('complaint', (4, 3, b'\5')), ('echo tag', (3, 3, -1)), ('view tag', (3, 3, 191)), ('hash', (2, 3, -1))):
        W.batch(1, fp, S, 1, 6, flip(t)); S, G = list(range(N)), S; heard('kappa 1, a set with a gap: a false ' + name, W.found, forged=4 if name in ('complaint', 'hash') else None); S = G
    S = list(range(N))
if part('phase'):
    B0 = W.batch(1, fp, S, 2, 7); B = None; sl = lambda j, i: i - (i > j); val = lambda u: 9 * (u // 2) + 5 * (u % 2); L = 590      # part 0 has 131 values
    def on(step, fn, who=BAD):
        def t(wv, c, a):
            for j in who:
                if a and a[j] is not None and (c[j][0] if c[j][0] != 'phase' else c[j][1][1]) == step: a[j] = fn(j, a[j])
        return t
    both = lambda *l: lambda *a: [t(*a) for t in l]
    terms = lambda j, a: xor(a, *[val(1 + 10 * sl(j, i)) for i in (0, 2)]); none = on('begin', lambda j, a: None, (4,))
    cases = [('no fault', None, 0), ('two silent', on('begin', lambda j, a: None), 0), ('false view tags', on('begin', lambda j, a: xor(a, j, 370 + j)), 1),
        ('a view tag of zeros', on('begin', lambda j, a: bytes(64) + a[64:]), 1), ('shut encrypted responses', on('begin', lambda j, a: xor(a, 447)), 1),
        ('shut encrypted responses, and a denial of a true tag', both(on('begin', lambda j, a: xor(a, 447)), on(0, lambda j, a: xor(a, 0))), 1),
        ('a false sum', both(none, on(0, lambda j, a: xor(a, 79))), 1), ('a denial of true tags', both(none, on(0, lambda j, a: bytes(16))), 1),
        ('false seeds', on('begin', lambda j, a: xor(a, 448)), 1), ('false echo tags', both(on('begin', lambda j, a: xor(a, 493, -1)), on(1, lambda j, a: xor(a, -1))), 0),
        ('empty answers to reply 1', on(1, lambda j, a: b''), 1), ('empty answers to reply 2', on(2, lambda j, a: b''), 1), ('false v', on(1, lambda j, a: xor(a, 0)), 1),
        ('cut messages', on(1, lambda j, a: a[:-1]), 1), ('false x', on(2, lambda j, a: xor(a, 0)), 1), ('false terms', on(2, terms), 3),
        ('false terms, one silent', both(none, on(2, terms)), 1), ('false own points', on(2, lambda j, a: xor(a, val(61), val(71), val(81))), 1),
        ('false rests and tickets on true terms', both(on(2, lambda j, a: xor(a, val(61), val(71), val(81))), on(3, lambda j, a: W.rnd(len(a)))), 1),
        ('false heads', on(2, lambda j, a: a[:L] + bytes(x ^ 1 for x in a[L:])), 1), ('heads false in the last byte', on(2, lambda j, a: xor(a, L + 63, 2 * L + 127)), 0),
        ('false contents', both(on(2, lambda j, a: a[:2 * L + 163] + bytes(x ^ (k % 999 == 0) for k, x in enumerate(a[2 * L + 163:]))), on('free', lambda j, a: xor(a, 99))), 0),
        ('silence after message 2', on(2, lambda j, a: None), 0)]
    for rep in range(int(os.environ.get('REP', 2))):
        for name, t, must in cases:
            if B is None or len(B['left']) < 2 or not B['ph']: B = None; B = dict(B0, procs=[p.copy() for p in B0['procs']], left=list(range(32)), ph=list(B0['ph']), has={})
            B['left'] = [x for x in B['left'] if x < 32]; M = b'\0\0' + W.rnd(8); s = W.sign(B, M, 2, tamper=t)
            say(name + ': the phase ends', s is not None and all(verify(B['pk'], M, x) for x in s), 'challenge %d, %d waves' % (W.chal, W.waves))
            heard(name, W.found, must and W.chal < 6 // must, 1 if any(c[0] == 1 for c in W.found.show()['claims']) else None)
    late = on('begin', lambda j, a: None, (5, 6))      # two honest parties are late as well: a reply lacks 2f valid tags
    W.sign(B, M, 2, tamper=both(late, on('begin', lambda j, a: xor(a, 493)))); F = W.found; F.ns = 0; say('false echo tags beside late parties: claims', F.nk > 0); heard('false echo tags beside late parties', F)
    B = B0 = None
if part('framing'):      # on a coordinator with planted lines, PLANTS=8 repeats the plays with each planted line, which must name an honest party
    import hand
    B0 = W.batch(1, fp, S, 2, 7); HB = hand.Batch(W, 1, fp, B0); M = b'\0\0framing'; other = W.rnd(64); shift = lambda j: j * (j - 2)      # 0 at parties 0 and 2
    def phase(p, fn, late=()):
        def t(wv, c, a):
            for j in BAD:
                if a and a[j]: a[j] = fn(j, c[j][0] if c[j][0] != 'phase' else c[j][1][1], c[j][1], a[j])
        W.sign(dict(B0, procs=[hand.lite(x) for x in B0['procs']], left=[2 * p, 2 * p + 1], ph=[p], has={}), M, 2, silent=late, tamper=t); return W.found
    def tag(j, k, x, a): return K.hash(81, other + K.hash(67, HB.th + b'\3' + x[32:] + x[:32] + M) + b'\1\0\2', 64) + a[64:] if (j, k) == (1, 'begin') else a
    def vee(j, k, x, a): v = hand.dec(a, 2); return hand.enc([(v[0] + shift(j)) % hand.P, v[1]]) + a[9:] if k == 1 else a
    def encresp(j, p, g, c):
        s = hand.H(254 - g, HB.K(j, p, g // 2, 1 - g % 2 * 2), 128); z = (int.from_bytes(hand.xor(c[64:67], s[64:]), 'little') + shift(j)) % hand.Q
        return c[:64] + hand.xor(z.to_bytes(3, 'little'), s[64:]) + c[67:]
    def zed(j, k, x, a):
        if k != 2: return encresp(j, x[0], x[1], a) if k == 'free' else a
        o, b = 1244, a[:1244]
        for g in range(4): n = 5440 if x[2] >> g & 1 else 64; b += encresp(j, x[0], g, a[o:o + n]) if n > 64 else a[o:o + n]; o += n
        return b
    def plays():
        T, E, deny, forge = phase(0, tag), phase(1, lambda j, k, x, a: b'' if (j, k) == (1, 1) else a), liar('deny'), liar('forge')
        hear = lambda F, lie: K.judge(Findings.from_buffer_copy(F), lie=lie).show()
        yield 'a tag and a show under another key', T.nk == 1, hear(T, lambda m, x, y: other if (m, x[65]) == (1, 3) else y)
        for e in (None, b''):
            yield 'honest parties late at show', E.nk > 0, hear(E, lambda m, x, y: e if x[65] == 3 and m in (0, 4) else forge(m, x, y))
            yield 'the accuser late', True, hear(T, lambda m, x, y: e if (m, x[65]) == (0, 1) else deny(m, x, y))
            yield 'a witness late beside f zeros', True, hear(T, lambda m, x, y: e if (m, x[65]) == (5, 2) else deny(m, x, y))
        yield 'v moved along a polynomial, two late', True, phase(2, vee, (5, 6)).show()
        for p in range(3, 7): yield 'z moved along a polynomial, two late', True, phase(p, zed, (5, 6)).show()
    def load(r, m, rep):      # five holders; the run goes on
        if r != 19 or rep is not None: return
        m = list(m)
        for j in BAD:
            s = bytes(64)
            for i in range(5):
                if i != j: s = hand.xor(s, m[i][64 * (j - (j > i)):][:64])
            s = hand.cs(82, s + bytes(W.procs[j].store[0][9280:9344]) + bytes([j, 0]), 73)[64:]; m[j] = m[j][:320] + hand.xor(vee(j, 1, 0, hand.xor(m[j][320:329], s)), s) + m[j][329:]
        g = aside(m, 1, m[1]).show(); say('a share of load moved along a polynomial', not g['cheat'] and g['open'] == 1, str(g))
        if os.environ.get('PLANTS'): os.environ['PLANT'] = '8'; g = aside(m, 1, m[1]).show(); say('planted line 8 is seen', g['cheat'] == [3], str(g)); os.environ['PLANT'] = '0'
    go(load, 5)
    for name, ok, g in plays(): say(name, ok and set(g['cheat']) <= set(BAD) and not g['open'], str(g))
    for k in range(1, int(os.environ.get('PLANTS', 0))):
        os.environ['PLANT'] = str(k); hit = {name for name, ok, g in plays() if set(g['cheat']) - set(BAD) or g['open'] == 2}; say('planted line %d is seen' % k, hit, str(hit))
    os.environ['PLANT'] = '0'; B0 = HB = None
if part('glue'):      # cases for the coordinator with planted lines
    say('f + 1 tables leave the table open, 2f + 1 fill it', [K.merge([tb] * n + [None] * (N - n)) and K.t.raw[-1] for n in (f + 1, 2 * f, 2 * f + 1)] == [0, 0, 1]); B0 = W.batch(1, fp, S, 2, 7)
    def ph(p, fn, who, **k):
        def t(wv, c, a):
            for j in who:
                if a and a[j]: a[j] = (fn[j] if isinstance(fn, dict) else fn)(c[j][0] if c[j][0] != 'phase' else c[j][1][1], a[j])
        W.sig = W.sign(dict(B0, procs=[x.copy() for x in B0['procs']], left=[3 * p, 3 * p + 1, 3 * p + 2], ph=[p], has={}), b'\0\0' + W.rnd(8), 3, tamper=t, **k); return W.found
    g = next(g for p in (0, 5, 6, 7) for g in [ph(p, 0, (), skip=(6,), silent=(4,)).show()] if W.chal < 4); say('one not called, one silent', g['silent'] == [4] and not g['cheat'], str(g))
    g = ph(1, 0, (), slow={0: 1, 5: 2}).show(); say('slow holders are not late', not g['silent'] and W.chal >= 0, str(g))
    g = ph(2, lambda k, a: a[:-1] if k == 'begin' else a, (1, 2, 3)).show(); say('f + 1 names are cancelled', g['open'] == 2 and not g['cheat'], str(g))
    F = ph(3, lambda k, a: b'' if k == 1 else a, (0,)); F.ns = 0
    g = [K.judge(Findings.from_buffer_copy(F), out=o).show()['silent'] for o in ((1, 4), (1, 4, 5))]; say('2f echo claims that are not made leave out, 2f - 1 do not', F.nk == 6 and g == [[0], []], str(g))
    keep, K.t = K.t, C.create_string_buffer(t0, len(t0)); K.t[6] = K.t[132] = 0; K.t[len(t0) - 1] = 1; g = K.judge(F, (5,), lambda m, x, y: xor(y, 192) if (m, x[65]) == (1, 0) else y).show(); K.t = keep
    say('claims on parties that unequal rows leave out are not owed', g['silent'] == [1, 4], str(g))
    F = ph(4, lambda k, a: xor(a, 0) if k == 'begin' else a, (1,)); keep, K.t = K.t, table(); g = K.judge(F, lie=lambda m, x, y: None if (m, x[65]) == (1, 0) else y).show(); K.t = keep
    say('the row of the accused is missing', F.nk == 1 and g['silent'] == [1], str(g))
    seen = []; g = K.judge(ph(4, lambda k, a: xor(a, 0) if k == 'begin' else a, (1,)), lie=lambda m, x, y: seen.append((m, x[65])) or (None if (m, x[65]) == (1, 2) else y)).show()
    say('an accused that is silent as a witness is not asked for its key', (1, 2) in seen and (1, 3) not in seen and g['silent'] == [1], str(g))
    F = ph(8, {1: lambda k, a: b'' if k == 1 else a, 4: lambda k, a: xor(a, 128) if k == 'begin' else a}, BAD); forge = liar('forge')      # claims of 1 on all, and of 2 on 4
    g = K.judge(F, lie=lambda m, x, y: {(1, 2): b'xyz', (0, 3): None}.get((m, x[65]), forge(m, x, y))).show()
    say('an accuser that is named as a witness: the accused of its claim is not left out', (1, 0) in K.shown and g['cheat'] == [1] and g['silent'] == [4], str(g))
    def bare(b):      # one byte for message 1; overlap 0 fits no committee, so the record does not open
        tk = task(53, 32, 2, N, 1, 1, S, fp[:64], fp[64:2656], fp[2656:8800]); W.h = W.r.l.coord_new(4, f, f, 32, 2, N, 0, bytes(S), tk, len(tk), fp[64:2656], bytes(128))
        W.r.l.coord_quorum(W.h, 5, b, N); W.r.l.coord_keep(W.h, 0); g = aside([bytes(64)] * N, 1, b'\0').show(); W.r.l.coord_free(W.h); return g['cheat'], g['open']
    g = bare(3), bare(0); say('a false form names with the record, and not without it', g == (([1], 0), ([], 1)), str(g))
    say('a later item signs', any(ph(p, 0, ()) and W.sig and W.chal > 1 for p in list(range(10)) * 3))
if part('gaplist'): W.batch(1, fp, [0, 1, 3, 4, 5, 6], 1, 6, flip((19, 3, 389))); say('a gap: a false share of load', W.found.show()['cheat'] == [4], str(W.found.show()))
if part('pairs'):
    W.pairs = True
    for name, t, want in (('echo tag', (3, 1, -1), [(1, 5)]), ('view tag', (3, 1, 0), [(0, 1)]), ('hash', (2, 1, -1), [(1, 6)]), ('complaint', (4, 1, b'\2'), [(1, 2)])):
        F = go(flip(t)); W.r.l.findings_pairs(C.byref(F)); g = F.show(); say('without disputes: a false ' + name, g['pairs'] == want and not g['cheat'] and not g['silent'], str(g))
    W.pairs = False
if part('sets'):
    def sets(*l):
        c, b, o = Chooser(7, 5, 2), C.create_string_buffer(128), []
        for ch, si, pa in l:
            F = Findings(len(ch), len(pa), len(si)); F.cheat[:len(ch)] = ch; F.silent[:len(si)] = si; F.pair[:2 * len(pa)] = sum(pa, ()); W.r.l.note(C.byref(c), C.byref(F), 1)
            n = W.r.l.choose(C.byref(c), 7, b); o.append(sorted(set(S) - set(b.raw[:n])))
        return o
    for name, l, want in (('named and left out stay out; the oldest returns', [([1], [], []), ([], [2], []), ([], [4], []), ([], [], [])], [[1], [1, 2], [1, 4], [1]]),
            ('more than room late', [([], [0, 2, 3], [])], [[]]), ('first offenders return first', [([], [4], []), ([], [], []), ([], [4], []), ([], [0], []), ([], [1], [])], [[4], [], [4], [0, 4], [1, 4]]),
            ('f + 1 names are cancelled', [([1, 4], [], []), ([0], [], [])], [[1, 4], []]), ('f + 1 pairs name', [([], [], [(0, 1), (2, 1)]), ([], [], [(1, 3)]), ([], [], [])], [[1]] * 3),
            ('another cover', [([], [], [(0, 1), (0, 4)]), ([], [], [])], [[0], [1, 4]]),
            ('the list of late parties keeps the turn of covers', [([], [], [(0, 1), (0, 4)]), ([], [1], []), ([], [], [])], [[0], [0, 1], [1, 4]])): o = sets(*l); say('sets: ' + name, o == want, str(o))
    c = Chooser(7, 5, 2, 2); c.disp[:4] = (1, 0, 2, 4); t = table(); t[1] = 1; W.r.l.strike(C.byref(c), t); say('sets: an entry strikes a pair', c.nd == 1 and c.disp[:2] == [2, 4])
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
