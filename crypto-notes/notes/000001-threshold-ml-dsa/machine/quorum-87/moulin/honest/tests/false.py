"""false.py OUT T f N kap w SEED [ROUND..]: a batch in which places send well-formed false values under true seals. In each round, on clones of both coordinators, values are moved at one place, at f
places or at all: C replies as the port if Mixed.Test of Coordinator/BatchStmt.lean and the test on hashes 77 hold, else it refuses with the code of this test. In the listed rounds a false value stays in the run."""
import sys, os, random, collections
H0 = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H0, os.path.join(H0, '..', '..', 'tests')]
import coord_fn, world; from coord_fn import *; from num import emul, epows
out = sys.argv[1]; T, f, N, kap, w = map(int, sys.argv[2:7]); rnd = random.Random(sys.argv[7]); stay = list(map(int, sys.argv[8:])); X = world.Coord(out + '/coord.so'); real, tot = X.l, collections.Counter()
class Wrap:
    def __getattr__(s, k): return (lambda *a: (setattr(X, 'new', a), real.coord_new(*a))[1]) if k == 'coord_new' else getattr(real, k)
def root(y):
    if not y.all() or (r := vsqrt(y)) is None: raise ArithmeticError
    return r
X.l = Wrap(); coord_fn.lowRoot = root
def fit(G, d, e, a, b, p): v = [e(i)[a:b] for i in G]; return len(G) == d + 1 or (interp([pt(i) for i in G[:d + 1]], v[:d + 1], [pt(i) for i in G[d + 1:]], p) == v[d + 1:]).all()
val = lambda G, e, p=P, y=0: interp([pt(i) for i in G], [e(i) for i in G], [y], p)[0]
def test(rs, n, was):
    R = rs.R; eP, eQ = (lambda i: rs.last[i]['ent'][0]), (lambda i: rs.last[i]['ent'][1])
    if n == 11: return (rs.cs[9]['word'][1][:2 * R.task.G * kap] <= 1).all()
    if n == 12: return fit(R.D, f, eP, 0, 24, P) and fit(R.D, f, eQ, 0, 32, Q) and val(R.D, eP)[12:].any()
    if n in (14, 16): v = val(R.D, eP); return fit(R.D, f, eP, 0, 12, P) and (n == 14 or v[1:].any() or not 1 <= v[0] <= R.task.M2)
    if n == 17:
        a = np.array([val(R.places, lambda i: eP(i)[:36], y=sl(h)) for h in range(kap)]); v = val(R.S, eP); s = val(R.D, lambda i: rs.cs[10]['ents'](i)[0])[12:]
        return (fit(R.places, R.task.fb, eP, 0, 36, P) and fit(R.S, f, eP, 36, 84, P) and fit(R.S, f, eQ, 0, 32, Q)
                and ((vsum(emul(epows(s, kap)[1:], emul(a[:, :12], a[:, 12:24]))) + emul(v[36:48], v[48:60])) % P == v[60:72]).all())
    if n == 19: return fit(R.S, f, eP, 0, None, P) and fit(R.S, f, eQ, 0, None, Q)
    if n == 20: v = [val(R.S, lambda i: was[i]['ent'][k], p) for k, p in ((0, P), (1, Q))]; return all(body(syms(f, v, i)) == body(rs.last[i]['ent']) for i in R.S)
    return True
form = lambda R, n, i: runForm(R, n - 2, i) if n < 19 else postForm(R.S, post(R, n - 19), i)
def opened(rs, n, b, i):
    "the text of place i, and its place in the message"
    G = lambda i: peers(rs.R, i, n); k = 64 * len(G(i)) * Goes(rs.R, n, i); return (b[i], 0) if n == 2 else (inside(G, b, rs.th, 0, k, i), 64 * len(G(i)) + k + 64)
def move(rs, n, b, who, k, z, d):
    "adds d[u] to value u of the vector (k, z) at the places who"
    b = dict(b)
    for i in who:
        t, o = opened(rs, n, b, i); F = form(rs.R, n, i); m = read(F, t)['m']; v = [x.copy() for x in m[k]]; o += 64 * F['keys']; old = b''.join(body(m[x]) for x in ('sum', 'ent', 'tell', 'give'))
        for u, x in d.items(): v[z][u] = (v[z][u] + x) % (Q if z else P)
        new = b''.join(body(v if x == k else m[x]) for x in ('sum', 'ent', 'tell', 'give')); b[i] = b[i][:o] + xor(b[i][o:o + len(old)], xor(old, new)) + b[i][o + len(old):]
    return b
def both(h, rs, n, b):
    R = rs.R; was = rs.last; c, rep, _ = X.round(h, [b[i] for i in R.places]); h77 = lambda i, j: b[i][len(b[i]) - 192 * (N - 1 - j + (j > i)):][:192]
    try: mine = rs.coord(n, Dflt(b, b'')); want = -9 if n == 2 and any(h77(i, j) != h77(j, i) for i in b for j in range(i)) else 0 if test(rs, n, was) else -7 - (n > 18)
    except ArithmeticError: want = -6
    return c, rep, (c, n) == (-5, 4) or c == want and (c or all(y == mine.get(j) for j, y in enumerate(rep)))
def trials(rs, n, b):
    R = rs.R; G = [i for i in b if Speaks(R, n, i)]; flip = lambda x, o: x[:o] + bytes([x[o] ^ 1]) + x[o + 1:]
    for k in ('sum', 'ent', 'tell', 'give'):
        for z in (0, 1):
            L = {i: form(R, n, i)[k][z] for i in G if form(R, n, i)[k][z]}
            for name, m in (('one', 1), ('f', f), ('all', len(L)))[::1 + (f == 1)] if L else ():
                who = rnd.sample(sorted(L), m); yield (k, z, name), move(rs, n, b, who, k, z, {rnd.randrange(min(L[i] for i in who)): rnd.randrange(1, Q)})
    at0 = lambda G, k, u: int(val(G, lambda i: read(form(R, n, i), opened(rs, n, b, i)[0])['m'][k][0][u:u + 1])[0])
    if n == 2: o = len(b[0]) - 192 * (N - 1); c = {0: flip(b[0], o)}; yield 'one hash', {**b, **c}; yield 'both hashes', {**b, **c, 1: flip(b[1], len(b[1]) - 192 * (N - 1))}
    if n == 3: yield 'a zero', move(rs, n, b, G, 'give', 0, {5: -at0(G, 'give', 5)})
    if n == 11:
        for u, x in ((0, 2), (2 * R.task.G - 1, 2), (2 * R.task.G, 2), (3, 1 - at0(G, 'give', 3))): yield ('bit', u), move(rs, n, b, G, 'give', 0, {u: x - at0(G, 'give', u)})
    if n == 12:
        for a in (0, 12, 13): yield ('zero coin', a), move(rs, n, b, R.D, 'ent', 0, {u: -at0(R.D, 'ent', u) for u in range(a, min(a + 12, 24))})
    if n in (14, 16):
        for x in (0, 1, R.task.M2, R.task.M2 + 1): yield ('point', x), move(rs, n, b, R.D, 'ent', 0, {u: x * (u == 0) - at0(R.D, 'ent', u) for u in range(12)})
    if n == 17:
        for u in range(3, 84, 12): yield ('element', u), move(rs, n, b, G if u < 36 else R.S, 'ent', 0, {u: 1})
class W2(world.World):
    def run(s, h, procs, msgs, tamper=None):
        if X.new[0] != 4: return world.World.run(s, h, procs, msgs)
        a = X.new; rs = RS(Par('batch', 32, f, f, list(range(w)), list(range(w, N)), kap), a[8], a[10][:32], [a[11][:64], a[11][64:]])
        for n in range(1, 21):
            b = {i: y or b'' for i, y in enumerate(msgs)}; seen = []
            if any(len(b[i]) < 2 for i in b if Speaks(rs.R, n, i)): return n, 'a place has stopped'
            for name, x in trials(rs, n, b) if n > 1 else ():
                if not (p := os.fork()): c, _, ok = both(h, rs, n, x); os._exit(2 * -c + (not ok))
                e = os.waitstatus_to_exitcode(os.waitpid(p, 0)[1]); tot[-(e // 2)] += 1; tot['differ'] += e % 2 or e < 0; seen.append('%s: %d%s' % (name, -(e // 2), ' DIFFERENT' * (e % 2 or e < 0)))
                if n in stay and e == 0 and name[2:] == ('one',) and name[0] != 'tell': b = x; tot['stay'] += 1
            c, rep, ok = both(h, rs, n, b); tot['differ'] += not ok; tot['rounds'] += 1; print('round', n, c, 'DIFFERENT' * (not ok), seen, flush=True)
            if c: return n, c
            msgs = [s.call(p, 'first' if n == 1 else 'step', y) if y is not None else None for p, y in zip(procs, rep)]
        s.last = msgs
W = W2(world.CBack(out, inplace=True), X, seed=sys.argv[7].encode()); W.committee(1, T, f, N); e = W.batch(1, W.keygen(1), list(range(N)), kap, w)
print('ends', 'ready' if isinstance(e, dict) else e, dict(tot)); sys.exit(tot['differ'] > 0)
