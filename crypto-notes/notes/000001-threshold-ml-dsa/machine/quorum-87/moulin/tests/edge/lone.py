"""lone.py f m kappa w pos fill OUT.. [py]: one place of a batch of any size, on stores of the least size. The replies are made here with its pair keys, so that all tests pass; the values in them
are random (fill 0), the largest (1) or zero (2). All builds, and ref/moulin.py, must send equal messages up to the end."""
import sys, os, random, time
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + '/..', H + '/../../ref']
from world import CBack; from moulin import *
f, m, kap, w, pos, fill = map(int, sys.argv[1:7]); R = random.Random(str(sys.argv[1:7])); g = np.random.default_rng(R.randrange(2**32))
val = lambda n: tuple(g.integers(0, p, k) if fill == 0 else np.full(k, (p - 1) * (fill == 1), I64) for k, p in zip(n, (P, Q)))
S = sorted(R.sample(range(128), m)); me = S[pos]; key = {j: R.randbytes(64) for j in range(128)}; name, pk, t, hd = R.randbytes(64), R.randbytes(2592), val((0, 2048))[1], (5, f + 1, f, 128, f + 1)
T = Task(2, 32, kap, w, S, hd, None, name, pk[:32], t); ps = [Proc() if x == 'py' else CBack(x, inplace=True).proc() for x in sys.argv[7:]]; took = [0] * len(ps)
def each(what, fn):
    o = []
    for k, p in enumerate(ps): a = time.thread_time(); o.append(tuple(fn(p))); took[k] += time.thread_time() - a
    if any(x != o[0] for x in o): sys.exit('BAD %s: lengths %s' % (what, [len(x[0]) for x in o]))
    return o[0][0]
args = name + bytes([32, kap, w, m] + S), R.randbytes(1568) + name + pk + encQ(t) + head(hd) + bytes([me]), R.randbytes(1632) + body(val((3968, 1792))) + b''.join(key.values()), R.randbytes(72)
nonce = each('start', lambda p: p.start('batch', *args)); ns, lst = b''.join(nonce if j == me else R.randbytes(64) for j in S), C(84, b'', b'') * m
msg = each(2, lambda p: p.call('first', ns + lst)); th = C(65, b'', C(64, b'', T.bytes + ns) + ns + lst); most = [len(msg), 0]
def ratio(j, at, p): return math.prod((pt(j) - x) * pow(pt(me) - x, -1, p) for x in at) % p
for r in range(2, 21):
    F = T.form(r); sm = xors([C(81, key[j], th + bytes([j, me, 0]), VT) for j in F.G if j != me]) if r > 2 else b''; e, own = {}, None
    if r > 2:
        c = msg[(VT + 64 * (me in F.last)) * (len(F.G) - 1):]; c = xor(c, C(82, sm, th + bytes([me, 0]), len(c)))
        if not msg or any(c[:VT]): sys.exit('BAD: no message in round %d' % r)
        if me in F.last: break
        own = F.read_text(Reader(c[VT + 64 * F.seeds.get(me, 0):]), me)['entry']
    if F.kind == 'list': v = own if me in F.src else tuple(g.integers(1 << 20, p, k) for k, p in zip(F.entry[S[0]], (P, Q))); e = dict.fromkeys(F.src, v)
    if r == 17:
        a, b = (own[0][36:], own[1]) if me in T.W else (np.zeros(48, I64), np.zeros(32, I64))
        e = {j: vec(cat(mul(own[0][:36], ratio(j, T.sl, P)), *[mul(a, ratio(j, [0], P))] * (j in T.W)), mul(b, ratio(j, [0], Q), Q) if j in T.W else Z0) for j in S}
    if r == 20: e = dict.fromkeys(T.W, own)
    sy = dict.fromkeys(F.tags_from(me), symbols(own, me, f)) if r == 19 else {}
    word = None if F.word[0] == 0 else R.randbytes(64) if F.word[0] == 1 else (2, val((0, F.word[1]))[1]) if F.word[0] == 2 else (3, cat(np.ones(2 * T.G * kap, I64), val((246 * T.G * kap, 0))[0]))
    Cm = encV(val(F.nsum())) + encE(e) + encW(word)
    V = bytes(4) + encE(sy) + encV(val((F.gS.get(me, 0), 0))) + encV(val(F.gW.get(me, (0, 0)))) + encT({j: C(74, key[j], th + bytes([j, me]) + F.name + encV(sy.get(j) or e.get(j, NONE)), ET) for j in F.tags_from(me)})
    lst = b''.join(C(85, b'', bytes([len(sm)]) + sm + V) if j == me else R.randbytes(64) for j in F.list); rep = Cm + V + sm + lst; th = C(66, b'', th + Cm + b'\1' + lst)
    msg = each(r + 1, lambda p: p.call('step', rep)); most = [max(most[0], len(msg)), max(most[1], len(rep))]
if r == 20 and not each('begin', lambda p: p.call('begin', request(T.W, T.W, [0, 1, 31, 1047]), b'x')): sys.exit('BAD: not ready')
print(*sys.argv[1:7], 'equal up to round', r, 'M2', T.M2, 'longest message, reply', most, 'stores', [len(x) for x in ps[0].store], 'seconds', [round(x, 1) for x in took])
