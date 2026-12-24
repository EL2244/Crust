"""stale.py OUT: starts on stores that are not all zeros, and later calls on other arrays (outside the games; rule D4); printed C or binary."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'stale'); res = []; q = 8380417
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
run, blank, used = CProc._c, CProc.start, {}
def c(s, e, *a): r = run(s, e, *a); s.__dict__.setdefault('calls', []).append((e, a, r)); return r
def start(s, e, *a):
    if getattr(s, 'who', None) not in used: return blank(s, e, *a)
    s.store = [np.append(x, np.zeros(n - x.size, np.uint8)) if x.size < n else x for x, n in zip(used[s.who], s.B.sizes(e, *a[:2]))]; return s._c(e, *a)
CProc._c, CProc.start = c, start
task = (32 if World.sign.__defaults__[0] == 3 else 16, [0, 1, 2, 3, 4], 2, 3); cut = []
W.committee(1, 3, 1, 5); fp = W.keygen(1); lives = W.procs[:1]; W.committee(2, 3, 1, 5); W.reshare(1, 2, fp, [0, 1, 2]); lives += W.procs[2:4]
W.log = lambda n, P, m: n == 8 and cut.extend(P[1].copy().store); B = W.batch(1, fp, *task); W.log = None; old = W.procs
l, tau, lam, bits, codes = {1312: (4, 39, 32, 18, 9600), 1952: (5, 49, 48, 20, 13312), 2592: (7, 60, 64, 20, 17408)}[len(B['pk'])]
begin = lambda P, a, p: [len(W.call(x, 'begin', struct.pack('<HH', a, 1024 + p), b'\0\0m')) > 0 for x in P]
copy = lambda B: dict(B, procs=[x.copy() for x in B['procs']], left=list(B['left']), ph=list(B['ph']))
say('on stores of zeros an item that has not come back is refused', not any(x for a in range(32, 1024) for x in begin(B['procs'], a, 0)))
x = B['procs'][0].copy(); x.store = [x.store[0][:1], x.store[1][:1]]; say('control: later calls test no length, a store cut to one byte is read past its end', begin([x], 0, 0)[0])
x = B['procs'][0].copy(); e, a, _ = old[0].calls[0]; say('control: a refused start leaves the earlier process alive', not x._c(e, b'', *a[1:])[0] and begin([x], 0, 0)[0])
x = B['procs'][0].copy(); x.store[1][:] = 0; say('a ready public part beside a wiped secret part ends', not begin([x], 0, 0)[0] and x.store[0][0] == 6)
while B['ph'] and min(B['left']) < 32: W.sign(B, b'\0\0m')
back = B['left']
def same(P, part):
    """the calls of P again, on random bytes in one part (but zeros in the table of items)"""
    x = P.copy(); x.store[1 - part][:] = 0; x.store[part][:] = np.random.default_rng(1).integers(0, 256, x.store[part].size, np.uint8); x.store[0][codes:codes + 1056] = 0
    return all(run(x, e, *a) == r for e, a, r in P.calls)
for P in lives: say(P.calls[0][0] + ': equal replies on random bytes in either part', same(P, 0) and same(P, 1), '%d calls' % len(P.calls))
say('batch: equal replies on random bytes in the public part outside the table of items', same(old[0], 0) and same(old[4], 0))
cut[0][:] = 0; used[1, 1] = cut; W.judge = True; e = W.batch(1, fp, *task[:3], 4); W.judge = False
say('control: on the secret part of another batch (three signers, dropped in round 8) an honest party is named as a cheater', isinstance(e, tuple) and W.found.show()['cheat'] == [1], 'round %s' % (e[0] if isinstance(e, tuple) else '-'))
for P in old: P.store[0][:8192] = 0; P.store[1][:] = 0; used[P.who] = P.store
say('control: a key generation passes on the used public parts (first 8,192 bytes and secret parts wiped)', isinstance(W.keygen(1), bytes))
B = W.batch(1, fp, *task); say('control: so does a batch after it', isinstance(B, dict)); used.clear()
P = copy(B)['procs']; say('control: it takes an item left by the first batch with the fresh one', all(begin(P, back[0] % 32, 0) + begin(P, back[0], 1)), '%d and %d' % (back[0] % 32, back[0]))
D = copy(B); D['procs'][0].store[0][codes + 32:codes + 1024] = 0; D['left'] = back[:1]; say('one signer without the old items stops the phase in round 1', W.sign(D, b'\0\0m', 1) is None and W.rounds == 1)
sh = [np.frombuffer(next(y for x, y in W.files[1, i] if x[:64] == fp[:64])[-8192 - 768 * l:-8192], np.uint8).reshape(l, 256, 3).astype(np.int64) @ [1, 256, 65536] for i in (0, 1)]
s1 = (2 * sh[0] - sh[1] + 9) % q - 9
def y(sig):
    """z - c s_1"""
    h, c, k = hashlib.shake_256(sig[:lam]).digest(272), np.zeros(256, np.int64), 8; x = int.from_bytes(sig[lam:lam + 32 * bits * l], 'little')
    for i in range(256 - tau, 256):
        while h[k] > i: k += 1
        c[i] = c[h[k]]; c[h[k]] = 1 - 2 * (int.from_bytes(h[:8], 'little') >> i + tau - 256 & 1); k += 1
    cs = [np.append(np.convolve(c, s), 0) for s in s1]
    return np.array([(1 << bits - 1) - (x >> bits * n & (1 << bits) - 1) for n in range(256 * l)]) - np.concatenate([v[:256] - v[256:] for v in cs])
def twice(D, a):
    """a phase on the old item a inside a phase on the fresh item of the same nonce"""
    got = []
    def t(r, m, rep):
        if rep and r == 3: D['left'] = [a]; got.extend(W.sign(D, b'\0\0two', 1))
    D['left'] = [a % 32]; s = W.sign(D, b'\0\0one', 1, t)
    return s and got and verify(D['pk'], b'\0\0one', s[0]) and verify(D['pk'], b'\0\0two', got[0]) and abs(y(s[0]) - y(got[0])).max() <= 2
D = copy(B); got = [bool(twice(D, a)) for a in back if len(D['ph']) > 1]
say('control: two valid signatures on one nonce (equal z - c s_1 up to the public shifts, which gives s_1)', any(got), '%d of %d tries' % (sum(got), len(got)))
def erased(D, a): D['left'] = [a % 32]; W.sign(D, b'\0\0one', 1); D['left'] = [a]; return W.sign(D, b'\0\0two', 1) == [] and W.rounds == 3 and W.pos == 0
D = copy(B); got = [erased(D, a) for a in back if len(D['ph']) > 1]; say('control: encrypted responses open on a nonce that was erased to zeros', any(got), '%d of %d tries' % (sum(got), len(got)))
print('%d of %d as expected' % (sum(res), len(res))); sys.exit(not all(res))
