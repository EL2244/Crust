"""record.py OUT FILE T f N b m kap: a key generation, a batch among the first m parties, its phases without a fault and, from the same ready
stores, with w - t holders silent or left out and min(w - t, f) false (parties 1, 2, ..) and a resharing; keeps the calls of party 0 and all that the coordinator was
given. STORES=DIR keeps the stores in files; SHORT=1 stops after eight phases without a fault."""
import sys, os, pickle, shutil, tempfile, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; from faults import *
out, dst = sys.argv[1:3]; T, f, N, b, m, kap = map(int, sys.argv[3:9]); calls, part, sums = [], ['make'], {}
B = CBack(out, inplace=True); loc = threading.local(); threading.stack_size(64 << 20); pool = ThreadPoolExecutor(int(os.environ.get('THREADS', 1))); rf = open(dst + '.coord', 'wb')
if os.environ.get('STORES'):
    def start(s, e, inp, msg, priv, coins): s.store = [np.memmap(tempfile.TemporaryFile(dir=os.environ['STORES']), np.uint8, 'w+', shape=z) if z > 1 << 22 else np.zeros(z, np.uint8) for z in B.sizes(e, inp, msg)]; return s._c(e, inp, msg, priv, coins)
    CProc.start = start
def lib():
    if not hasattr(loc, 'L'): n = 'lib-%d-%d.so' % (os.getpid(), threading.get_ident()); shutil.copy(out + '/lib.so', out + '/' + n); loc.L = Lib(out, n); os.remove(out + '/' + n)
    return loc.L
def _c(s, e, *a):
    L = lib(); r = L.entry(B.name(e), s.store, *a, inplace=True); who = getattr(s, 'who', None)
    if who in ((1, 0), (2, 0)): calls.append((part[0], who, e) + a + r)
    return r
CProc._c = _c
class W2(World):
    def run(s, h, procs, msgs, tamper=None):
        at = rf.tell(); pickle.dump(('new', part[0], last['coord_new'], (T, b, N)), rf); s.up = [len(x) for x in msgs]
        for n in range(1, s.r.l.coord_rounds(h) + 1):
            pickle.dump(('round', msgs), rf); c, rep, bl = s.r.round(h, msgs)
            if c: del calls[:]; rf.seek(at); rf.truncate(); return n, c, bl
            msgs = list(pool.map(lambda a: s.call(a[0], 'first' if n == 1 else 'step', a[1]) if a[1] is not None else None, zip(procs, rep)))
            s.up = [u + len(x or b'') for u, x in zip(s.up, msgs)]
        s.last = msgs
R = Coord(out + '/coord.so'); last = {}; real = R.l; wave = R.wave; seen = []
class Wrap:
    def __getattr__(s, k): return (lambda *a: (last.__setitem__(k, a), getattr(real, k)(*a))[1]) if k in ('coord_new', 'phase_new') else getattr(real, k)
R.l = Wrap(); R.wave = lambda h, w, ans, end=False: (seen.append((ans and list(ans), end)), wave(h, w, ans, end))[1]
W = W2(B, R, seed=b'record'); W.committee(1, T, f, N, b); W.committee(2, T, f, N, b)
part[0] = 'keygen'; fp = W.keygen(1); part[0] = 'batch'; Y = W.batch(1, fp, list(range(m)), kap); assert isinstance(Y, dict), Y
sums['batch'] = max(W.up); pickle.dump(('ready', T, b, W.last), rf); W.procs = W.last = None; a = m - Y['t']; ph = list(Y['ph'])
pages = lambda x: [k for k in range(0, x.size, 1 << 16) if x[k:k + (1 << 16)].any()]
kept = [[{k: np.array(x[k:k + (1 << 16)]) for k in pages(x)} for x in P.store] for P in Y['procs']]
for mode in ('clean',) + (('silent', 'left out') + KINDS if a and not os.environ.get('SHORT') else ()):
    for P, z in zip(Y['procs'], kept):
        for x, y in zip(P.store, z):
            for k in set(pages(x)) | set(y): x[k:k + (1 << 16)] = y.get(k, 0)
    Y.update(left=list(range(32)), ph=list(ph), has={}); part[0] = mode; calls.append((mode, (1, 0), 'ready')); bad = list(range(1, 1 + (min(a, f) if mode in KINDS else a * (mode != 'clean'))))
    n = ok = rounds = waves = named = 0; up, down = [0] * m, [0] * m
    def tamper(r, c, y):
        for j in bad:
            if y and y[j]: y[j] = lie(mode, c[j], y[j], m, f, len(W.I) // 2 - 1, j)
    while Y['left'] and Y['ph'] and (mode == 'clean' and not os.environ.get('SHORT') or n < 8):
        if mode != 'clean': Y['left'] = [x for x in Y['left'] if x < 32]
        del seen[:]; M = b'\0\0m%d' % n; s = W.sign(Y, M, silent=bad if mode == 'silent' else (), skip=bad if mode == 'left out' else (), tamper=tamper if mode in KINDS else None)
        pickle.dump(('phase', mode, last['phase_new'][1:], m, list(seen)), rf); F = W.found.show(); assert s is not None and set(F['cheat']) <= set(bad), (mode, F)
        n += 1; rounds += W.rounds; waves += W.waves; ok += sum(verify(Y['pk'], M, y) for y in s); named += len(F['cheat']); up = [u + v for u, v in zip(up, W.pup)]; down = [u + v for u, v in zip(down, W.pdown)]
    del up[1:1 + len(bad)], down[1:1 + len(bad)]
    sums[mode] = dict(bad=len(bad), phases=n, sigs=ok, rounds=rounds, waves=waves, named=named, most=max(up), mean=sum(up) // len(up), down=max(down)); print(mode, sums[mode], flush=True)
del Y, kept
part[0] = 'reshare'; assert isinstance(W.reshare(1, 2, fp, list(range(max(T, 2 * f + 1)))), bytes); rf.close()
pickle.dump(dict(calls=calls, sums=sums), open(dst, 'wb')); print(dst, 'done')
