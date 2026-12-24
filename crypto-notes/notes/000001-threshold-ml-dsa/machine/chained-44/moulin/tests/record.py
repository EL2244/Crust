"""record.py OUT FILE T f N K kap w: a key generation, a batch, online attempts and a resharing; keeps the calls of party 0 and all that the coordinator was given."""
import sys, os, pickle, shutil, threading
from concurrent.futures import ThreadPoolExecutor
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out, dst = sys.argv[1:3]; T, f, N, K, kap, w = map(int, sys.argv[3:9]); calls, coord, part = [], [], ['make']
B = CBack(out, inplace=True); loc = threading.local(); threading.stack_size(64 << 20); pool = ThreadPoolExecutor(int(os.environ.get('THREADS', 2)))
def lib():
    if not hasattr(loc, 'L'): n = 'lib-%d.so' % threading.get_ident(); shutil.copy(out + '/lib.so', out + '/' + n); loc.L = Lib(out, n); os.remove(out + '/' + n)
    return loc.L
def _c(s, e, *a):
    L = lib(); r = L.entry(B.name(e), s.store, *a, inplace=True); s.time += L.time; s.last = L.time
    if getattr(s, 'who', None) in ((1, 0), (2, 0)): calls.append((part[0], s.who, e, [x.size for x in s.store]) + a + r)
    return r
CProc._c = _c
class W2(World):
    def run(s, h, procs, msgs, tamper=None):
        s.up = [len(m) for m in msgs]; rounds = []
        for n in range(1, s.r.l.coord_rounds(h) + 1):
            rounds.append(msgs); c, rep, bl = s.r.round(h, msgs)
            if c: del calls[mark[0]:]; return n, c, bl
            msgs = list(pool.map(lambda a: s.call(a[0], 'first' if n == 1 else 'step', a[1]) if a[1] is not None else None, zip(procs, rep)))
            for j, m in enumerate(msgs): s.up[j] += len(m or b'')
        coord.append((part[0], new[0], rounds)); sent[part[0]] = max(s.up)
R = Coord(out + '/coord.so'); new, mark, sent = [None], [0], {}; old = R.l.coord_new
class Wrap:
    def __getattr__(s, k): return (lambda *a: (new.__setitem__(0, a), old(*a))[1]) if k == 'coord_new' else getattr(real, k)
real = R.l; R.l = Wrap(); W = W2(B, R, seed=b'record'); W.committee(1, T, f, N); W.committee(2, T, f, N)
part[0] = 'keygen'; fp = W.keygen(1); part[0] = 'batch'; mark[0] = len(calls); b = W.batch(1, fp, K, list(range(N)), kap, w); part[0] = 'online'; n = ok = up = down = rounds = 0; ph = []
while b['left'] and b['ph']: m = []; s = W.sign(b, b'\0\0m%d' % n, tamper=lambda r, x, y: y is None and m.append(list(x))); ph.append((W.I, b'\0\0m%d' % n, m)); n += 1; down += W.pdown[0]; rounds += W.rounds; ok += sum(verify(b['pk'], b'\0\0m%d' % (n - 1), x) for x in s); up += W.pup[0]
part[0] = 'reshare'; W.reshare(1, 2, fp, list(range(T))); pickle.dump(dict(calls=calls, sent=sent, attempts=n, sigs=ok, up=up, down=down, rounds=rounds), open(dst, 'wb')); pickle.dump(dict(coord=coord, phases=ph), open(dst + '.coord', 'wb')); print(dst, sent, n, ok)
