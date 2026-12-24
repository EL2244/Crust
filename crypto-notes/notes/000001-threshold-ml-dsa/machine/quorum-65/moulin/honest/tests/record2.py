"""record2.py OUT FILE KAPPA W: sessions on uneven sets for tie.py: 2 of 7 (f = 1) moves to 3 of 9 (f = 2, b = W - 2) from the set 1, 3, 6; then a batch on 0, 2, 3, 4, 5, 6, 8
(KAPPA 1 or 2; W holders, 6 or 7), with lists of 1 to 3 nonces and holders that fall silent. With PY=1 the parties are ref/moulin.py."""
import sys, os, pickle, threading
ROOT = os.environ.get('MOULIN') or os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..'); sys.path[:0] = [ROOT + '/tests', ROOT + '/ref']; from world import *
out, dst = sys.argv[1:3]; kap, w = map(int, sys.argv[3:5]); last, part, rf = {}, ['keygen'], open(dst, 'wb')
class W2(World):
    def run(s, h, procs, msgs, tamper=None):
        at = rf.tell(); pickle.dump(('new', part[0], last['coord_new'], (3, w - 2, 9)), rf); e = World.run(s, h, procs, msgs, lambda n, m, r: r is None and pickle.dump(('round', list(m)), rf))
        if e: rf.seek(at); rf.truncate()
        return e
def main():
    R = Coord(out + '/coord.so'); real = R.l; wave = R.wave; seen = []
    class Wrap:
        def __getattr__(s, k): return (lambda *a: (last.__setitem__(k, a), getattr(real, k)(*a))[1]) if k in ('coord_new', 'phase_new') else getattr(real, k)
    R.l = Wrap(); R.wave = lambda h, w, ans, end=False: (seen.append((ans and list(ans), end)), wave(h, w, ans, end))[1]
    W = W2(__import__('moulin').Backend() if os.environ.get('PY') else CBack(out, inplace=True), R, seed=b'record2'); W.committee(1, 2, 1, 7); W.committee(2, 3, 2, 9, w - 2)
    fp = W.keygen(1); part[0] = 'reshare'; fp = W.reshare(1, 2, fp, [1, 3, 6]); part[0] = 'batch'
    b = W.batch(2, fp, [0, 2, 3, 4, 5, 6, 8], kap, w); assert isinstance(b, dict), b
    pickle.dump(('ready', 3, w - 2, W.last), rf); S = b['W']; procs, ph = b['procs'], b['ph']; n = ok = 0
    for mode in ('clean', 'silent', 'left out', 'after 1', 'after 2', 'falling'):
        b.update(procs=[p.copy() for p in procs], left=list(range(32)), ph=ph[n // 2:], has={})
        for u in range(6):
            if mode != 'clean': b['left'] = [x for x in b['left'] if x < 32]
            first = [S[(u + e) % w] for e in range(w - b['t'])]; later = [(u + e) % w for e in range(w - 5)]; step = {'after 1': 1, 'after 2': 2, 'falling': u // 2}.get(mode)
            def drop(r, c, y):
                for j in later:
                    if y is None and c[j] and c[j][0] == 'phase' and c[j][1][1] == step: c[j] = None
            del seen[:]; M = b'\0\0m%d' % n
            s = W.sign(b, M, k=1 + u % 3, A=[i for i in S if i not in first][:3 + u % 2], silent=first if mode in ('silent', 'falling') else (), skip=first if mode == 'left out' else (), tamper=drop)
            pickle.dump(('phase', mode, last['phase_new'][1:], w, list(seen)), rf); n += 1; ok += sum(verify(b['pk'], M, y) for y in s)
    rf.close(); print(dst, 't', b['t'], n, 'phases', ok, 'signatures')
threading.stack_size(64 << 20); t = threading.Thread(target=main); t.start(); t.join()
