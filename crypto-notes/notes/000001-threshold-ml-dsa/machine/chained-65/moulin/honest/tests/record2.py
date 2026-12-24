"""record2.py OUT FILE: sessions on uneven sets for tie.py: 3 of 7 moves to 5 of 9 from the set 1, 3, 6; then a batch on 0, 2, 3, 4, 5, 6, 8 (five signers, kappa 2), with lists of 1 to 3 nonces."""
import sys, os, pickle, threading
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'tests')); from world import *
out, dst = sys.argv[1:3]; coord, new, part = [], [None], ['keygen']
class W2(World):
    def run(s, h, procs, msgs, tamper=None):
        rounds = []; e = World.run(s, h, procs, msgs, lambda n, m, r: r is None and rounds.append(list(m)))
        if e is None: coord.append((part[0], new[0], rounds))
        return e
def main():
    R = Coord(out + '/coord.so'); real = R.l; old = real.coord_new
    class Wrap:
        def __getattr__(s, k): return (lambda *a: (new.__setitem__(0, a), old(*a))[1]) if k == 'coord_new' else getattr(real, k)
    R.l = Wrap(); W = W2(CBack(out, inplace=True), R, seed=b'record2'); W.committee(1, 3, 1, 7); W.committee(2, 5, 2, 9)
    fp = W.keygen(1); part[0] = 'reshare'; fp = W.reshare(1, 2, fp, [1, 3, 6]); part[0] = 'batch'; b = W.batch(2, fp, 32, [0, 2, 3, 4, 5, 6, 8], 2, 5); ph, n = [], 0
    while b['left'] and b['ph']:
        m = []; W.sign(b, b'\0\0m%d' % n, k=1 + n % 3, tamper=lambda r, x, y: y is None and m.append(list(x))); ph.append((W.I, b'\0\0m%d' % n, m)); n += 1
    pickle.dump(dict(coord=coord, phases=ph), open(dst, 'wb')); print(dst, [x[0] for x in coord], n)
threading.stack_size(64 << 20); t = threading.Thread(target=main); t.start(); t.join()
