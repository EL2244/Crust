"""used.py OUT: a start on a store that has served a process (live, ready, reported or ended) is refused and changes nothing."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'used'); starts, stores = {}, {}; st = CProc.start
def keep(s, e, *a): starts[e] = a; r = st(s, e, *a); stores['started ' + e] = [x.copy() for x in s.store]; return r
CProc.start = keep
W.committee(1, 2, 1, 4); fp = W.keygen(1); stores['reported'] = W.procs[0].store
B = W.batch(1, fp, [0, 1, 2, 3], w=3); W.sign(B, b'\0\0m'); stores['ready'], stores['helper'] = W.procs[2].store, W.procs[3].store
W.committee(2, 2, 1, 3); W.reshare(1, 2, fp, [0, 1, 2]); stores['left'] = W.procs[2].store; del stores['started make']; n = bad = 0
for e in NAMES[1:5]:
    P = W.b.proc(); bad += not st(P, e, *starts[e])[0]; size = [x.size for x in P.store]      # control: a fresh store is taken
    for k, s in stores.items():
        P.store = [np.resize(np.concatenate([x, np.zeros(max(m - x.size, 0), np.uint8)]), max(m, x.size)) for x, m in zip(s, size)]; old = [x.copy() for x in P.store]; n += 1
        if P._c(e, *starts[e]) != (b'', b'') or any((a != b).any() for a, b in zip(old, P.store)): bad += 1; print('taken:', e, 'on', k)
print(n, 'starts on used stores,', bad, 'wrong'); sys.exit(bad > 0)
