"""ready.py OUT FILE T f N b kap w [S]: a key and a batch; keeps stored shares, ready stores and the public values of the coordinator for stage.py."""
import sys, os, pickle, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; import hand
out, dst = sys.argv[1:3]; T, f, N, b, kap, w = map(int, sys.argv[3:9]); S = [int(x) for x in sys.argv[9].split(',')] if len(sys.argv) > 9 else list(range(N))
W = World(CBack(out, inplace=True), Coord(out + '/thaw.so'), seed=dst.encode()); t = time.time()
W.committee(1, T, f, N, b); fp = W.keygen(1); B = W.batch(1, fp, S, kap, w); o = C.create_string_buffer(393424 + 8 * 2816 * 32); W.r.l.coord_freeze.argtypes = [C.c_void_p, C.c_char_p]; W.r.l.coord_freeze(B['h'], o)
pickle.dump(((T, f, N, b), fp, W.files, S, kap, w, o.raw, [(p.who, [x.size for x in p.store], [(k, a, p.store[k][a:c]) for k, a, c in hand.parts(p)]) for p in B['procs']]), open(dst, 'wb')); print(dst, time.time() - t)
