"""mixed.py COORD.so CASE [PHASES]: parties of ref/moulin.py with the coordinator in C (small cases); each second phase has a silent holder."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + '/../ref']; from world import *; import moulin
W = World(moulin.Backend(), Coord(sys.argv[1]), seed=b'mixed'); T, f, N, b, kap, w = [(3, 1, 4, 2, 1, 4), (2, 1, 7, 3, 3, 5)][int(sys.argv[2])]
W.committee(1, T, f, N, b); fp = W.keygen(1); print('keygen', isinstance(fp, bytes) or fp, flush=True)
B = W.batch(1, fp, list(range(N)), kap, w); print('batch', B if not isinstance(B, dict) else B['t'], 'coord %.2f s' % W.r.time, flush=True)
good = bad = 0
for n in range(int(sys.argv[3]) if len(sys.argv) > 3 else 6):
    s = W.sign(B, b'\0\0m', 3, U=B['W'], silent=[1] * (n % 2)); v = s and [verify(B['pk'], b'\0\0m', x) for x in s]; good += sum(v or []); bad += s is None or not all(v); print(W.rounds, W.chal, v, W.found.show(), flush=True)
W.committee(9, 3, 1, 4); bad += not isinstance(W.reshare(1, 9, fp, list(range(N - 3, N))), bytes)
print(good, 'signatures pass the stock verifier,', bad, 'failures'); sys.exit(bad > 0)
