"""mixed.py COORD.so: parties of ref/moulin.py with the coordinator in C (small cases)."""
import sys, os
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + '/../ref']; from world import *; import moulin
W = World(moulin.Backend(), Coord(sys.argv[1]), seed=b'mixed'); n = ok = 0
for d, (T, f, N, kap, w) in enumerate([(3, 1, 5, 2, 3), (3, 1, 7, 3, 5), (17, 8, 25, 5, 17)][int(sys.argv[2]):][:1], 1):
    W.committee(d, T, f, N); fp = W.keygen(d); print('keygen', isinstance(fp, bytes) or fp, flush=True)
    B = W.batch(d, fp, 32, list(range(N)), kap, w); print('batch', B if not isinstance(B, dict) else B['left'], 'coord %.2f s' % W.r.time, flush=True)
    while B['left'] and B['ph']:
        s = W.sign(B, b'\0\0m', 3); n += len(s or []); ok += sum(verify(B['pk'], b'\0\0m', x) for x in s or [])
    W.committee(9, 3, 1, 4); moved = isinstance(W.reshare(d, 9, fp, list(range(N - T, N))), bytes)
print('%d of %d signatures pass the stock verifier, resharing' % (ok, n), 'ends' if moved else 'FAILS'); sys.exit(not (ok and ok == n and moved))
