"""life.py OUT T f N kappa w [key] [cut]: a life for scen.py: key generation, table, resharing (key: these alone), a batch, phases with faults and disputes; cut: batches that end in close, handed and a failed check."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); from world import *
out = sys.argv[1]; T, f, N, kap, w = map(int, sys.argv[2:7]); W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'life'); S = list(range(N))
flip = lambda b, o: b[:o] + bytes([b[o] ^ 1]) + b[o:][1:]
def at(n, who, o, reply=False):
    def t(r, m, rep):
        x = rep if reply else m
        if r == n and (rep is not None) == reply: x[who] = flip(x[who], o)
    return t
W.committee(1, T, f, N); fp = W.keygen(1); K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((1, m), x)); print('key', isinstance(fp, bytes), 'table', not K.rows().open)
if 'key' in sys.argv:
    W.committee(2, 2, 1, 3); print('move', isinstance(W.reshare(1, 2, fp, S), bytes))
    for n in (5, 17, 22, 24, 27): print('false value', n, W.keygen(1, at(n, 1, 64 * N)))
    sys.exit()
if 'cut' in sys.argv:
    W.judge = True
    for p, t in ((0, at(4, 1, 64 * N + 812)), (1, at(3, 1, 0))): W.pairs = p; print('cut', W.batch(1, fp, S, kap, w, t), W.found.show())
    sys.exit()
B = W.batch(1, fp, S, kap, w); print('batch', isinstance(B, dict))
for n, (wave, how) in enumerate([(0, 0)] * 2 + [(1, 0), (2, 0), (3, 9), (3, -1), (1, None), (3, None), (2, b'')]):
    def tamper(v, calls, ans):
        if ans is None and how in (None, b'') and v >= wave: calls[1] = None
        if ans and v == wave and ans[1] is not None: ans[1] = how if how in (None, b'') else flip(ans[1], how)
        if ans and v == wave and how == 9: ans[2 * f + 2:] = [None] * (w - 2 * f - 2)
    if n != 1: B['left'] = [c for c in B['left'] if c < 32]
    s = W.sign(B, b'\0\0m', U=B['W'], A=S[:T], tamper=tamper); print(n, W.chal, s and verify(B['pk'], b'\0\0m', s[0]), K.judge(W.found).show())
