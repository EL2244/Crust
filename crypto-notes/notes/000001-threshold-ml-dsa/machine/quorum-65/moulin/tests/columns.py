"""columns.py OUT [key] [batch [K J]] (case J of each K; SIZE: N, kappa, w; COORD: a coordinator built without its call of publicTests, so that parties judge): false values of one party against the check: single ones in each segment, neighbours and values one column apart whose errors may cancel, points of both folds."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(os.environ.get('COORD', out) + '/coord.so'), seed=b'columns'); N, kap, w = map(int, os.environ.get('SIZE', '5 2 5').split()); h = 64 * N; W.committee(1, 2, 1, N); bad = 0
def flip(m, o, vals):
    b = bytearray(m)
    for u in vals: b[o + 9 * (u // 2) + 4 * (u % 2)] ^= 4 if u % 2 else 1
    return bytes(b)
def forks(cases, last):
    """each case runs on in a clone of this process"""
    st = []
    def t(r, m, rep):
        global bad
        for c in cases if rep is None and not st else ():
            if c[0] != r: continue
            if os.fork() == 0: st.append(c); i = c[3] if c[3:] else 1; m[i] = flip(m[i], h + c[1], c[2]); return
            bad += os.wait()[1] != 0
    def end(e):
        if not st: return e
        ok = isinstance(e, tuple) and e[0] <= last; print('ok  ' if ok else 'FAIL', st[0], 'ends at', e if isinstance(e, tuple) else 'no round', flush=True); os._exit(not ok)
    return t, end
fp = W.keygen(1)
if 'key' in sys.argv:
    n = {4: 9364, 5: 4938, 6: 801, 7: 368, 8: 184, 9: 92, 11: 73, 12: 2336, 13: 1168, 14: 584, 15: 292, 16: 2, 18: 23304, 20: 7896}
    cs = [(r, 0, [u]) for r in n for u in (0, n[r] - 1)] + [(5, 0, [u]) for u in (2815, 2816, 3140, 3141, 3465, 3466)] + [(6, 0, [u]) for u in (63, 64, 65)]
    cs += [(r, 0, [u, u + d]) for r, o in ((4, 7800), (5, 0), (12, 0), (18, 0)) for d in (1, 12, 972) for u in range(o, o + 6)] + [(16, 0, [0, 1])]
    t, end = forks(sorted(cs), 23); e = end(W.keygen(1, t)); bad += not isinstance(e, bytes); print('key:', len(cs), 'cases, control', isinstance(e, bytes) or e, flush=True)
if 'batch' in sys.argv:
    c, G = -(-256 // kap), -(-80 // kap); b = 352 * c; t4, u7 = 512 + 300, 93312
    cs = [(3, 337920, [5]), (4, t4, [0]), (4, t4, [b]), (4, t4, [2 * b]), (4, t4, [7, 8]), (4, t4, [9, 10]), (5, 0, [0]), (5, 0, [b - 1]), (5, 0, [3, 4]), (5, 0, [5, 5 + c]), (5, 0, [b]), (6, 0, [1]), (6, 0, [b + 1]),
          (7, 0, [0]), (7, 0, [20735]), (7, 0, [1, 2]), (7, 0, [3, 4]), (7, u7, [0]), (7, u7, [64 * G]), (8, 0, [0]), (8, 0, [28 * G]), (9, 0, [0]), (10, 0, [0]), (11, 0, [2 * G]), (11, 0, [248 * G - 1]),
          (13, 0, [0]), (13, 0, [0, 12]), (13, 0, [1, 13]), (13, 0, [23303]), (15, 0, [0]), (15, 0, [12, 24])]
    cs += [(r, 0, [u], N - 1) for r, u in ((3, 5), (4, 2 * b), (6, 1), (11, 2 * G), (13, 0), (15, 0), (17, 0), (17, 35))] * (w < N); cs.sort()      # a helper
    k = [int(x) for x in sys.argv[2:] if x.isdigit()]; cs = [x for j, x in enumerate(cs) if not k or j % k[0] == k[1]]
    t, end = forks(cs, 18); e = end(W.batch(1, fp, list(range(N)), kap, w, t)); bad += not isinstance(e, dict) or not cs; print('batch:', len(cs), 'cases, control', isinstance(e, dict) or e)
print(bad, 'failed'); sys.exit(bad > 0 or not {'key', 'batch'} & set(sys.argv[2:]))
