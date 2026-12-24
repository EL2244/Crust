"""same.py OUT1 OUT2 SCEN...: the calls of scenarios (scen.py) on two builds; replies, reveals and both stores are compared."""
import sys, os, struct, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); from cproc import Lib
L = [Lib(x) for x in sys.argv[1:3]]; n = bad = 0
for s in sys.argv[3:]:
    f = open(s, 'rb'); a, b, c = struct.unpack('<QQQ', f.read(24)); st = [np.zeros(a, np.uint8), np.zeros(b, np.uint8)]
    for k in range(c):
        e = f.read(32).rstrip(bytes(1)).decode(); x = [f.read(struct.unpack('<Q', f.read(8))[0]) for _ in range(9)]; r = []
        for t, p in zip(st, x):
            i = 0
            while i < len(p): o, m = struct.unpack_from('<QQ', p, i); t[o:o + m] = np.frombuffer(p, np.uint8, m, i + 16); i += 16 + m
        for l in L: u = [t.copy() for t in st]; r.append((l.entry(e, u, *x[3:7], inplace=True), l.reveals, l.commits, u))
        n += 1
        if r[0][:3] != r[1][:3] or not all(map(np.array_equal, r[0][3], r[1][3])): bad += 1; print(os.path.basename(s), 'call', k, e, 'differs')
print(n, 'calls,', bad, 'differ'); sys.exit(bad > 0 or not n)
