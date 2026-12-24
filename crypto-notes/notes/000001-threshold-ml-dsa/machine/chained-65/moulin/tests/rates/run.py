"""run.py OUT FILE SEED BATCHES [T f N kap w]: one fresh key and its batches. Appends JSON lines: for each batch all kits (cell, E + low part of r, on both sides;
-1 where a side is not live), for each phase items, kit numbers, shifts and bits b, read from the shares, and the place that the coordinator released."""
import sys, os, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')); from world import *
out, file, seed, lim = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]); T, f, N, kap, w = map(int, sys.argv[5:10] or (17, 8, 25, 5, 17)); K = 32
W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=seed.encode()); P = 16291530649
def put(**k):
    with open(file, 'a') as h: h.write(json.dumps(dict(key=seed, kap=kap, **k)) + '\n')
lam = []
for i in range(f + 1):
    a = 1
    for j in range(f + 1):
        if j != i: a = a * (j + 1) * pow(j - i, -1, P) % P
    lam.append(a)
def dec(b, n): return [int.from_bytes(b[9 * (k // 2):][:9 if k | 1 < n else 5], 'little') >> 34 * (k % 2) & (1 << 34) - 1 for k in range(n)]
def adm(v, k): return 2657569003 <= (v - min((k + 1) << 27, P) + 1) % P <= (v - (k << 27)) % P < 9000416779
W.committee(1, T, f, N); fp = W.keygen(1); assert isinstance(fp, bytes), fp; put(kind='key'); nb = 0
while nb < lim:
    B = W.batch(1, fp, K, list(range(N)), kap, w); kit = []
    assert isinstance(B, dict), B
    for u in range(160):
        o = 75040 + 8192 + 8 * (2816 + 3464 * K) + 4 * 2816 * K + 984 * u; c = [p.store[1][o:o + 984].view(np.uint64).tolist() for p in B['procs'][:f + 1]]
        kit.append([sum(l * x[k] for l, x in zip(lam, c)) % P for k in range(123)])
    l = B['procs'][0].store[0][14368:14448].tolist(); valid = l[:next((i for i in range(1, 80) if l[i] <= l[i - 1]), 80)]
    assert all(sum(kit[2 * t + s][1:]) <= 1 for t in valid for s in (0, 1)); hot = [v[1:].index(1) if 1 in v[1:] else -1 for v in kit]
    put(kind='batch', batch=nb, phases=len(B['ph']), valid=valid, cell=[hot[2 * t:2 * t + 2] for t in valid], y=[[(kit[x][0] - (hot[x] << 27)) % P if hot[x] >= 0 else -1 for x in (2 * t, 2 * t + 1)] for t in valid])
    while B['left'] and B['ph']:
        tr = {}
        def look(r, x, y):
            if r == 2 and y is None and any(x):
                n = len(W.I) // 2 - 1; v = [sum(l * dec(x[i], 2 * n)[j] for i, l in enumerate(lam)) % P for j in range(2 * n)]; e = 14592 + 256 * (B['n'] - 1)
                t = [int(B['procs'][0].store[0][e + 28 + j]) for j in range(n)]; u = [kit[2 * t[j // 2] + j % 2] for j in range(2 * n)]
                tr.update(t=t, shift=[((v[j] - u[j][0]) + P // 2) % P - P // 2 for j in range(2 * n)], b=[sum(u[j][1 + k] for k in range(122) if adm(v[j], k)) % P for j in range(2 * n)])
        M = b'\0\0' + W.rnd(8); W.pos = W.chal = -1; s = W.sign(B, M, tamper=look)
        put(kind='phase', batch=nb, codes=list(struct.unpack('<%dH' % (len(W.I) // 2), W.I)), pos=W.pos, chal=W.chal, rounds=W.rounds, sig=-1 if s is None else sum(verify(B['pk'], M, x) for x in s), **tr)
    W.r.l.coord_free(B['h']); del B; W.procs = None; nb += 1
