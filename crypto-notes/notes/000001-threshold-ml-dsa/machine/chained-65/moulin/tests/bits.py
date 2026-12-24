"""bits.py OUT T f N kap w BATCHES [SEED]: honest batches and phases; kits, nonces and the bits b are read from the shares of f + 1 signers. Writes counts as JSON to OUTJSON."""
import sys, os, json, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); sys.path.insert(0, H + '/../ref'); from world import *
from coin import F, A
out = sys.argv[1]; T, f, N, kap, w, nb = map(int, sys.argv[2:8]); seed = (sys.argv[8] if len(sys.argv) > 8 else '').encode(); PP = 16291530649; K = 32
W = World(CBack(out, inplace=True), Coord(os.environ.get('COORD', out) + '/coord.so'), seed=b'bits' + seed + bytes([N, kap])); W.committee(1, T, f, N); fp = W.keygen(1)
def lag(n):
    l = []
    for i in range(n):
        a = 1
        for j in range(n):
            if j != i: a = a * (j + 1) * pow(j - i, -1, PP) % PP
        l.append(a)
    return l
lam = lag(f + 1)
def join(procs, off, n):
    v = np.zeros(n, object)
    for l, p in zip(lam, procs): v = (v + l * p.store[1][75040 + off:75040 + off + 8 * n].view(np.uint64).astype(object)) % PP
    return v
def dec(b, n): return [int.from_bytes(b[9 * (k // 2):][:9 if k | 1 < n else 5], 'little') >> 34 * (k % 2) & (1 << 34) - 1 for k in range(n)]
def adm(v, k):
    up, dn = (v - (k << 27)) % PP, (v - min((k + 1) << 27, PP) + 1) % PP
    return 2657569003 <= dn <= up < 9000416779
cen = lambda x: (int(x) + PP // 2) % PP - PP // 2
C_ = collections.Counter(); noise = []; shifts = []; xs = [[], []]; sigs = []; bad = []
def log(n, procs, msgs):
    if n == 19:
        for a in range(K):
            x = np.array([cen(v) for v in join(procs[:f + 1], 30720 + 27712 * a, 2816)], float); xs[0].append((x[:1280] ** 2).mean()); xs[1].append((x[1280:] ** 2).mean())
for t in range(nb):
    W.log = log if t < 2 else None
    B = W.batch(1, fp, K, list(range(N)), kap, w)
    if not isinstance(B, dict): C_['batch failed %d' % B[0]] += 1; continue
    P = B['procs']; kit = join(P, 30720 + 38976 * K, 246 * 80).reshape(80, 2, 123); valid = [u for u in range(80) if kit[u].any()]
    C_['kits'] += 80; C_['void'] += 80 - len(valid); C_['phase numbers'] += len(B['ph'])
    if len(B['ph']) != min(24, len(valid) // 3): bad.append(('phases', t))
    for u in valid:
        lv = []
        for s in (0, 1):
            hot = [k for k in range(122) if kit[u, s, 1 + k]]
            if len(hot) > 1 or (hot and kit[u, s, 1 + hot[0]] != 1): bad.append(('cells', t, u, s))
            lv.append(len(hot) == 1)
            if hot: noise.append((s, u % kap, int((kit[u, s, 0] - (hot[0] << 27)) % PP)))
        C_['live %d%d' % tuple(lv)] += 1
    res = []
    while B['left'] and B['ph']:
        tr = {}
        def look(r, x, y):
            if r == 2 and y is None and x[0]:
                n = len(W.I) // 2 - 1; d = [dec(x[i], 2 * n) for i in range(f + 1)]; v = [sum(l * e[g] for l, e in zip(lam, d)) % PP for g in range(2 * n)]
                e = 14592 + 256 * (B['n'] - 1); b = []
                for j in range(n):
                    u = int(P[0].store[0][e + 28 + j]); Bs = [int(sum(kit[u, s, 1 + k] for k in range(122) if adm(v[2 * j + s], k)) % PP) for s in (0, 1)]
                    if u != valid[3 * int(P[0].store[0][e + 3]) + j]: bad.append(('tuple', t, u))
                    shifts.append((cen(v[2 * j] - kit[u, 0, 0]), cen(v[2 * j + 1] - kit[u, 1, 0])))
                    C_['pos %d B %d%d' % (j, *Bs)] += 1; C_['slot %d B %d%d' % (u % kap, *Bs)] += 1; C_['B %d%d' % tuple(Bs)] += 1; b.append(Bs)
                tr['b'] = b
        M = b'\0\0%d-%d' % (t, B['n']); W.chal = -1; s = W.sign(B, M, tamper=look); C_['phases'] += 1; C_['rounds'] += W.rounds
        if 'b' not in tr: C_['no pair'] += 1; continue
        b = tr['b']; g = next((2 * j + (x[1] == 1) for j, x in enumerate(b) if x[0] != x[1]), 6)
        if g != W.chal: bad.append(('chal', t, b, W.chal))
        C_['none' if g == 6 else 'signed' if s else 'refused'] += 1; C_['challenge %d' % g] += 1; C_['list %d' % len(b)] += 1; C_['spent'] += min(g // 2 + 1, len(b))
        if len(b) == 3 and g == 6: C_['none of full'] += 1
        for x in s or []:
            if not verify(B['pk'], M, x): bad.append(('verify', t))
            sigs.append((M, x))
        res.append(''.join('0+-x'[x[0] + 2 * x[1]] for x in b) + ('' if s else '!'))
    C_['batches'] += 1; C_['left'] += len(B['left']); print(' '.join(res), flush=True); W.r.l.coord_free(B['h'])
json.dump(dict(C=C_, noise=noise, shifts=shifts, xs=xs, bad=bad), open(os.environ.get('OUTJSON', '/dev/null'), 'w'))
if os.environ.get('SIGS'): open(os.environ['SIGS'], 'w').write(''.join('%s %s %s\n' % (fp[64:2016].hex(), m.hex(), x.hex()) for m, x in sigs))
print(sorted(C_.items())); print('faults', bad)
