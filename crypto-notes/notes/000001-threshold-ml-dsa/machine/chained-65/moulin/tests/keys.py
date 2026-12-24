"""keys.py OUT T f N RUNS: key generations; s, Gamma and the two sums of the key test are read from the shares and compared with a direct computation."""
import sys, os, collections
H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H); from world import *
out = sys.argv[1]; T, f, N, runs = map(int, sys.argv[2:6]); PP = 16291530649; q = 8380417
W = World(CBack(out, inplace=True), Coord(os.environ.get('COORD', out) + '/coord.so'), seed=b'keys' + (sys.argv[6] if len(sys.argv) > 6 else '').encode() + bytes([N])); W.committee(1, T, f, N)
lam = []
for i in range(f + 1):
    a = 1
    for j in range(f + 1):
        if j != i: a = a * (j + 1) * pow(j - i, -1, PP) % PP
    lam.append(a)
def auto(a):
    c = np.correlate(a, a, 'full'); return c[255:] - np.append(0, c[:255])   # a a* modulo X^256 + 1
def sums(s):
    G = sum((2 if b < 5 else 9) * auto(s[256 * b:256 * b + 256]) for b in range(11)); G1 = sum(auto(s[256 * b:256 * b + 256]) for b in range(5)); G, G1 = [int(x) for x in G], [int(x) for x in G1]
    x = [0] + [G[m] ** 2 + (G[128 - m] ** 2 if m < 64 else 0) for m in range(1, 65)]
    val = [G[0]] + x[1:] + [sum(x[1 + 15 * k:16 + 15 * k]) for k in range(5)] + [sum(x), G1[0], sum(v * v for v in G1[1:128])]
    cap = [114679] + [1045557020] * 70 + [9204, 11500000]; b = [int(v % PP <= c) for v, c in zip(val, cap)]
    test = G[0] <= 114679 and sum(v * v for v in G[1:128]) <= 1045557020 and G1[0] <= 9204 and val[72] <= 11500000
    return G[:128], ((sum(b[:37]) - 36) % PP, (sum(b[37:]) - 35) % PP), test
C_ = collections.Counter(); hist = np.zeros(9, int); pairs = np.zeros((9, 9), int); seen = {}
def log(n, procs, msgs):
    if n == 24 and msgs[0]:
        v = np.zeros(4482, object)
        for l, p in zip(lam, procs): v = (v + l * p.store[1][75040 + 8192:75040 + 8192 + 8 * 4482].view(np.uint64).astype(object)) % PP
        seen['v'] = [(int(x) + PP // 2) % PP - PP // 2 for x in v]
W.log = log; start = int(os.environ.get('START', 0)); W.n += start * (N + 1)   # START=r repeats run r of a seed
for r in range(start, start + runs):
    seen.clear(); n0 = len(W.files.get((1, 0), [])); e = W.keygen(1, lambda *a: None); ok = not isinstance(e, tuple); C_['pass' if ok else 'stop %d' % e[0]] += 1
    if not ok: print('run', r, 'stops', e, 'files', sum(len(v) for v in W.files.values()), 'states', [int(p.store[0][0]) for p in W.procs], flush=True)
    if 'v' not in seen: continue
    v = seen['v']; s = np.array(v[:2816], np.int64)
    if abs(s).max() > 4: C_['FAULT range'] += 1; continue
    hist += np.bincount(s + 4, minlength=9); np.add.at(pairs, (s[:-1] + 4, s[1:] + 4), 1); G, b, test = sums(s)
    C_['FAULT Gamma'] += G != v[2816:2944]; C_['FAULT sums'] += b != (v[4480] % PP, v[4481] % PP); C_['FAULT verdict'] += test != ok; C_['test %d' % test] += 1
    W.files.clear()
n = hist.sum(); print(sorted(C_.items())); print('values of s', hist.tolist(), 'chi2 (8) %.1f' % (((hist - n / 9) ** 2).sum() / (n / 9)), 'neighbours chi2 (80) %.1f' % (((pairs - pairs.sum() / 81) ** 2).sum() / (pairs.sum() / 81))); sys.exit(any(v for k, v in C_.items() if k[:5] == 'FAULT'))
