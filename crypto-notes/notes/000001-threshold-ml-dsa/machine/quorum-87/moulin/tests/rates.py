"""rates.py OUT FILE SEED BATCHES T f N b kap FAULTY: one fresh key, then batches among all parties; in each phase FAULTY holders, drawn at random, fall silent or lie. Appends a JSON
line for each phase (items, b by place from cells read from the shares, v, cells, numbers of kits, released challenge, rounds, names, verdict of the verifier, signature).   rates.py FILE...: the sums."""
import sys, os, json, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
if not os.path.isdir(sys.argv[1]):
    from scipy.stats import binomtest
    L = [json.loads(x) for f in sys.argv[1:] for x in open(f)]; nb = len({(r['key'], r['batch']) for r in L}); F = [r['b'] for r in L if len(r['b']) == 3]; ok = sum(r['ok'] for r in L)
    one, e = sum(x != 0 for b in F for x in b), sum(not any(b) for b in F); first = lambda b: next((2 * j + (x < 0) for j, x in enumerate(b) if x), 6)
    print('%d keys, %d batches, %d phases, %d signatures (%.2f a batch, %.3f phases and %.2f rounds each), %d refused by the verifier, %d phases failed, %d without a pair' % (len({r['key'] for r in L}), nb, len(L),
          ok, ok / nb, len(L) / ok, sum(r['rounds'] for r in L) / ok, sum(len(r['sig']) for r in L) - ok, sum(r['failed'] for r in L), sum(not r['b'] for r in L)))
    print('full lists %d: %d of %d positions accept = %.4f (0.751: p %.3f); empty %d (0.0154: expected %.1f, p %.3f)' % (len(F), one, 3 * len(F), one / 3 / len(F), binomtest(one, 3 * len(F), .751).pvalue,
          e, .0154 * len(F), binomtest(e, len(F), .0154).pvalue))
    rel = [r for r in L if any(r['b'])]; print('release is not the first selected challenge: %d; refused by Assemble %d of %d' % (sum(first(r['b']) != r['pos'] for r in L if r['b']), sum(not r['sig'] for r in rel), len(rel)))
    print('honest holders named: %d; false holders named: %d in %d phases with lies' % (sum(r['framed'] for r in L), sum(r['named'] for r in L), sum(r['lies'] for r in L)))
    if os.environ.get('BC_JAR'):
        sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../ref'); import stock
        S = [tuple(map(bytes.fromhex, (r['pk'], r['M'], x))) for r in L for x in r['sig']][::5]; k = sum(stock.bouncy(S)); print('Bouncy Castle accepts %d of %d' % (k, len(S)))
        if k != len(S): sys.exit(1)
    sys.exit(any(r['failed'] or r['framed'] or len(r['sig']) != r['ok'] or r['b'] and first(r['b']) != r['pos'] for r in L))
from world import *; from faults import *; import random
out, file, seed = sys.argv[1:4]; nb, T, f, N, b, kap, bad = map(int, sys.argv[4:11]); W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=seed.encode()); P = 16291530649
lam = [1] * (f + 1); rnd = random.Random(seed)
for i, j in itertools.permutations(range(f + 1), 2): lam[i] = lam[i] * (j + 1) * pow(j - i, -1, P) % P
dec = lambda b, n: [int.from_bytes(b[9 * (k // 2):][:9], 'little') >> 34 * (k % 2) & (1 << 34) - 1 for k in range(n)]
adm = lambda v, k: k >= 0 and 2149932420 <= (v - min((k + 1) << 27, P) + 1) % P <= (v - (k << 27)) % P < 7385635176
W.committee(1, T, f, N, b); fp = W.keygen(1)
for t in range(nb):
    B = W.batch(1, fp, list(range(N)), kap); assert isinstance(B, dict), B
    cell = []      # the cells of both sides of the kits that are not empty; -1: the side is not live
    for u in [2 * int(x) + z for x in W.procs[0].store[0][18464:18464 + 3 * len(B['ph'])] for z in (0, 1)]:
        o = 85672 + 1679360 + 984 * u + 8; c = [p.store[1][o:o + 976].view(np.uint64).tolist() for p in W.procs[:f + 1]]
        v = [sum(l * z[k] for l, z in zip(lam, c)) % P for k in range(122)]
        assert sum(v) <= 1; cell.append(v.index(1) if 1 in v else -1)
    while B['left'] and B['ph']:
        bits, vs = [], []; p = B['ph'][0]; c, lack = [], set()
        for x in sorted(B['left']):      # the least items that t holders hold together
            y = lack | set(range(N)) - set(B['has'].get(x, range(N)))
            if len(c) < 3 and N - len(y) >= B['t']: c.append(x); lack = y
        rest = [x for x in B['left'] if x not in c]; B['left'] = c
        how = {j: rnd.choice(KINDS + (1, 2, 3)) for j in rnd.sample([i for i in range(N) if i not in lack], max(bad - len(lack), 0))}; mute = []
        def look(r, x, y):
            n = len(W.I) - 2; z = next((u[1] for u in x if u and u[0] == 'phase' and u[1][1] == 2), None)
            if z and not bits:
                v = [sum(l * e for l, e in zip(lam, k)) % P for k in zip(*[dec(z[22 + i * (9 + 9 * n // 2):], n) for i in range(f + 1)])]
                z = [int(adm(e, cell[6 * p + g])) for g, e in enumerate(v)]; bits.extend(u - e for u, e in zip(z[::2], z[1::2])); vs.extend(v)
            for j, k in how.items():
                if y is None and k == r: mute.append(j)
                if y and y[j] and k in KINDS: y[j] = lie(k, x[j], y[j], N, f, n // 2, j)
        M = b'\0\0' + W.rnd(8); s = W.sign(B, M, silent=mute, tamper=look, skip=lack); B['left'] += rest; F = W.found.show()['cheat']; liars = [j for j, k in how.items() if k in KINDS]
        open(file, 'a').write(json.dumps(dict(key=seed, batch=t, I=W.I.hex(), b=bits, v=vs, cells=cell[6 * p:6 * p + 6], kits=[int(x) for x in W.procs[0].store[0][18464 + 3 * p:18467 + 3 * p]], pos=W.chal, rounds=W.rounds, failed=s is None, ok=sum(verify(B['pk'], M, x) for x in s or []), how=list(how.items()),
            lies=bool(liars), named=len(set(F) & set(liars)), framed=len(set(F) - set(liars)), pk=B['pk'].hex(), M=M.hex(), sig=[x.hex() for x in s or []])) + '\n')
    W.r.l.coord_free(B['h']); del B; W.procs = W.last = None
