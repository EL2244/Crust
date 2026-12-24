"""copies.py OUT COUNT: batches among ten (f = 3) with up to three false parties, while honest stores go on as clones or, outside the premise, are put back by one call; then replay and disputes."""
import sys, os, random, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'copies'); N = 10; W.committee(1, 4, 3, N, 4); fp = W.keygen(1); W.judge = True; n = collections.Counter()
K = DisputeCoord(W.r.l, fp, lambda m, x: W.hear((1, m), x)); assert not K.rows().open
for t in range(int(sys.argv[2])):
    rnd = random.Random(t); bad = rnd.sample(range(N), rnd.randint(1, 3)); back = rnd.choice([i for i in range(N) if i not in bad]) if t % 3 == 2 else -1; at = rnd.choice((2, 3, 4, 5, 7, 9, 11, 13, 17, 18, 19, 20)); old = {}
    def tamper(r, m, rep):
        if rep is not None: j = rnd.randrange(N); W.procs[j] = W.procs[j].copy(); n['copies'] += 1; old.update({back: W.procs[back].copy()} if back >= 0 and r == at - 1 else {}); return
        if r == at and old: W.procs[back].store = old.pop(back).store
        for j in bad if r == at or r == 99 and rnd.random() < .3 else []:
            a = bytearray(m[j]); o = rnd.choice((0, 64 * N - 64, 64 * N + 600, len(a) // 2, -1)); a[o % len(a)] ^= 1 + j; m[j] = rnd.choice((bytes(a),) * 4 + (m[j][:-1], bytes([rnd.randrange(N)]), b''))
    e = W.batch(1, fp, list(range(N)), 2, N, tamper); F = W.found.show(); G = K.judge(W.found).show(); W.r.l.coord_free(W.h); o = set(G['cheat'] + G['silent'])
    ok = set(G['cheat']) <= set(bad) and o <= set(bad + [back]) and (o or isinstance(e, dict) or G['open'] == 1); n['FAILED'] += not ok; n['named'] += len(G['cheat']); n['open'] += G['open']; n['put back'] += back >= 0
    print('ok  ' if ok else 'FAIL', 'round', at, 'false', bad, 'put back', back, 'ends', 'ready' if isinstance(e, dict) else e[:2], 'claims', len(F['claims']), G['cheat'], G['silent'], G['open'], flush=True); e = W.procs = None
print(dict(n)); sys.exit(n['FAILED'] > 0)
