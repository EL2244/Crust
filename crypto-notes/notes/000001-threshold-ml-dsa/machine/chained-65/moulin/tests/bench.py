"""bench.py OUT FILE [coord]: processor time of party 0 (for each call the median of the runs that fit in SECS; RULE=least: the least) or of the coordinator, on recorded inputs; replies are compared."""
import sys, os, pickle, statistics, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out, d = sys.argv[1], pickle.load(open(sys.argv[2] + ('.coord' if len(sys.argv) > 3 else ''), 'rb')); best, t0, runs = {}, time.time(), 0; tag = os.path.basename(out) + ' ' + os.path.basename(sys.argv[2])
if len(sys.argv) > 3:
    R = Coord(out + '/coord.so')
    for part, new, rounds in d['coord']:
        h = R.l.coord_new(*new); R.time = 0; t = time.time()
        for m in rounds: assert R.round(h, m)[0] == 0
        best[part] = R.time; best[part + ' (wall)'] = time.time() - t
        if part == 'batch' and d.get('phases'):
            R.time = 0
            for n, (I, M, ms) in enumerate(d['phases']): p = R.l.phase_new(h, n, len(I) // 2 - 1, I, M, len(M)); [R.phase(p, m) for m in ms]; R.l.phase_free(p)
            best['1000 phases'] = 1e3 * R.time / len(d['phases'])
    sys.exit(print(tag, 'coordinator on', os.environ.get('OMP_NUM_THREADS'), 'threads', ' '.join('%s %.2f s' % x for x in best.items())))
B = CBack(out, inplace=True); seen = {}; pick = {'least': min, 'median': statistics.median}[os.environ.get('RULE', 'median')]
while runs < 2 or (time.time() - t0 < float(os.environ.get('SECS', 100)) and runs < int(os.environ.get('RUNS', 9))):
    P, t, size = {}, {}, {}; runs += 1
    for c, (part, who, e, sz, inp, msg, priv, coins, o, x) in enumerate(d['calls']):
        if e in NAMES[:5]: P[who] = [np.zeros(sz[0], np.uint8), np.zeros(sz[1], np.uint8)]; size[part, who] = sum(sz)
        assert B.L.entry(B.name(e), P[who], inp, msg, priv, coins, inplace=True) == (o, x), (part, e); seen.setdefault(c, []).append(B.L.time); t[part, who] = t.get((part, who), 0) + pick(seen[c])
    best = t
a = []
for _ in range(50): B.L.entry('j_asm', [np.zeros(0, np.uint8)] * 2, os.urandom(8866), b'm', inplace=True); a.append(B.L.time)
tag += ' asm %.2f ms |' % (1e3 * pick(a))
g = lambda p, w=(1, 0): best[p, w]
print(tag, 'signature %.1f ms %.1f kB |' % (1e3 * (g('batch') + g('online')) / d['sigs'], (d['sent']['batch'] + d['up']) / d['sigs'] / 1e3), 'keygen %.3f s %.2f MB | batch %.2f s %.2f MB, store %.1f MB | phase %.2f ms %d B, in %d B, %d rounds in all | %d of %d sign | resharing old %.1f new %.1f ms %.3f MB | %d runs' % (g('keygen'), d['sent']['keygen'] / 1e6,
      g('batch'), d['sent']['batch'] / 1e6, size['batch', (1, 0)] / 1e6, 1e3 * g('online') / d['attempts'], d['up'] // d['attempts'], d.get('down', 0) // d['attempts'], d.get('rounds', 0), d['sigs'], d['attempts'],
      1e3 * g('reshare'), 1e3 * g('reshare', (2, 0)), d['sent']['reshare'] / 1e6, runs))
