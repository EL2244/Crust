"""bench.py OUT FILE [coord]: processor time of party 0 (for each call the median of up to nine replays within SECS; RULE=least: the least) or of the coordinator, on recorded inputs; replies are compared."""
import sys, os, pickle, statistics, time, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; tag = os.path.basename(out) + ' ' + os.path.basename(sys.argv[2]); t0 = time.time()
if len(sys.argv) > 3:
    R = Coord(out + '/coord.so'); cpu, f, n = collections.Counter(), open(sys.argv[2] + '.coord', 'rb'), collections.Counter()
    while f.peek(1):
        x = pickle.load(f); R.time = 0; k = x[0]
        if k == 'new': part, h = x[1], R.l.coord_new(*x[2]); part != 'batch' or R.l.coord_quorum(h, *x[3]); continue
        if k == 'round': assert R.round(h, x[1])[0] == 0; k = part
        if k == 'ready': F = Findings(); a, keep = bufs(x[3]); assert R.l.coord_ready(h, a, C.byref(F)) == 0
        if k == 'phase': t = time.thread_time(); p = R.l.phase_new(h, *x[2]); R.time += time.thread_time() - t; [R.wave(p, x[3], *y) for y in x[4]]; R.l.phase_free(p); k = x[1]; n[k] += 1
        cpu[k] += R.time
    sys.exit(print(tag, 'coordinator: keygen %.2f s | batch %.2f s | resharing %.3f s | phase ms:' % (cpu['keygen'], cpu['batch'], cpu['reshare']), ', '.join('%s %.1f' % (k, 1e3 * cpu[k] / v) for k, v in n.items())))
d = pickle.load(open(sys.argv[2], 'rb')); B = CBack(out, inplace=True); c = d['calls']; best = [0] * len(c); seen = [[] for _ in c]; runs = 0; pick = {'least': min, 'median': statistics.median}[os.environ.get('RULE', 'median')]; S = d['sums']
while runs < 2 or (time.time() - t0 < float(os.environ.get('SECS', 100)) and runs < 9):
    P = {}; runs += 1
    for i, y in enumerate(c):
        part, who, e = y[:3]
        if e == 'ready': ready = [z.copy() for z in P[who]] if part == 'clean' else ready; P[who] = [z.copy() for z in ready]; continue
        if e in NAMES[:5]: P[who] = [np.zeros(z, np.uint8) for z in B.sizes(e, *y[3:5])]
        assert B.L.entry(B.name(e), P[who], *y[3:7], inplace=True) == y[7:], (part, who, e); seen[i].append(B.L.time); best[i] = pick(seen[i])
def tot(part, who=(1, 0)): l = [i for i, y in enumerate(c) if y[:2] == (part, who) and y[2] != 'ready']; return sum(best[i] for i in l), sum(len(c[i][7]) - 8813 * bool(c[i][8]) for i in l), sum(len(c[i][3]) for i in l), l
t, up, down, l = tot('batch'); s = [tag, 'keygen %.3f s, sent %d' % tot('keygen')[:2], 'batch %.3f s, sent %d (most %d), received %d, store %d' % (t, up, S['batch'], down, sum(B.sizes('batch', *c[l[0]][3:5]))), 'rounds 13, 15, 17: %.3f, %.3f, %.3f s' % tuple(best[l[k]] for k in (12, 14, 16))]
for k, v in S.items():
    if k == 'batch': continue
    t, up, down, l = tot(k); by = collections.Counter(); n = v['phases']
    for i in l: by[c[i][2] if c[i][2] != 'phase' else ('unseal', 'reply 1', 'reply 2', 'check')[c[i][3][1]]] += best[i]
    s.append('\n  %s (%d): phase %.2f ms (%s), sent mean %d most %d, received %d; %d of %d sign, rounds %.2f, waves %.2f, named %.1f' % (k, v['bad'], 1e3 * t / n,
             ', '.join('%s %.2f' % (a, 1e3 * x / n) for a, x in by.items()), v['mean'] // n, v['most'] // n, v['down'] // n, v['sigs'], n, v['rounds'] / n, v['waves'] / n, v['named'] / n))
s.append('\n  resharing old %.1f ms, sent %d, new %.1f ms, sent %d' % (1e3 * tot('reshare')[0], tot('reshare')[1], 1e3 * tot('reshare', (2, 0))[0], tot('reshare', (2, 0))[1]))
print(' | '.join(s + ['%d runs' % runs]))
