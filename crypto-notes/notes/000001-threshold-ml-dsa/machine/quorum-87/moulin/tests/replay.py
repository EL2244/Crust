"""replay.py OUT TRACE...: the calls of traces of ref/moulin.py on the printed entries; prints the first differences.
A trace NAME@X.bin goes on from pre-NAME.bin beside it (the batch up to its last reply). The stores at the end of pre-NAME, without the room of the engine, are kept in OUT,
so pre-NAME runs first. Entry byte 255 clones a process; hear needs none."""
import sys, struct, os, pickle
sys.path.insert(0, os.path.dirname(__file__)); from world import *
E = dict(enumerate('make keygen batch leave join first step begin phase close handed free assist hear'.split())); E[255] = 'copy'
B = CBack(sys.argv[1], inplace=os.path.exists(sys.argv[1] + '/inplace'))
fail = 0
for f in sys.argv[2:]:
    d, k, procs, n, bad, cnt = open(f, 'rb').read(), 0, {}, 0, 0, {}
    g = os.path.basename(f)[:-4]; pre = g[:4] == 'pre-'
    for h, s in pickle.load(open('%s/pre-%s.stores' % (sys.argv[1], g.split('@')[0]), 'rb')).items() if '@' in g else (): procs[h] = B.proc(); procs[h].store = s; cnt[h] = 20
    last, j = {h: -1 for h in procs}, 0                                         # the last record that names each process: it is dropped after it
    while j < len(d):
        j0, h = j, struct.unpack_from('<I', d, j + 1)[0]; last[h] = j0
        if d[j] == 255: last[struct.unpack_from('<I', d, j + 9)[0]] = j0
        j += 5
        for _ in range(6): j += 4 + struct.unpack_from('<I', d, j)[0]
    while k < len(d) and bad < 40:
        for h in [h for h in procs if last[h] < k and not pre]: del procs[h]
        e, h = E[d[k]], struct.unpack_from('<I', d, k + 1)[0]; k += 5; x = []
        for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
        if e == 'copy':
            s = struct.unpack('<I', x[0])[0]
            if s in procs: procs[h], cnt[h] = procs[s].copy(), cnt[s]
            continue
        if e == 'hear': p = B.proc(); p.store = [np.zeros(0, np.uint8), np.zeros(0, np.uint8)]; o = p._c(e, *x[:4]); cnt[h] = cnt.get(h, 0) + 1
        elif e in NAMES[:5]: procs[h] = B.proc(); o = procs[h].start(e, *x[:4]); cnt[h] = 1
        elif h in procs: o = procs[h].call(e, x[0], x[1]); cnt[h] += 1
        else: continue
        n += 1
        for nm, a, b in (('public', o[0], x[4]), ('secret', o[1], x[5])):
            if a != b:
                df = [i for i in range(min(len(a), len(b))) if a[i] != b[i]]
                print('%s call %d: %s of process %d (its call %d): %s reply, lengths %d / %d, %d bytes differ, first at %s, last at %s' %
                      (os.path.basename(f), n, e, h, cnt[h], nm, len(a), len(b), len(df), df[:1], df[-1:])); bad += 1; procs.pop(h, None)
    if pre:
        for p in procs.values():
            if len(p.store[0]): w = p.store[0][9008:9032].view(np.uint64); w[0] = 292896; w[2] = w[1]; p.store = [p.store[0][:1000000].copy(), p.store[1][:685672 + int(w[1])].copy()]
        pickle.dump({h: p.store for h, p in procs.items()}, open('%s/%s.stores' % (sys.argv[1], g), 'wb'))
    print(g, n, 'calls,', 'equal' if not bad else 'DIFFERENT', flush=True); fail |= bad > 0
sys.exit(fail)
