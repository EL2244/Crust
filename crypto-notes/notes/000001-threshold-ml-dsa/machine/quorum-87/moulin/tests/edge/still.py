"""still.py OUT TRACE@X...: in traces that go on from ready stores (replay.py), each call of phase with an empty reply leaves both stores as they are, but for scratch and,
after the verdict 1 (no pair), the room for the challenges of this phase."""
import sys, os, struct, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); from world import *
B = CBack(sys.argv[1], inplace=True); E = 'make keygen batch leave join first step begin phase close handed free assist'.split()
for f in sys.argv[2:]:
    d, k, P, n, m, bad = open(f, 'rb').read(), 0, {}, 0, 0, 0
    for h, s in pickle.load(open('%s/pre-%s.stores' % (sys.argv[1], os.path.basename(f).split('@')[0]), 'rb')).items(): P[h] = B.proc(); P[h].store = s
    while k < len(d):
        e, h = d[k], struct.unpack_from('<I', d, k + 1)[0]; k += 5; x = []
        for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
        if e == 255: P[h] = P[struct.unpack('<I', x[0])[0]].copy()
        if e > 12: continue
        a, b = (z.copy() for z in P[h].store); bad += P[h].call(E[e], x[0], x[1])[0] != x[4]; p, s = P[h].store
        if e == 8 and not x[4]:
            n += 1; end = 85672 + int(a[9016:9024].view(np.uint64)[0])
            if B.L.reveals[:1] == [struct.pack('<Q', 1)]: m += 1; o = 24832 + 2048 * int(a[18560 + x[0][0]]); a[o:o + 1536] = p[o:o + 1536]
            bad += not (np.array_equal(a, p) and np.array_equal(b[:end], s[:end]))
    print(os.path.basename(f), n, 'empty replies,', m, 'without a pair,', bad, 'wrong'); bad and sys.exit(1)
