"""erased.py OUT: after the load, each round of a phase, free and notice, what is spent holds zeros and what is still held does not. Kits that a short list leaves idle are not wiped before the batch ends; the last line reports this ({False}) and does not test it."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'erased'); bad = []; n = 0; rest = set(); K, T = 32, 80
def look(B, what, nonces, kits, phases):
    """nonces, kits, phases: those that must stand; all others must be zero"""
    global n
    for P in B['procs']:
        pub, sx = P.store[0], P.store[1][75040:]; m = int(pub[6567]); y0 = 30720 + 27712 * K; t0 = y0 + 11264 * K; x0 = t0 + 1968 * T; xs = 80 + 480 * m; h = x0 + 24 * xs; z = lambda a, l: not sx[a:a + l].any()
        c = [('s-hat', z(8192, 22528)), ('hold past the sums', z(h + 64 * int(pub[6571]), 81920 - 64 * int(pub[6571]))), ('room', z(h + 81920, int(pub[6848:6856].view(np.uint64)[0]) - h - 81920))]
        for a in range(K):
            c += [('x %d' % a, z(30720 + 27712 * a, 22528)), ('y2 %d' % a, z(y0 + 11264 * a + 5120, 6144)), ('slots %d' % a, z(30720 + 27712 * a + 24576, 3136)),
                  ('u %d' % a, z(53248 + 27712 * a, 2048) != (a in nonces)), ('y1 %d' % a, z(y0 + 11264 * a, 5120) != (a in nonces))]
        for t in range(T):
            if t in kits[1]: rest.add(z(t0 + 1968 * t, 1968))
            else: c += [('kit %d side %d' % (t, s), z(t0 + 1968 * t + 984 * s, 984) != (t in kits[0])) for s in (0, 1)]
        c += [('values of phase %d' % p, z(x0 + xs * p, xs) != (p in phases)) for p in range(24)]
        n += len(c); bad.extend((what, P.who, k) for k, ok in c if not ok)
W.committee(1, 3, 1, 7); fp = W.keygen(1)
for kap, w, S in ((3, 3, list(range(7))), (2, 4, list(range(5))))[:int(os.environ.get('RUNS', 2))]:
    B = W.batch(1, fp, K, S, kap, w); pub = B['procs'][0].store[0]; V = [t for t in range(T) if pub[104704 + t] == 1]; held = set(range(K)); kit = set(V); idle = set(); ph = set(range(24))
    look(B, 'ready', held, (kit, idle), ph); i = 0
    while B['left'] and B['ph'] and i < int(os.environ.get('PHASES', 99)):
        k = (3, 2, 3, 1)[i % 4]; p = B['ph'][0]; c = sorted(B['left'])[:k]; mode = ('free', 'notice 1', 'free', 'notice 3', 'free')[i % 5]; i += 1
        def t(r, m, rep):
            if rep is None and r < 3 - (mode == 'notice 1'): look(B, 'round %d' % r, held, (kit, idle), ph)
            if rep is None and r == 3 and mode != 'notice 1': kit.difference_update(V[3 * p:3 * p + 3]); idle.update(V[3 * p + len(c):3 * p + 3]); ph.discard(p); look(B, 'chal', held, (kit, idle), ph)
            if rep and r == 1 and mode == 'notice 1': [W.call(P, 'free', bytes([B['n'] - 1, 6]) + bytes(45)) for P in B['procs']]
            if rep and r == 3 and mode == 'notice 3': rep[:] = [x[:1] + b'\6' + bytes(45) for x in rep]
        W.sign(B, b'\0\0e%d' % i, k, t); held = {x % 32 for x in B['left']}; kit.difference_update(V[3 * p:3 * p + 3]); idle.update(V[3 * p + len(c):3 * p + 3]); ph.discard(p)
        look(B, mode, held, (kit, idle), ph)
    print('kappa', kap, i, 'phases,', T - len(V), 'void kits,', n, 'places,', len(bad), 'wrong', bad[:8], flush=True)
print(n, 'places,', len(bad), 'wrong', bad[:8], '; kits that a short list leaves idle are zero:', rest); sys.exit(bool(bad))
