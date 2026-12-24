"""erased.py OUT: after each message, failed reply, check, free and notice, also with phases side by side, what is spent holds zeros and what is still held does not;
helpers are wiped; no share, key, late value or sum stands in the public part, and no key or late value in the secret part."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; from hand import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'erased'); bad = []; n = 0; K = 32; t0 = 38912 + 51264 * K; x0 = t0 + 1968 * 80; h0 = x0 + 1920; LV = {}
def found(p, s):
    """values of s that stand in the bytes p as words of 8 bytes, or two in a row in 5 bytes each or packed in 9"""
    a = np.concatenate([p, np.zeros(16, np.uint8)]); w = lambda k: np.lib.stride_tricks.sliding_window_view(a[k:], 8)[:p.size].copy().view(np.uint64)[:, 0]; u = np.uint64; m = u((1 << 34) - 1); w0 = w(0)
    s = np.sort(s); isin = lambda v: s[np.minimum(np.searchsorted(s, v), s.size - 1)] == v; k = np.nonzero(w0 & m)[0]; k = k[isin(w0[k] & m)]
    return int((isin(w0[k]) | isin(w(1)[k] >> u(26) & m) | isin(w(5)[k] & u((1 << 40) - 1))).sum())
def look(B, x, what, nonces, kits, seeds):
    global n
    for i, p in x.P.items():
        pub, sx = p.store[0], p.store[1][85672:]; z = lambda a, l: not sx[a:a + l].any(); st = lambda a, l, on: sx[a:a + l].view(np.uint64).any() if on else z(a, l); r = parts(p)
        sh = np.concatenate([p.store[1][46760:78504], sx[8192:h0]]).view(np.uint64); sh = sh[(sh >> 28 > 0) & (sh >> 34 == 0)]
        if (i, x.p) not in LV: LV[i, x.p] = np.array([v for v in [v for k in x.G(i) for o in ((i, k), (k, i)) for v in B.late(*o, x.p, 7680, 120)] + [v for j in range(3) for o in (0, 1, -1) for v in B.K(i, x.p, j, o)] if v >> 28], np.uint64)
        lv = LV[i, x.p]
        shown = np.concatenate([pub[17408:108800], pub[r[2][1]:r[2][2]]]); hid = np.concatenate([sx[:8192], sx[h0:h0 + 110592], p.store[1][r[3][1]:r[3][2]]])
        c = [('s-hat', z(8192, 30720)), ('hold past the sums', z(h0 + 64 * 24, 110592 - 64 * 24)), ('pub', found(shown, np.concatenate([sh, lv])) == 0), ('late values kept', found(hid, lv) == 0), ('shares in the scratch', found(hid, sh) == 0),
             ('sum in pub', what != 'message 1' or x.true[i] not in bytes(shown))]
        for a in range(K): c += [('x %d' % a, z(38912 + 35904 * a, 30720)), ('y2 %d' % a, z(46080 + 35904 * K + 15360 * a, 8192)), ('slots %d' % a, z(71680 + 35904 * a, 3136)),
                                 ('u %d' % a, st(69632 + 35904 * a, 2048, a in nonces)), ('y1 %d' % a, st(38912 + 35904 * K + 15360 * a, 7168, a in nonces))]
        c += [('side %d, %d' % (u, o), st(t0 + 984 * u + o, l, u // 2 in kits)) for u in range(160) for o, l in ((0, 8), (8, 968), (976, 8))] + [('seed %d, %d' % (q, e), st(x0 + 80 * q + 8 * e, 8, q in seeds)) for q in range(24) for e in range(10)]
        n += len(c); bad.extend((what, i, k) for k, ok in c if not ok); bad and os.environ.get('FIRST') and sys.exit(1)
B = ready(W, 1, (2, 1, 5, 2), list(range(5)), 2, 4); V = B.valid; bad += [('helper', 4, '') for h in W.procs[4:] if state(h) != 6 or h.store[1].any()]
held, kit, seeds, left, ps, i = set(range(K)), set(V), set(range(24)), list(range(K)), list(range(min(24, len(V) // 3))), 0
def one(inner):
    global i
    k = (3, 1, 3, 2)[i % 4]; mode = (0, 1, 0, 3, 0, 2, 0)[i % 7]; nest = (2, 0, 3, 0, 1, 0, 0)[i % 7] * (not inner); q = ps.pop(-(i % 2)); left.sort(); I = left[:k]; del left[:k]; i += 1
    x = Phase(B, B.P, b'\0\0e%d' % i, I, q, A=B.H[i % 2:][:3]); see = lambda what: look(B, x, what, held, kit, seeds)
    def spent(): kit.difference_update(V[3 * q:3 * q + len(I)]); seeds.discard(q)
    for r in (1, 2, 3):
        if r == 1: x.begin(); x.unseal(); x.true = dict(x.sum); see('message 1'); [x.call(j, 'phase', x.slots(j)) for j in B.H]
        elif r == 2 and not x.one(): mode = 2
        elif r == 3: x.two(lk=i % 4 ** len(I)); x.rows(); spent(); see('message 3'); [x.call(j, 'phase', bytes([q, 3, 0]) + enc([1] * 33)) for j in B.H]
        if r < 3 and x.e[r]: [x.call(j, 'phase', x.reply(r, j, l=[])) for j in B.H]
        see('step %d' % r)
        if r == nest and left and ps: one(1)
        if r == mode: x.chal = 6; break
    for j in B.H: x.call(j, 'free', x.freeing(j, i % 2))
    left.extend(x.back()); held.difference_update(c % 32 for c in I if c + 32 not in left); spent(); see('free at challenge %d' % x.chal)
while left and ps and i < int(os.environ.get('PHASES', 12)): one(0)
v = [int(y) for y in next(iter(LV.values()))[:2]]      # control: the search sees each form
bad += [('control', 0, k) for k, y in enumerate((struct.pack('<Q', v[0]), enc(v), b''.join(a.to_bytes(5, 'little') for a in v))) if not found(np.frombuffer(b'\7' * 3 + y + b'\7', np.uint8), np.array(v, np.uint64))]
bad += [('kit 0 is void: take another seed', 0, '')] * bool(V[0])
print(i, 'phases,', n, 'places,', len(bad), 'wrong', sorted(set(bad))[:12]); sys.exit(bool(bad))
