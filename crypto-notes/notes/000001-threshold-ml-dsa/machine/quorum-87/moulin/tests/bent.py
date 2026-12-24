"""bent.py OUT [key] [batch]: replies to the rounds of the check and of the conversion, changed in one value or moved along a line through the own entry, under valid tags and
hashes; sums, hashes and handed tags changed or swapped; close. The recorded calls are kept in READY (calls.pk) and must give the recorded messages."""
import sys, os, pickle
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *; from hand import cs, dec, enc, lenP, at, xor, P, Q
encV = lambda v: struct.pack('<II', *map(len, v)) + enc(v[0]) + b''.join(x.to_bytes(3, 'little') for x in v[1])
def vec(x, o): a, b = struct.unpack_from('<II', x, o); y = o + 8 + lenP(a); return y + 3 * b, lambda: [dec(x[o + 8:y], a), [int.from_bytes(x[u:u + 3], 'little') for u in range(y, y + 3 * b, 3)]]
flip = lambda x, o: x[:o] + bytes([x[o] ^ 1]) + x[o + 1:]
def cases(p, r, x, batch):
    """(name, entry, input, wanted reply; None: a message)"""
    me, th, key = int(p.store[0][8738]), bytes(p.store[0][9280:9344]), lambda j: bytes(p.store[1][1704 + 64 * j:][:64]); k = r - (10 if batch else 15); m = 4 if batch and r > 18 else 5
    o = a = vec(x, 0)[0]; o += 2; E = {}
    for _ in range(x[a]): e, v = vec(x, o + 1); E[x[o]] = v() if k in (2, 4, 6, 7, 12) else None; o = e
    w = o + 1 + {0: 0, 1: 64}.get(x[o], 0) + (4 + (lenP if x[o] == 3 else 3 .__mul__)(struct.unpack_from('<I', x, o + 1)[0]) if x[o] > 1 else 0); V, s, L = x[w:-64 * m - 64], x[-64 * m - 64:-64 * m], x[-64 * m:]
    def make(E2=None, s=s, h=None):
        V2 = V
        if E2 and V[22]: V2 = V[:24] + b''.join(bytes([j]) + cs(74, key(j) + th + bytes([j, me, 1 if k == 7 else 7]) + encV(E2[j]), 32) for j in E2 if j != me)
        return (x[:a + 2] + b''.join(bytes([j]) + encV(E2[j]) for j in E2) + x[o:w] if E2 else x[:w]) + V2 + s + L[:64 * me] + (h or cs(85, b'\100' + s + V2, 64)) + L[64 * me + 64:]
    def moved(z, d, l=None):
        M = Q if z else P; E2 = {j: [list(u) for u in v] for j, v in E.items()}
        for j in E2:
            for c, y in d.items():
                if c < len(E2[j][z]): E2[j][z][c] = (E2[j][z][c] + (y * (me - j) * pow(me + 1, -1, M) if l is None else j == l)) % M
        return make(E2)
    assert make() == x and (k not in (2, 4, 6, 7) or make(E) == x)
    if r in (9, 19, 25):
        h = L[64 * me:64 * me + 64]; t = cs(81, key(1) + th + bytes([1, me, 0]), 64)
        yield from [('sum, byte %d' % u, 'step', make(s=flip(s, u)), b'') for u in (0, 31, 32, 47, 48, 55, 56, 63)] + [('own hash, byte %d' % u, 'step', make(h=flip(h, u)), b'') for u in (0, 32, 48, 63)]
        yield from [(a + ' for the sum', 'step', make(s=u), b'') for a, u in (('th', th), ('hash', h), ('tag', t), ('hash of a tag', cs(83, t + th + bytes([1, me]), 64)))] + [(a + ' for the hash', 'step', make(h=u), b'') for a, u in (('sum', s), ('th', th))]
        if batch:
            G = [j for j in range(m) if j != me]; y = b''.join(cs(81, key(j) + th + bytes([j, me, 0]), 64) for j in G)
            yield from [('handed', 'handed', y, b'')] + [('handed, byte %d' % u, 'handed', flip(y, u), bytes([G[u // 64]])) for u in (0, 47, 48, 63, 64, len(y) - 1)]
        if batch and r == 9:
            rid, sec = bytes(p.store[0][9216:9280]), bytes(p.store[1][:46760]); vt = lambda a, b: cs(81, key(a + b - me) + rid + bytes([a, b, 1]), 64); y = bytes(64)
            for j in G: y = xor(y, vt(j, me))
            u = bytes(64) + sec[34472:37032] * (me < 3) + b''.join(sec[18088 + 64 * j:][:64] for j in G)
            yield 'close', 'close', b'', b''.join(vt(me, j) for j in G) + b''.join(cs(83, vt(j, me) + rid + bytes([j, me]), 64) for j in G) + xor(u, cs(82, y + rid + bytes([me, 1]), len(u)))
    tested = not (batch and k == 7 and me == 4)      # helpers get no lists in round 17
    if k in (2, 4, 6, 7) and tested:
        for z in (0, 1): yield from [('one entry off: %d, %d, %d' % (z, c, l), 'step', moved(z, {c: 1}, l), b'') for l in (1, max(set(E) - {me})) for c in range(len(E[l][z])) if c % 4 in (0, 3)]
    val = lambda: at({j + 1: E[j][0] for j in (0, 1)}, 0)
    if k == 2 and batch: v = val(); yield from [('s = %s' % u, 'step', moved(0, {12 + c: (c == u) - v[12 + c] for c in range(12)}), b'' if u is None else None) for u in (None, 8, 11)]
    if k == 6: v, M2 = val(), 3366 if batch else 338; yield from [('g2 = %d, %s' % (y, u), 'step', moved(0, {c: (y if c == 0 else c == u) - v[c] for c in range(12)}), b'' if u is None and 0 < y <= M2 else None) for y, u in ((0, None), (1, None), (47, None), (M2, None), (M2 + 1, None), *[(1, u) for u in range(1, 12, 5 if batch else 1)])]
    if k == 7 and tested: yield from [('all moved: %d' % c, 'step', moved(0, {c: 1}), None if c // 12 in ((2, 6) if batch else (0, 4)) else b'') for c in range(84 if batch else 60) if c % 4 in (0, 3)]
    if r == 27: yield from [('row moved: %d, %d' % (z, c), 'step', moved(z, {c: 1}), b'') for z, a, b in ((0, 0, 88), (1, 1024, 1110)) for c in range(a, b)] + [('one entry off: %d, %d' % u, 'step', moved(u[0], {u[1]: 1}, 1), b'') for u in ((0, 0), (0, 87), (1, 0), (1, 1109))] + [('the last entry off: %d, %d' % u, 'step', moved(u[0], {u[1]: 1}, 4), b'') for u in ((0, 0), (0, 87), (1, 0), (1, 1109))] + [('a symbol moved', 'step', moved(1, {5: 1}), None)]
if __name__ == '__main__':
    out = sys.argv[1]; B = CBack(out, inplace=True); F = os.environ['READY'] + '/calls.pk'; n = bad = 0
    if not os.path.exists(F):
        rec, c0, ids = [], CProc._c, {}
        def c1(s, e, *a): r = c0(s, e, *a); rec.append((ids.setdefault(id(s), (len(ids), s))[0], e, a, r, 0)); return r
        CProc._c = c1; W = World(B, Coord(out + '/coord.so'), seed=b'bent'); W.committee(1, 3, 1, 5, 3); fp = W.keygen(1); keep = [W.procs[0], W.procs[3]]
        assert isinstance(W.batch(1, fp, list(range(5)), 2, 4), dict); keep = [ids[id(p)][0] for p in keep + W.procs[:1] + W.procs[3:]]; CProc._c = c0; pickle.dump([x for x in rec if x[0] in keep], open(F, 'wb'))
    ps = {}
    for h, e, a, r, _ in sorted(pickle.load(open(F, 'rb')), key=lambda x: x[0]):
        if e in ('keygen', 'batch'):
            ps = {}
            if len(sys.argv) > 2 and e.replace('gen', '') not in sys.argv: continue
            ps[h] = [B.proc(), e == 'batch', 0]; o = ps[h][0].start(e, *a); c = ps[h][0].copy()
        elif h in ps:
            p = ps[h]; p[2] += 1
            for name, u, x, want in cases(p[0], p[2], a[0], p[1]) if p[2] > 2 else ():
                n += 1
                [np.copyto(y, z) for y, z in zip(c.store, p[0].store)]; y = c.call(u, x)[0]
                if len(y) <= 64 if want is None else y != want or c.store[0][0] != 6 or c.store[1].any(): bad += 1; print('FAIL', h, p[2], name, flush=True); os.environ.get('ALL') or sys.exit(1)
            o = p[0].call(e, a[0], a[1])
        else: continue
        if tuple(o) != tuple(r): sys.exit('another message: %d %s' % (h, ps[h][1:]))
    print(n, 'changed replies,', bad, 'wrong'); sys.exit(bad > 0 or not n)
