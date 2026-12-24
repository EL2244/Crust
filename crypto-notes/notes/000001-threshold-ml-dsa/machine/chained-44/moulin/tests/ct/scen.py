"""scen.py OUT SCEN: scenarios for the runner (calls.h). A scenario is the life of one process in an honest run (A), the same process of another run (B, whose
secrets take the place of those of A in traces), and side calls on damaged replies, after which the store is put back."""
import sys, os, struct, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/..'); from world import *
out, S = sys.argv[1:3]; os.makedirs(S, exist_ok=True); R = random.Random(5)
class P(CProc):
    def _c(s, e, *a): s.__dict__.setdefault('calls', []).append((e, *map(bytes, a))); return super()._c(e, *a)
class B(CBack):
    def proc(s): p = P(s); s.made = p; return p
back = B(out, inplace=True)
def put(name, a, b=None, side=3, tail=()):
    "flags: 1 keep the store, 2 put it back, 4 side call"
    blob = lambda c: b''.join(struct.pack('<Q', len(x)) + x for x in c); rows = []
    for k, c in enumerate(a.calls):
        if c[0] in ('first', 'step', 'phase', 'begin', 'free') and len(c[1]) > 1:
            n = len(c[1]); m = 64 * a.N; offs = [n - m - 1, n - m - 49, n - 1 - 64 * R.randrange(a.N), 9, R.randrange(n), R.randrange(n), n - m + 64 * a.i]
            for j, o in enumerate(R.sample(offs, side if c[0] != 'step' or name[:6] != 'packed' else 1) if c[0] not in ('begin', 'free') else [0] if c[0] == 'begin' else [1, 20]):
                x = bytearray(c[1]); x[o % n] ^= 1 << R.randrange(8); rows.append((5 if j == 0 else 6, (c[0], bytes(x), *c[2:]), None))
                if k + 1 < len(a.calls) and a.calls[k + 1][0] in ('begin', 'phase', 'free'): rows += [(4, d, None) for d in a.calls[k + 1:k + 3]]
            if side and (name[:6] != 'packed' or len(c[1]) < 100000): rows.append((6, (c[0], c[1][:-1], *c[2:]), None))
            for t in tail:
                if c[0] == 'step' and k == t[0]: rows.append((6, t[1], None))
        rows.append((2 if rows and rows[-1][0] & 4 else 0, c, b.calls[k] if b else None))
    with open(f'{S}/{name}.sc', 'wb') as f:
        f.write(struct.pack('<QQQ', a.store[0].size, a.store[1].size, len(rows)))
        for fl, c, d in rows: f.write(struct.pack('<Q32s', fl | 8 * bool(d), back.name(c[0]).encode()) + blob(c[1:]) + (blob(d[1:]) if d else b''))
    print(name, len(a.calls), 'calls,', len(rows) - len(a.calls), 'side calls, store', a.store[0].size, a.store[1].size, 'time %.2f s' % a.time, flush=True)
def life(seed):
    W = World(back, Coord(out + '/coord.so'), seed=seed); L = {}
    def keep(n, N, *who):
        for i in who: L[f'{n}-{i}'] = p = W.procs[i]; p.N, p.i = N, i
    W.committee(1, 3, 1, 5); L['make'] = back.made; back.made.N = back.made.i = 0; fp = W.keygen(1); keep('keygen5', 5, 0, 4)
    W.committee(2, 3, 1, 3); f3 = W.keygen(2); keep('keygen3', 3, 1)
    b = W.batch(1, fp, 32, list(range(5)), 2, 4); keep('packed5', 5, 0, 3, 4); W.sign(b, b'\0\0one', 3)
    W.sign(b, b'\0\0two', 1, lambda r, m, x: [W.call(p, 'free', bytes([1, 6]) + bytes(45)) for p in b['procs']] if r == 1 and x else None)      # a notice
    W.sign(b, b'\0\0three', 2); W.sign(b, b'\0\0four', 3); W.r.l.coord_free(b['h'])
    W.committee(3, 3, 1, 4); W.reshare(1, 3, fp, [1, 2, 4]); keep('reshare', 7, 0, 4)
    return L
A = life(b'a0'); shape = lambda p: [c[0] for c in p.calls]; todo = {n for n in A if n.startswith(tuple(sys.argv[3:]) or '')}
for k in range(1, 9):
    Bs = life(b'b%d' % k)
    for n in sorted(todo):
        if shape(A[n]) == shape(Bs[n]) or k == 8:
            tail = [(j, c) for j in (3, 8, 13) for c in (('close', b'', b'', b'', b''), ('handed', R.randbytes(48 * 4), b'', b'', b''))] if n[:6] == 'packed' else ()
            put(n, A[n], Bs[n] if shape(A[n]) == shape(Bs[n]) else None, tail=tail); todo.discard(n)
    if not todo: break
