"""drive.py OUT [T f N b]: the printed parties with coord_fn.py as their coordinator, through a key generation, a batch and, from the same ready stores,
phases with silent holders. The coordinator in C (OUT/coord.so) only says when a key generation must start again. PY=1: the parties are ref/moulin.py."""
import sys, os, threading
H0 = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H0, os.path.join(H0, '..', '..', 'tests')]
from coord_fn import *
import world
out = sys.argv[1]; T, f, N, b0 = map(int, sys.argv[2:6] or (3, 1, 5, 3)); new = []
class W2(world.World):
    same = []
    def run(s, h, procs, msgs, tamper=None):
        kind, f1, f2, K, kap, nS, nN, pl, task, tn, pk, salts = new[-1]; pl = list(pl)
        s.rs = RS(Par({1: 'keygen', 4: 'batch'}[kind], K, f1, f2, pl[:nS], pl[nS:], kap), task, pk[:32], [salts[:64], salts[64:]])
        def own(n, m, rep):
            if rep is not None: x = s.rs.coord(n, Dflt({i: y or b'' for i, y in zip(pl, m)}, b'')); x = [x.get(i) for i in pl]; s.same.append(x == rep); rep[:] = x
        return world.World.run(s, h, procs, msgs, own)
def main():
    X = world.Coord(out + '/coord.so'); real = X.l; B = world.CBack(out, inplace=True); bad = 0
    class Wrap:
        def __getattr__(s, k): return (lambda *a: (new.append(a), real.coord_new(*a))[1]) if k == 'coord_new' else getattr(real, k)
    X.l = Wrap(); W = W2(__import__('moulin').Backend() if os.environ.get('PY') else B, X, seed=b'drive'); W.committee(1, T, f, N, b0)
    Y = W.batch(1, W.keygen(1), list(range(N))); assert isinstance(Y, dict), Y
    rs, S, t, d = W.rs, Y['W'], Y['t'], 2 * f + 1; rs.ready(Y['pk']); nph = min(24, len(rs.R.valid(rs.cs)) // 3); print('ready: t', t, 'phases', nph, 'rounds', len(W.same), 'as in C', sum(W.same), flush=True)
    rot = lambda n, k: sorted(S[(n + u) % N] for u in range(k))
    spread = lambda n, X, k: {i: sum(1 << g for g in range(2 * k) if (X.index(i) + g + n) % len(X) <= f) if i in X else 0 for i in S}
    one = lambda n, X, k: {i: 4 ** k - 1 if i == X[n % len(X)] else 0 for i in S}; no = lambda n, X, k: dict.fromkeys(S, 0)
    modes = {      # U, A, X1, X2, X3, lk, bit; the sets turn with the phase
        'all': lambda n: (S, S, S, S, S, spread, 0),
        'all, T approve': lambda n: (S, rot(n, T), S, S, S, spread, 0),
        'one silent, in U': lambda n: (S, S) + (rot(n, N - 1),) * 3 + (spread, 0),
        'one silent, not in U': lambda n: (rot(n, N - 1), S) + (rot(n, N - 1),) * 3 + (spread, 0),
        't answer, all in U': lambda n: (S, rot(n, T)) + (rot(n, t),) * 3 + (spread, 0),
        'U smaller than X1': lambda n: (rot(n, t), rot(n, T), S, S, S, spread, 0),
        '2f + 1 after message 1': lambda n: (S, S, S, rot(n, d), rot(n, d), spread, 0),
        '2f + 1 after message 2': lambda n: (S, S, S, S, rot(n, d), spread, 0),
        'encrypted responses by bit': lambda n: (S, S, S, S, S, no, 1),
        'unseal, falling sets, one encrypted response and bit': lambda n: (S, S, rot(n, t), rot(n, max(t - 1, d)), rot(n, d)[::-1], one, 1)}
    for at0, (mode, how) in enumerate(modes.items()):
        P1 = {i: p.copy() for i, p in zip(S, Y['procs'])}; has = {c: S for c in range(32)}; n = sigs = refused = back = 0; chals = ''
        while n < min(nph, int(os.environ.get('PHASES', 8))):
            U, A, X1, X2, X3, lk, bit = how(n); c = sorted((x for x in has if set(X1) <= set(has[x])), key=lambda x: (x < 32, x))[:(3, 2, 3, 1)[n % 4]]
            if not c: break
            c.sort(); back += c[-1] > 31; M = b'\0\0m%d.%d' % (at0, n); F = Phase(rs, Req(world.mask(U) + world.mask(A), c + [1024 + (n + 7 * at0) % nph], M, X1, X2, X3, lk(n, X3, len(c)), bit))
            m = F.drive(lambda i, e, x, y: W.call(P1[i], e, x, y)); g = F.chalIxOf(m.m3); L = F.picksOf(F.psiOf(m)); n += 1; chals += '-' if g is None else str(g)
            ok = all(m.m1[i] for i in X1) and all(len(m.m0[i]) == 80 * (not F.Whole()) for i in X2) and all(m.m2[i] for i in X2) and all(m.m3[i] for i in X3)
            for x in c: del has[x]
            if ok and g is not None:
                ok = all(F.unlock(m, i, g)[:64] == bytes(64) for i in F.lockers(g)) and all(len(m.m4[i]) == 3904 * bit for i in X3)
                sig = B.L.entry(B.name('asm'), [np.zeros(0, np.uint8)] * 2, F.asmIn(m, g, L[g]), M)[0]
                if sig: ok = ok and world.verify(Y['pk'], M, sig); sigs += 1
                else: refused += 1
                for x in c[g // 2 + 1:]: has[x + 32] = X3
            if not ok: bad += 1; print('FAILED', mode, 'phase', n - 1, [{i: len(y) for i, y in x.items()} for x in m], flush=True)
        print(mode, '| phases', n, 'chals', chals, 'signatures', sigs, 'refused by Assemble', refused, 'with reclaimed items', back, flush=True)
    print('failed', bad, flush=True); os._exit(bad > 0)
threading.stack_size(64 << 20); th = threading.Thread(target=main); th.start(); th.join(); sys.exit(1)
