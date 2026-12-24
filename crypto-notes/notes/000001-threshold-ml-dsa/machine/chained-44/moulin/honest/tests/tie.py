"""tie.py COORD_SO RECORD.coord...: replies of the coordinator in C against those of coord_fn.py, byte for byte.
COORD_SO comes from mkcoord.sh; records come from tests/record.py."""
import sys, os, pickle, time, ctypes as Ct
H0 = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H0, os.path.join(H0, '..', '..', 'tests')]
from coord_fn import *
import world
X = world.Coord(sys.argv[1]); bad = 0; tot = dict(replies=0, free=0, asm=0, bytes=0)
def same(what, a, b, kind):
    global bad; tot[kind] += 1; tot['bytes'] += len(a or b'')
    if a != b:
        bad += 1; k = next((n for n, (x, y) in enumerate(zip(a or b'', b or b'')) if x != y), -1)
        print('DIFFERENT', what, 'lengths', a and len(a), b and len(b), 'first byte', k, flush=True)
for rec in sys.argv[2:]:
    D = pickle.load(open(rec, 'rb'))
    for part, a, msgs in D['coord']:
        t0 = time.time(); kind, f, f2, K, kap, nS, nN, pl, task, tn, pk, salts = a; pl = list(pl)
        R = Par({1: 'keygen', 3: 'reshare', 4: 'batch'}[kind], K, f, f2, pl[:nS], pl[nS:], kap); assert len(msgs) == rounds(R)
        h = X.l.coord_new(*a); rs = RS(R, task, pk[:32], [salts[:64], salts[64:]])
        for n, m in enumerate(msgs, 1):
            c, rep, _ = X.round(h, m); assert c == 0, (part, n, c)
            mine = rs.coord(n, Dflt({i: x or b'' for i, x in zip(pl, m)}, b''))
            for j, x in zip(pl, rep): 
                if x is not None or j in mine: same((rec, part, 'round', n, 'place', j), x, mine.get(j), 'replies')
        if kind == 4:
            wh = readLongQ(f, R.S, {i: rs.last[i]['ent'][1] for i in R.S}, 1024 * K); out = []
            for t, (I, M, ms) in enumerate(D['phases']):
                ph = X.l.phase_new(h, t, len(I) // 2 - 1, I, M, len(M)); F = Phase(rs, pk, wh, t, [num(I[k:k + 2]) for k in range(0, len(I), 2)], M)
                b = [dict(zip(R.S, x)) for x in ms]; psi = F.psiOf(b[0]); L = F.picksOf(psi)
                for n, x in enumerate(ms, 1):
                    calls = Ct.c_int.in_dll(X.l, 'asm_calls').value; c, rep, sig = X.phase(ph, x)
                    mine = (F.reply1, F.reply2, F.freeIn)[n - 1](b[n - 1])
                    for j, y in zip(R.S, rep): same((rec, 'phase', t, 'round', n, 'place', j), y, mine[j], 'free' if n == 3 else 'replies')
                    if n == 1: same((rec, 'phase', t, 'pair'), bytes([c == 2]), bytes([L is None]), 'replies')
                    if n == 3:
                        g = F.chalIxOf(b[2]); ran = Ct.c_int.in_dll(X.l, 'asm_calls').value > calls; out.append((g, len(sig)))
                        got = bytes((Ct.c_uint8 * 6434).in_dll(X.l, 'last_asm')) if ran else None
                        if ran or g is not None: same((rec, 'phase', t, 'asm'), got, None if g is None else F.asmIn(psi, b[2], g, L[g]), 'asm')
                X.l.phase_free(ph)
            print(' phases', len(D['phases']), 'chals', ''.join('-' if g is None else str(g) for g, _ in out), 'signatures', sum(s for _, s in out))
        X.l.coord_free(h); print(os.path.basename(rec), part, 'rounds', len(msgs), '%d s' % (time.time() - t0), flush=True)
print('compared', tot, 'different', bad); sys.exit(bad > 0)
