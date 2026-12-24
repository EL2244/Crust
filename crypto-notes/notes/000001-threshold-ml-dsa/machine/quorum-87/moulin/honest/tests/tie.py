"""tie.py COORD_SO RECORD.coord...: replies of the coordinator in C against those of coord_fn.py, byte for byte.
COORD_SO comes from mkcoord.sh; records come from tests/record.py and record2.py. Phases with false answers are skipped. ONLY=batch skips the key runs.
PLANTS: a file of changes old|new of the port, each of which must show in a phase."""
import sys, os, pickle, time, ctypes as Ct
H0 = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H0, os.path.join(H0, '..', '..', 'tests')]
from coord_fn import *
import world
from faults import KINDS
X = world.Coord(sys.argv[1]); bad = 0; tot = dict(phases=0, closed=0, unpicked=0, silent=0, wider=0, replies=0, unseal=0, free=0, bit=0, asm=0, bytes=0)
plants, quiet, b32 = {}, [], {}
for n, x in enumerate(open(os.environ.get('PLANTS', os.devnull)).read().splitlines()):
    t = open(H0 + '/coord_fn.py').read(); a, b = x.split('|'); assert t.count(a) == 1, a
    ns = {'__file__': H0 + '/coord_fn.py'}; exec(t.replace(a, b), ns); plants[n] = a + ' -> ' + b, ns['Phase']
def same(what, a, b, kind):
    global bad; tot[kind] += a is not None; tot['bytes'] += len(a or b'')
    if a != b:
        bad += 1; k = next((n for n, (x, y) in enumerate(zip(a or b'', b or b'')) if x != y), -1)
        if not quiet: print('DIFFERENT', what, 'lengths', a and len(a), b and len(b), 'first byte', k, flush=True)
def items(f):
    while True:
        try: yield pickle.load(f)
        except EOFError: return
def phase(rec, h, rs, mode, a, w, seen):
    """The sets, lk and bit of the request are read from the calls of the coordinator in C and from who answered."""
    global bad; S = rs.R.S; ph = X.l.phase_new(h, *a); calls, ans, op, asm = [{} for _ in range(5)], [Dflt({}, b'') for _ in range(5)], {}, []
    for y, end in seen:
        for i, z in zip(S, y or []):
            if z is not None and not end: ans[op.pop(i)][i] = z
        was = Ct.c_int.in_dll(X.l, 'asm_calls').value; c, o = X.wave(ph, w, y, end)
        if Ct.c_int.in_dll(X.l, 'asm_calls').value > was: asm.append((bytes((Ct.c_uint8 * 12066).in_dll(X.l, 'last_asm')), bool(ans[4])))
        for i, x in zip(S, o):
            if x: k = {'begin': 0, 'free': 4}.get(x[0]); k = 1 + x[1][1] if k is None else k; assert i not in calls[k] and (k < 4 or x[0] == 'free'); calls[k][i] = x[1]; op[i] = k
    assert c == 1; gc = X.l.phase_chal(ph); sig = X.l.phase_sig(ph, Ct.create_string_buffer(4627)); X.l.phase_free(ph)
    for n, (name, cls) in list(plants.items()):      # a planted change is dropped at its first difference or error
        keep = bad, dict(tot); quiet.append(1)
        try: compare(cls, rec, rs, mode, a, w, calls, ans, asm, gc); hit = bad > keep[0]
        except Exception: hit = True
        bad = keep[0]; tot.update(keep[1]); quiet.clear()
        if hit: del plants[n]; print('found in', mode, '|', name, flush=True)
    return compare(Phase, rec, rs, mode, a, w, calls, ans, asm, gc), sig
def compare(Phase, rec, rs, mode, a, w, calls, ans, asm, gc):
    S = rs.R.S; k, I, U, A, skip, M = a[:6]; q = Req(U + A, [num(I[e:e + 2]) for e in range(0, len(I), 2)], M, list(ans[0]), list(ans[2]), list(ans[3]), {i: x[2] for i, x in calls[3].items()}, 0)
    m = Said(*ans); F = [Phase(rs, q), Phase(rs, q._replace(bit=1))]; what = lambda *x: (rec, mode, 'phase', F[0].p) + x
    F[0].b32 = F[1].b32 = b32; F1 = Phase(rs, q._replace(X2=q.X1 if F[0].Whole() else list(ans[1]))); tot['wider'] += F1.q.X2 != q.X2      # reply 1 in C holds the tags of all opened messages
    L = F[0].picksOf((F[0] if q.X2 else F1).psiOf(m));  g = F[0].chalIxOf(m.m3) if L else None; same(what('challenge'), bytes([gc]), bytes([7 if L is None else 6 if g is None else g]), 'replies')
    for i in S:
        same(what('unseal', i), calls[1].get(i), None if F[0].Whole() or i not in q.X1 else F[0].unsealIn(m.m1, i), 'unseal')
        if L is None: continue
        same(what('reply 1', i), calls[2].get(i), F1.reply1(m.m1, m.m0, i) if i in F1.q.X2 else None, 'replies')
        same(what('reply 2', i), calls[3].get(i), F[0].reply2(m.m2, i) if i in q.X2 else None, 'replies')
        if i in q.X3: same(what('free', i), calls[4][i], F[calls[4][i][2]].freeIn(m.m3, i), 'free'); tot['bit'] += calls[4][i][2]
    same(what('Assemble ran'), bytes([bool(asm)]), bytes([g is not None]), 'replies')
    for x, bit in asm: same(what('asm', bit), x, F[bit].asmIn(m, g, L[g]), 'asm')
    tot['phases'] += 1; tot['closed'] += g is None and L is not None; tot['unpicked'] += L is None; tot['silent'] += len(q.X3) < w; return '-' if g is None else str(g)
for rec in sys.argv[2:]:
    h = None; out = []; t0 = time.time(); was = dict(tot)
    for x in items(open(rec, 'rb')):
        if x[0] == 'new': skip = os.environ.get('ONLY', x[1]) != x[1]
        if skip: continue
        if x[0] == 'new':
            if h: assert n == rounds(R); X.l.coord_free(h)
            part, a = x[1:3]; kind, f, f2, K, kap, nS, nN, pl, task, tn, pk, salts = a; pl = list(pl); n = 0
            R = Par({1: 'keygen', 3: 'reshare', 4: 'batch'}[kind], K, f, f2, pl[:nS], pl[nS:], kap)
            h = X.l.coord_new(*a); kind != 4 or X.l.coord_quorum(h, *x[3]); rs = RS(R, task, pk[:32], [salts[:64], salts[64:]])
        elif x[0] == 'round':
            n += 1; c, rep, _ = X.round(h, x[1]); assert c == 0, (part, n, c)
            mine = rs.coord(n, Dflt({i: y or b'' for i, y in zip(pl, x[1])}, b''))
            for j, y in zip(pl, rep):
                if y is not None or j in mine: same((rec, part, 'round', n, 'place', j), y, mine.get(j), 'replies')
        elif x[0] == 'ready':
            a, keep = world.bufs(x[3][:nS]); assert n == rounds(R) and X.l.coord_ready(h, a, Ct.byref(world.Findings())) == 0; rs.ready(pk)
            same((rec, 'phase numbers'), bytes([X.l.coord_phases(h)]), bytes([min(24, len(R.valid(rs.cs)) // 3)]), 'replies')
        elif x[1] not in KINDS: out.append(phase(rec, h, rs, *x[1:]))
    assert n == rounds(R); X.l.coord_free(h)
    print(os.path.basename(rec), 'challenges', ''.join(g for g, _ in out), 'signatures', sum(s for _, s in out), {k: tot[k] - was[k] for k in tot}, '%d s' % (time.time() - t0), flush=True)
print('compared', tot, 'different', bad, 'plants not found', [x for x, _ in plants.values()]); sys.exit(bad > 0 or bool(plants))
