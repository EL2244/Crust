"""Committees, stored shares, processes and runs, on a backend for parties (C entries or ref/moulin.py) and the coordinator in C."""
import ctypes as C, hashlib, os, struct, time, numpy as np
from cproc import Lib
NAMES = 'make keygen batch leave join first step begin phase close handed free'.split()
class Buf(C.Structure): _fields_ = [('p', C.c_void_p), ('n', C.c_uint64)]
libc = C.CDLL(None); libc.free.argtypes = [C.c_void_p]
class Findings(C.Structure):
    _fields_ = [(k, C.c_int) for k in ('nc', 'np', 'ns', 'open')] + [('cheat', C.c_uint8 * 256), ('pair', C.c_uint8 * 2048), ('silent', C.c_uint8 * 256)]
    def show(s): return dict(cheat=sorted(s.cheat[:s.nc]), pairs=sorted({tuple(sorted(s.pair[2 * i:2 * i + 2])) for i in range(s.np)}), silent=list(s.silent[:s.ns]), open=s.open)
class Chooser(C.Structure): _fields_ = [(k, C.c_int) for k in ('N', 'T', 'f', 'nd', 'nl')] + [('id', C.c_uint8 * 128), ('late', C.c_uint8 * 128), ('disp', C.c_uint8 * 8192)]
def bufs(l): keep = [C.create_string_buffer(x or b'', len(x or b'') + 1) for x in l]; return (Buf * 256)(*[Buf(C.cast(k, C.c_void_p) if x is not None else None, len(x or b'')) for k, x in zip(keep, l)]), keep
class Coord:
    def __init__(s, so):
        l = s.l = C.CDLL(so); V = C.c_void_p
        l.coord_new.restype = V; l.phase_new.restype = V; l.task_bytes.restype = C.c_size_t
        l.coord_new.argtypes = [C.c_int] * 7 + [C.c_char_p, C.c_char_p, C.c_size_t, C.c_char_p, C.c_char_p]
        l.coord_round.argtypes = [V, V, V, V]; l.coord_free.argtypes = l.phase_free.argtypes = l.coord_rounds.argtypes = l.coord_phases.argtypes = [V]
        l.coord_sends.argtypes = [V, C.c_int]; l.phase_new.argtypes = [V, C.c_int, C.c_int, C.c_char_p, C.c_char_p, C.c_size_t]
        l.coord_keep.argtypes = [V]; l.coord_failed.argtypes = l.coord_handed.argtypes = [V, V, V, V]; l.coord_replay.argtypes = [V, V, V]; l.note.argtypes = [V, V]; l.choose.argtypes = [V, C.c_int, C.c_char_p]
        l.phase_round.argtypes = [V, V, V, C.c_char_p, V]; s.time = 0
    def _go(s, f, msgs):
        m = len(msgs); keep = [C.create_string_buffer(x or b'', len(x or b'') + 1) for x in msgs]
        a = (Buf * 256)(*[Buf(C.cast(k, C.c_void_p), len(x or b'')) for k, x in zip(keep, msgs)]); r = (Buf * 256)()
        t = time.thread_time(); code = f(a, r); s.time += time.thread_time() - t; out = []
        for j in range(m):
            out.append(C.string_at(r[j].p, r[j].n) if r[j].p else None); libc.free(r[j].p)
        return code, out
    def round(s, h, msgs): b = C.c_int(); c, o = s._go(lambda a, r: s.l.coord_round(h, a, r, C.byref(b)), msgs); return c, o, b.value
    def phase(s, h, msgs):
        sig = C.create_string_buffer(2420 * 32); n = C.c_int(); c, o = s._go(lambda a, r: s.l.phase_round(h, a, r, sig, C.byref(n)), msgs)
        return c, o, [sig.raw[2420 * i:2420 * i + 2420] for i in range(n.value)]
def task(kind, K, kap, w, d, d2, S, name=None, pk=None, t=None, committee=None):
    x = bytes([kind, K, kap, w]) + struct.pack('<QQ', d, d2) + bytes([len(S)] + list(S))
    x += b'\1' + name + b'\1' + pk[:32] + t if name else b'\0\0'
    return x + (hashlib.shake_256(b'\xff' + committee).digest(64) if committee else b'')
class CProc:
    """a process on printed entries; sizes(e, inp, msg) gives the lengths of the store"""
    def __init__(s, B): s.B, s.store, s.time = B, None, 0
    def start(s, e, inp, msg, priv, coins):
        a, b = s.B.sizes(e, inp, msg); s.store = [np.zeros(a, np.uint8), np.zeros(b, np.uint8)]; return s._c(e, inp, msg, priv, coins)
    def call(s, e, inp, msg=b''): return s._c(e, inp, msg, b'', b'')
    def _c(s, e, *a): r = s.B.L.entry(s.B.name(e), s.store, *a, inplace=s.B.inplace); s.time += s.B.L.time; s.last = s.B.L.time; assert s.B.L.replies == 1, e; return r
    def copy(s): p = CProc(s.B); p.who = getattr(s, 'who', None); p.store = [x.copy() for x in s.store]; return p
class CBack:
    def __init__(s, out, pre='j_', inplace=False): s.L, s.pre, s.inplace = Lib(out), pre, inplace; s.Z = Lib(out, 'size.so') if os.path.exists(out + '/size.so') else s.L
    def proc(s): return CProc(s)
    def name(s, e): return next(n for n in (e, 'j_' + e + 'e', 'j_' + e) if s.L.l.lib_find(n.encode()) >= 0 and (n != 'j_leave'))
    def sizes(s, e, inp, msg):
        if e == 'make': return 0, 0
        hd = np.zeros(608, np.uint8); res = np.zeros(4, np.uint64); g = lambda b, i: b[i] if i < len(b) else 0
        if e == 'keygen': hd[[1, 3, 7]] = 1, g(msg, 1194), g(msg, 1195)
        elif e == 'batch':
            K, kap, w, m = (g(inp, 64 + i) for i in range(4)); hd[[1, 3, 5, 6, 7, 8]] = (4 if kap else 2), g(msg, 5641), K, kap, (w if kap else m), (max(m - w, 0) if kap else 0)
        elif e == 'leave': hd[[1, 3, 4, 7, 8]] = 3, g(msg, 5641), g(msg, 5653), g(inp, 67), g(msg, 5654)
        else: N = g(msg, 1195); hd[[1, 3, 4, 7, 8]] = 3, g(msg, 1196 + 1184 * N + 9), g(msg, 1194), g(inp, 67), N
        if hd[3] == 0 or hd[1] == 2 or hd[5] not in (0, 32) or hd[7] < 2 * hd[3] + 1 or (hd[1] == 4 and (hd[6] < 2 or not hd[5] or int(hd[7]) + hd[8] < 2 * (int(hd[3]) + hd[6]) - 1)): return 700000, 700000
        s.Z.proc('j_size' if s.Z.l.lib_find(b'j_size') >= 0 else 'j_xsize', [], [res, hd]); a, b, c = (int(x) for x in res[:3])
        return 568480 + a + c, 387872 + {1: 61116, 3: 29696}.get(int(hd[1]), 1216256 + 24 * (80 + 480 * int(hd[7]))) + b + c
class World:
    def __init__(s, back, coord, seed=b'', log=None): s.b, s.r, s.seed, s.n, s.com, s.ek, s.sk, s.files, s.log, s.sent = back, coord, seed, 0, {}, {}, {}, {}, log, {}
    def rnd(s, n): s.n += 1; return hashlib.shake_256(s.seed + struct.pack('<Q', s.n)).digest(n)
    def committee(s, d, T, f, N):
        s.com[d] = (T, f, N)
        for i in range(N): s.ek[d, i], s.sk[d, i] = s.b.proc().start('make', b'', b'', b'', s.rnd(128))
    def description(s, d): T, f, N = s.com[d]; return struct.pack('<Q', d) + bytes([T, f, N]) + b''.join(s.ek[d, i] for i in range(N))
    def start(s, p, e, other, inp, coins=None):
        fl = next((x for x in s.files.get(p, []) if x[0][:64] == inp[:64]), None)
        add = {'keygen': lambda: (bytes([p[1]]) + s.description(p[0]), b''), 'batch': lambda: fl, 'leave': lambda: (fl[0] + s.description(other), fl[1]),
               'join': lambda: (bytes([p[1]]) + s.description(p[0]) + s.description(other), b'')}[e]()
        P = s.b.proc(); P.who = p; return P, P.start(e, inp, s.ek[p] + add[0], s.sk[p] + add[1], coins or s.rnd(64) + struct.pack('<Q', 1))[0]
    def call(s, P, e, inp, msg=b''):
        o, x = P.call(e, inp, msg)
        if x: s.files.setdefault(P.who, []).insert(0, (o[:4460], x)); o = o[4460:]
        return o
    def run(s, h, procs, msgs, tamper=None):
        """all rounds; tamper(round, msgs, replies) may change them. Result: None, or (round, code, blame)"""
        s.h = h; s.up = [len(m) for m in msgs]; s.down = [0] * len(msgs)
        for n in range(1, s.r.l.coord_rounds(h) + 1):
            if tamper: tamper(n, msgs, None)
            c, rep, bl = s.r.round(h, msgs)
            if c:
                if s.judge: s.found = s.identify(h, procs, msgs, tamper)
                return n, c, bl
            if tamper: tamper(n, msgs, rep)
            msgs = [s.call(P, 'first' if n == 1 else 'step', x) if x is not None else None for P, x in zip(procs, rep)]
            for j, (m, x) in enumerate(zip(msgs, rep)): s.up[j] += len(m or b''); s.down[j] += len(x or b'')
            if s.log: s.log(n + 1, procs, msgs)
        s.last = msgs
    judge = False
    def identify(s, h, procs, msgs, tamper):
        """after a failed round of a batch: handed tags or disclosures, and the findings; tamper sees the answers as round 98 or 99"""
        F = Findings(); how, rep = s.r._go(lambda a, r: s.r.l.coord_failed(h, a, r, C.byref(F)), msgs)
        if how:
            ans = [s.call(P, 'close', b'') if how == 1 else s.call(P, 'handed', x) if x else None for P, x in zip(procs, rep)]
            if tamper: tamper(100 - how, ans, None)
            a, k = bufs(ans); t = time.time()
            if how == 1: s.r.l.coord_replay(h, a, C.byref(F))
            else: b, k2 = bufs(rep); s.r.l.coord_handed(h, b, a, C.byref(F))
            s.judged = time.time() - t
        return F
    def keygen(s, d, tamper=None):
        T, f, N = s.com[d]
        while True:
            pm = [s.start((d, i), 'keygen', d, b'') for i in range(N)]; tk = task(15, 0, 0, 0, d, d, range(N), committee=s.description(d))
            h = s.r.l.coord_new(1, f, f, 0, 0, N, 0, bytes(range(N)), tk, len(tk), b'', s.rnd(128)); s.procs = [x[0] for x in pm]
            e = s.run(h, s.procs, [x[1] for x in pm], tamper); s.r.l.coord_free(h)
            if e is None: return s.files[d, 0][0][0]
            if tamper or e[0] not in (11, 28): return e
    def batch(s, d, fp, K, S, kap=0, w=0, tamper=None):
        T, f, N = s.com[d]; name, pk, t = fp[:64], fp[64:1376], fp[1376:4448]; inp = name + bytes([K, kap, w, len(S)] + S)
        pm = [s.start((d, i), 'batch', d, inp) for i in S]; tk = task(16, K, kap, w, d, d, S, name, pk, t); nS = w or len(S)
        h = s.r.l.coord_new(4 if kap else 2, f, f, K, kap, nS, len(S) - nS, bytes(S), tk, len(tk), pk, s.rnd(128)); s.procs = [x[0] for x in pm]
        if s.judge: s.r.l.coord_keep(h)
        e = s.run(h, s.procs, [x[1] for x in pm], tamper)
        return e or dict(h=h, procs=s.procs[:nS], pk=pk, left=list(range(K)), ph=list(range(s.r.l.coord_phases(h))), n=0)
    def sign(s, B, M, k=3, tamper=None, free=True):
        """one phase on the k least items; tamper(round, msgs, replies); round 3 has the inputs of free as replies. Result: None, or the list of signatures"""
        c = sorted(B['left'])[:k]; B['left'] = [x for x in B['left'] if x not in c]; I = b''.join(struct.pack('<H', x) for x in c + [1024 + B['ph'].pop(0)])
        ph = s.r.l.phase_new(B['h'], B['n'], len(c), I, M, len(M)); B['n'] += 1; s.I = I
        msgs = [s.call(P, 'begin', I, M) for P in B['procs']]; s.pup = [len(m) for m in msgs]; s.pdown = [len(I) + len(M)] * len(msgs); sigs = []
        for n in range(1, 4):
            if tamper: tamper(n, msgs, None)
            r, rep, sigs = s.r.phase(ph, msgs)
            if r == -1: break
            if tamper: tamper(n, msgs, rep)
            for j, x in enumerate(rep): s.pdown[j] += len(x)
            if r == 1:
                s.freed = rep; s.chal = rep[0][1]; s.pos = s.chal // 2
                if free:
                    for P, x in zip(B['procs'], rep): s.call(P, 'free', x)
                    B['left'] += [x + 32 for x in c[s.pos + 1:]]
                break
            msgs = [s.call(P, 'phase', x) for P, x in zip(B['procs'], rep)]
            for j, m in enumerate(msgs): s.pup[j] += len(m)
            if r == 2:
                if any(msgs): r = -1
                break
        s.r.l.phase_free(ph); s.rounds = n; return None if r == -1 else sigs
    def reshare(s, d, d2, fp, S, tamper=None):
        (T, f, N), (T2, f2, N2) = s.com[d], s.com[d2]; name, pk, t = fp[:64], fp[64:1376], fp[1376:4448]; inp = name + bytes([0, 0, 0, len(S)] + S) + pk + t
        pm = [s.start((d, i), 'leave', d2, inp) for i in S] + [s.start((d2, i), 'join', d, inp) for i in range(N2)]; tk = task(17, 0, 0, 0, d, d2, S, name, pk, t, s.description(d2))
        h = s.r.l.coord_new(3, f, f2, 0, 0, len(S), N2, bytes(S + [128 + i for i in range(N2)]), tk, len(tk), b'', s.rnd(128)); s.procs = [x[0] for x in pm]
        e = s.run(h, s.procs, [x[1] for x in pm], tamper); s.r.l.coord_free(h); return e or s.files[d2, 0][0][0]
def verify(pk, M, sig):
    """M = 0, 0, message: the stock verifier with an empty context"""
    from cryptography.hazmat.primitives.asymmetric import mldsa
    try: mldsa.MLDSA44PublicKey.from_public_bytes(pk).verify(sig, M[2:]); return True
    except Exception: return False
