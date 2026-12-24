"""Committees, stored shares, processes and runs, on a backend for parties (C entries or ref/moulin.py) and the coordinator in C."""
import ctypes as C, hashlib, os, struct, time, numpy as np
from cproc import Lib
from disputecoord import *
NAMES = 'make keygen batch leave join first step begin phase close handed free assist hear'.split()
libc = C.CDLL(None); libc.free.argtypes = [C.c_void_p]
class Call(C.Structure): _fields_ = [('e', C.c_int), ('inp', Buf)]
def mask(l): return sum(1 << i for i in set(l)).to_bytes(16, 'little')
class Coord:
    def __init__(s, so):
        l = s.l = C.CDLL(so); V = C.c_void_p
        l.coord_new.restype = V; l.phase_new.restype = V; l.task_bytes.restype = C.c_size_t
        l.coord_new.argtypes = [C.c_int] * 7 + [C.c_char_p, C.c_char_p, C.c_size_t, C.c_char_p, C.c_char_p]
        l.coord_round.argtypes = [V, V, V, V]; l.coord_free.argtypes = l.phase_free.argtypes = l.coord_rounds.argtypes = l.coord_phases.argtypes = [V]
        l.coord_sends.argtypes = l.coord_keep.argtypes = [V, C.c_int]; l.phase_new.argtypes = [V, C.c_int] + [C.c_char_p] * 5 + [C.c_size_t]; l.coord_quorum.argtypes = [V] + [C.c_int] * 3
        l.coord_failed.argtypes = l.coord_handed.argtypes = [V, V, V, V]; l.coord_replay.argtypes = l.coord_ready.argtypes = l.phase_next.argtypes = l.phase_end.argtypes = [V, V, V]
        l.note.argtypes = [V, V, C.c_int]; l.choose.argtypes = [V, C.c_int, C.c_char_p]; l.phase_chal.argtypes = l.findings_clear.argtypes = l.findings_pairs.argtypes = [V]
        l.phase_found.argtypes = [V, V]; l.phase_sig.argtypes = l.phase_keyed.argtypes = [V, C.c_char_p]; s.time = 0
    def _go(s, f, msgs):
        m = len(msgs); keep = [C.create_string_buffer(x or b'', len(x or b'') + 1) for x in msgs]
        a = (Buf * 256)(*[Buf(C.cast(k, C.c_void_p), len(x or b'')) for k, x in zip(keep, msgs)]); r = (Buf * 256)()
        t = time.thread_time(); code = f(a, r); s.time += time.thread_time() - t; out = []
        for j in range(m):
            out.append(C.string_at(r[j].p, r[j].n) if r[j].p else None); libc.free(r[j].p)
        return code, out
    def round(s, h, msgs): b = C.c_int(); c, o = s._go(lambda a, r: s.l.coord_round(h, a, r, C.byref(b)), msgs); return c, o, b.value
    def wave(s, h, w, ans, end=False):
        """the result of phase_next (or phase_end) and the calls (entry, inp) or None"""
        o = (Call * 128)(); a, keep = bufs(ans) if ans else (None, None); t = time.thread_time()
        c = (s.l.phase_end if end else s.l.phase_next)(h, a, o); s.time += time.thread_time() - t
        out = [(NAMES[x.e], C.string_at(x.inp.p, x.inp.n)) if x.inp.p else None for x in o[:w]]
        for x in o[:w]: libc.free(x.inp.p)
        return c, out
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
        if e in ('make', 'hear'): return 0, 0
        hd = np.zeros(608, np.uint8); res = np.zeros(4, np.uint64); g = lambda b, i: b[i] if i < len(b) else 0; F = lambda i: g(msg, i) & 63
        if e == 'keygen': hd[[1, 3, 7]] = 1, F(1578), g(msg, 1579)
        elif e == 'batch':
            K, kap, w, m = (g(inp, 64 + i) for i in range(4)); hd[[1, 3, 5, 6, 7, 8]] = (4 if kap else 2), F(10377), K, kap, (w if kap else m), (max(m - w, 0) if kap else 0)
        elif e == 'leave': hd[[1, 3, 4, 7, 8]] = 3, F(10377), F(10390), g(inp, 67), g(msg, 10391)
        else: N = g(msg, 1579); hd[[1, 3, 4, 7, 8]] = 3, F(1581 + 1568 * N + 9), F(1578), g(inp, 67), N
        z = [int(x) for x in hd[:9]]
        if z[3] == 0 or z[1] == 2 or z[5] not in (0, 32) or z[7] < 2 * z[3] + 1 or (z[1] == 4 and (not z[5] or z[7] + z[8] < 2 * (z[3] + z[6]) - 1)): return 30000000, 160000000
        s.Z.proc('j_size', [], [res, hd]); a, b, c = (int(x) for x in res[:3])
        return 821696 + a + c, 505672 + {1: 68728, 3: 47104}.get(int(hd[1]), 1949312) + b + c
class World:
    def __init__(s, back, coord, seed=b'', log=None): s.b, s.r, s.seed, s.n, s.com, s.ek, s.sk, s.files, s.log, s.sent = back, coord, seed, 0, {}, {}, {}, {}, log, {}
    def rnd(s, n): s.n += 1; return hashlib.shake_256(s.seed + struct.pack('<Q', s.n)).digest(n)
    def committee(s, d, T, f, N, b=None):
        s.com[d] = (T, f, N, b or max(T, 2 * f + 1))
        for i in range(N): s.ek[d, i], s.sk[d, i] = s.b.proc().start('make', b'', b'', b'', s.rnd(128))
    def description(s, d): T, f, N, b = s.com[d]; return struct.pack('<Q', d) + bytes([T, 192 + f, N, b]) + b''.join(s.ek[d, i] for i in range(N))
    def start(s, p, e, other, inp, coins=None):
        fl = next((x for x in s.files.get(p, []) if x[0][:64] == inp[:64]), None)
        add = {'keygen': lambda: (bytes([p[1]]) + s.description(p[0]), b''), 'batch': lambda: fl, 'leave': lambda: (fl[0] + s.description(other), fl[1]),
               'join': lambda: (bytes([p[1]]) + s.description(p[0]) + s.description(other), b'')}[e]()
        P = s.b.proc(); P.who = p; return P, P.start(e, inp, s.ek[p] + add[0], s.sk[p] + add[1], coins or s.rnd(64) + struct.pack('<Q', 1))[0]
    def call(s, P, e, inp, msg=b''):
        o, x = P.call(e, inp, msg)
        if x: s.files.setdefault(P.who, []).insert(0, (o[:8813], x)); o = o[8813:]
        return o
    def hear(s, p, inp):
        """the answer of party p from its stored share with the name in inp, or None"""
        fl = next((x for x in s.files.get(p, []) if x[0][:64] == inp[:64]), None)
        return fl and s.b.proc().start('hear', inp, fl[0], fl[1], b'')[0]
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
    judge = pairs = False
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
        T, f, N, b = s.com[d]
        while True:
            pm = [s.start((d, i), 'keygen', d, b'') for i in range(N)]; tk = task(52, 0, 0, 0, d, d, range(N), committee=s.description(d))
            h = s.r.l.coord_new(1, f, f, 0, 0, N, 0, bytes(range(N)), tk, len(tk), b'', s.rnd(128)); s.procs = [x[0] for x in pm]
            e = s.run(h, s.procs, [x[1] for x in pm], tamper); s.r.l.coord_free(h)
            if e is None: return s.files[d, 0][0][0]
            if tamper or e[0] not in (11, 28): return e
    def batch(s, d, fp, S, kap=1, w=None, tamper=None):
        """w: the number of holders (default: all of S); tamper sees the answers to the last reply as round 50. B['procs'] are the holders, s.procs all places"""
        T, f, N, b = s.com[d]; w = w or len(S); name, pk, t = fp[:64], fp[64:2656], fp[2656:8800]; inp = name + bytes([32, kap, w, len(S)] + S)
        pm = [s.start((d, i), 'batch', d, inp) for i in S]; tk = task(53, 32, kap, w, d, d, S, name, pk, t)
        h = s.r.l.coord_new(4, f, f, 32, kap, w, len(S) - w, bytes(S), tk, len(tk), pk, s.rnd(128)); s.procs = [x[0] for x in pm]; need = s.r.l.coord_quorum(h, T, b, N)
        if s.judge: s.r.l.coord_keep(h, s.pairs)
        e = s.run(h, s.procs, [x[1] for x in pm], tamper)
        if e: return e
        if tamper: tamper(50, s.last, None)
        s.found = Findings(); a, k = bufs(s.last[:w]); c = s.r.l.coord_ready(h, a, C.byref(s.found))
        return (50, c, -1) if c else dict(h=h, procs=s.procs[:w], W=S[:w], t=need, pk=pk, left=list(range(32)), ph=list(range(s.r.l.coord_phases(h))), has={})
    def sign(s, B, M, k=3, U=None, A=None, silent=(), tamper=None, skip=(), free=True, slow={}):
        """One phase on the k least items. U, A, silent (never answer) and skip (never called) list parties; U is by default those that hold the items; answers of i come slow[i] waves late.
        tamper(wave, calls, None) may change or drop calls, tamper(wave, calls, answers) answers. Result: None, or the list of signatures"""
        W, P = B['W'], B['procs']; w = len(W); c = sorted(B['left'])[:k]; B['left'] = [x for x in B['left'] if x not in c]; l = s.r.l
        s.I = I = b''.join(struct.pack('<H', x) for x in c + [1024 + B['ph'].pop(0)])
        if U is None: U = [i for i in W if i not in skip and all(i in B['has'].get(x, W) for x in c)]
        A = W if A is None else A; t = time.thread_time(); ph = l.phase_new(B['h'], len(c), I, mask(U), mask(A), bytes(i in skip for i in W), M, len(M)); s.r.time += time.thread_time() - t
        s.pup, s.pdown, s.waves, s.rounds, s.freed, sig = [0] * w, [len(M)] * w, 0, 0, [None] * w, C.create_string_buffer(4627); r, calls = s.r.wave(ph, w, None); held = {}
        while True:
            s.waves += r == 0; ans = [None] * w
            if tamper: tamper(s.waves + (r != 0), calls, None)
            for j, x in enumerate(calls):
                if x is None: continue
                s.pdown[j] += len(x[1]); idle = x[0] == 'free' and x[1][2] == 0
                if x[0] == 'free': s.freed[j] = x[1]
                if W[j] in silent or (idle and not free): continue
                y = s.call(P[j], 'assist' if x[0] == 'begin' and W[j] not in A else x[0], x[1], M if x[0] == 'begin' else b''); s.pup[j] += len(y)
                if not idle: ans[j] = y
            if r in (1, -1): break
            if tamper and r == 0: tamper(s.waves, calls, ans)
            for j, i in enumerate(W):
                if ans[j] is not None and slow.get(i): held[j], ans[j] = [slow[i] + 1, ans[j]], None
            end = r == 2 and not held
            for j in list(held):
                held[j][0] -= 1
                if not held[j][0]: ans[j] = held.pop(j)[1]
            r, calls = s.r.wave(ph, w, ans, end)
            if not s.rounds and (l.phase_sig(ph, sig) or l.phase_chal(ph) > 5): s.rounds = s.waves
        s.chal = l.phase_chal(ph); s.pos = s.chal // 2; s.rounds = s.rounds or s.waves; got = C.create_string_buffer(128); l.phase_keyed(ph, got)
        s.keyed = [i for j, i in enumerate(W) if got.raw[j] and i not in silent]
        if free and len(s.keyed) >= B['t']:
            for x in c[s.pos + 1:]:
                if x < 992: B['left'].append(x + 32); B['has'][x + 32] = s.keyed
        s.found = Findings(); t = time.thread_time(); l.phase_found(ph, C.byref(s.found)); n = l.phase_sig(ph, sig); l.phase_free(ph); s.r.time += time.thread_time() - t; return None if r == -1 else [sig.raw] * n
    def reshare(s, d, d2, fp, S, tamper=None):
        (T, f, N, b), (T2, f2, N2, b2) = s.com[d], s.com[d2]; name, pk, t = fp[:64], fp[64:2656], fp[2656:8800]; inp = name + bytes([0, 0, 0, len(S)] + S) + pk + t
        pm = [s.start((d, i), 'leave', d2, inp) for i in S] + [s.start((d2, i), 'join', d, inp) for i in range(N2)]; tk = task(54, 0, 0, 0, d, d2, S, name, pk, t, s.description(d2))
        h = s.r.l.coord_new(3, f, f2, 0, 0, len(S), N2, bytes(S + [128 + i for i in range(N2)]), tk, len(tk), b'', s.rnd(128)); s.procs = [x[0] for x in pm]
        e = s.run(h, s.procs, [x[1] for x in pm], tamper); s.r.l.coord_free(h); return e or s.files[d2, 0][0][0]
def verify(pk, M, sig):
    """M = 0, 0, message: the stock verifier with an empty context"""
    from cryptography.hazmat.primitives.asymmetric import mldsa
    try: mldsa.MLDSA87PublicKey.from_public_bytes(pk).verify(sig, M[2:]); return True
    except Exception: return False
