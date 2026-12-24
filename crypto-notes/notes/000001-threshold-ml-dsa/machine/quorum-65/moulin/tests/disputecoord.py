"""Findings, tables and disputes of the coordinator in C, for world.py; notes as a corrupt party can form them."""
import ctypes as C, struct
class Buf(C.Structure): _fields_ = [('p', C.c_void_p), ('n', C.c_uint64)]
class Claim(C.Structure): _fields_ = [('i', C.c_uint8), ('j', C.c_uint8), ('ticket', C.c_uint8 * 32), ('group', C.c_int), ('slack', C.c_int), ('x', Buf)]
class Findings(C.Structure):
    _fields_ = [(k, C.c_int) for k in ('nc', 'np', 'ns', 'nk', 'open')] + [('cheat', C.c_uint8 * 256), ('pair', C.c_uint8 * 2048), ('silent', C.c_uint8 * 256), ('k', C.POINTER(Claim))]
    def show(s): return dict(cheat=sorted(s.cheat[:s.nc]), pairs=sorted({tuple(sorted(s.pair[2 * i:2 * i + 2])) for i in range(s.np)}), silent=sorted(s.silent[:s.ns]), open=s.open,
                             claims=[(c.i, c.j, C.string_at(c.x.p, 1)[0]) for c in s.k[:s.nk]])
class Chooser(C.Structure): _fields_ = [(k, C.c_int) for k in ('N', 'T', 'f', 'nd', 'nl', 'turn')] + [(k, C.c_uint8 * n) for k, n in (('id', 128), ('late', 128), ('disp', 8192), ('stays', 128), ('away', 128))]
class Plea(C.Structure): _fields_ = [('to', C.c_int), ('inp', Buf)]
def bufs(l, n=256):
    keep = [C.create_string_buffer(x or b'', len(x or b'') + 1) for x in l]
    return (Buf * max(n, len(l)))(*[Buf(C.cast(k, C.c_void_p) if x is not None else None, len(x or b'')) for k, x in zip(keep, l)]), keep
def table(): return C.create_string_buffer(128 * 128 * 65 + 1)
class DisputeCoord:
    """hear(party, inp) gives the answer; lie(party, inp, answer) may change it (None: no answer)"""
    def __init__(s, lib, fp, hear):
        s.l, s.fp, s.hear, s.N, s.t = lib, fp, hear, fp[6634], table(); V = C.c_void_p
        lib.disputecoord_rows.restype = lib.disputecoord_new.restype = V; lib.disputecoord_put.restype = Buf; lib.disputecoord_rows.argtypes = lib.table_merge.argtypes = lib.disputecoord_next.argtypes = [V, V, V]
        lib.disputecoord_new.argtypes = [V] * 4; lib.disputecoord_put.argtypes = [V, C.c_int]; lib.disputecoord_free.argtypes = lib.findings_pairs.argtypes = lib.findings_clear.argtypes = [V]
        lib.cshake.argtypes = [C.c_char_p, C.c_size_t, C.c_char_p, C.c_size_t]
    def sit(s, c, lie):
        ans, q = [], C.POINTER(Plea)(); s.waves, s.shown, s.up, s.down = 0, [], [0] * s.N, [0] * s.N
        while True:
            a, k = bufs(ans); n = s.l.disputecoord_next(c, a, C.byref(q)); ans = []
            if not n: return
            s.waves += 1
            for p in q[:n]:
                x = C.string_at(p.inp.p, p.inp.n); y = s.hear(p.to, x)
                if x[65] == 3 and y: s.shown.append((x[131], p.to))
                if lie: y = lie(p.to, x, y)
                ans.append(y); s.down[p.to] += len(x); s.up[p.to] += len(y or b'')
    def rows(s, lie=None):
        """the table after a key run; put[j] is what party j is asked to keep"""
        F = Findings(); s.t = table(); c = s.l.disputecoord_rows(s.fp, s.t, C.byref(F)); s.sit(c, lie)
        s.put = [C.string_at(b.p, b.n) for b in (s.l.disputecoord_put(c, j) for j in range(s.N))]; s.l.disputecoord_free(c); return F
    def keeps(s, j):
        """the tests of a calling program on put[j]"""
        N, x = s.N, s.put[j]; g = 64 * (N - 1); row = [x[64 + g * l:64 + g * (l + 1)] for l in range(N)]; o = 64 + g * N; h = s.fp[:64] + bytes([j])
        if s.hear(j, h + b'\0')[:g] != row[j] or any(row[a][64 * b - 64:64 * b] != row[b][64 * a:64 * a + 64] for b in range(N) for a in range(b)): return False
        return all(s.hear(j, h + bytes([4, l]) + s.hash(71, b'\2' + x[:64] + bytes([l]) + row[l]) + x[o + 32 * N * k:o + 32 * N * (k + 1)]) == b'\1'
                   for k, l in enumerate(l for l in range(N) if l != j))
    def merge(s, kept): s.t = table(); a, k = bufs(kept); s.l.table_merge(s.t, s.fp, a); return sum(s.t.raw[:16384])
    def judge(s, F, out=(), lie=None):
        c = s.l.disputecoord_new(s.fp, s.t, C.byref(F), bytes(i in out for i in range(128))); s.sit(c, lie); s.l.disputecoord_free(c); return F
    def hash(s, label, x, n=64): o = C.create_string_buffer(n); x = bytes([label, 0, 0]) + x; s.l.cshake(o, n, x, len(x)); return o.raw
    def note(s, key, dg, a, b, who):
        return s.hash(74, key + s.hash(71, b'\1' + s.fp[6624:6632] + s.fp[:64] + dg) + bytes([a, b, 14]) + struct.pack('<II', 1, 0) + bytes([who, 0, 0, 0, 0]), 32)
def pairkey(sec, j): return sec[17088 + 64 * j:17152 + 64 * j]
