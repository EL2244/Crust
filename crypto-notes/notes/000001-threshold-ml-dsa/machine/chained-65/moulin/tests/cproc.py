"""Calls printed procedures: L = Lib(OUT); r = L.proc('j_x', [scalars], [numpy arrays, written in place]); L.reveals. Runs on a stack of 1 GB:
start scripts with  ulimit -s 1000000. Entries: L.entry(name, store, inp, msg, priv, coins) -> (out, sec); store = [pub, sec] is updated."""
import ctypes as C, numpy as np, time
U8 = lambda b: np.frombuffer(bytes(b) or b'\0', dtype=np.uint8)[:len(b)].copy() if not isinstance(b, np.ndarray) else b
class Lib:
    def __init__(s, out, so='lib.so'):
        s.l = C.CDLL(out + '/' + so); s.l.lib_call.restype = C.c_uint64; s.time = 0
    def _call(s, name, v, a, kp=None, ks=None):
        i = s.l.lib_find(name.encode()); assert i >= 0, name
        o = (C.c_long * 6)(); s.l.lib_info(i, 0, o); assert o[1] == len(v) and o[2] == len(a), (name, o[1], o[2])
        keep = []
        for j, x in enumerate(a):
            s.l.lib_info(i, j, o); assert x.dtype.itemsize == o[3] and x.flags.c_contiguous and (o[5] < 0 or o[5] == x.size), (name, j, o[3], o[5], x.size)
            keep.append(x if x.size else np.zeros(1, x.dtype))
        P = (C.c_void_p * 40)(*[x.ctypes.data for x in keep]); N = (C.c_uint64 * 40)(*[x.size for x in a]); V = (C.c_uint64 * 40)(*v)
        t = time.thread_time()
        r = s.l.lib_call(i, V, P, N, C.c_void_p(kp.ctypes.data if kp is not None and kp.size else None), C.c_void_p(ks.ctypes.data if ks is not None and ks.size else None))
        s.time = time.thread_time() - t
        g = (C.c_uint64 * 8)(); s.l.lib_got(g); s.commits, s.replies = g[0], g[1]
        s.out, s.sec = C.string_at(g[2], g[3]) if g[3] else b'', C.string_at(g[4], g[5]) if g[5] else b''
        raw = C.string_at(g[6], g[7]) if g[7] else b''; s.reveals = []; k = 0
        while k < len(raw): n = int.from_bytes(raw[k:k + 8], 'little'); s.reveals.append(raw[k + 8:k + 8 + n]); k += 8 + n
        return r
    def proc(s, name, v, a): return s._call(name, v, a)
    def entry(s, name, store, inp=b'', msg=b'', priv=b'', coins=b'', inplace=False):
        p, q = (store[0], store[1]) if inplace else (store[0].copy(), store[1].copy())
        s._call(name, [], [p, q, U8(inp), U8(msg), U8(priv), U8(coins)], store[0], store[1]); return s.out, s.sec
P, Q = 16291530649, 8380417
def w8(vals): return np.array([int(x) for x in vals], dtype=np.uint64).view(np.uint8)
def encP(v):
    v = [int(x) for x in v]; b = b''.join((v[i] + (v[i + 1] << 34)).to_bytes(9, 'little') for i in range(0, len(v) - 1, 2))
    return b + (v[-1].to_bytes(5, 'little') if len(v) % 2 else b'')
def encQ(v): return b''.join(int(x).to_bytes(3, 'little') for x in v)
