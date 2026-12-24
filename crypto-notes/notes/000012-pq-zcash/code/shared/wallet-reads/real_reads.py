"""Tables served by the two forms of the private read. A pass returns the entries, its bytes on the wire and the time on each side."""
import ctypes as C, math, os, sys, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../private-read'))
import private_read as pr
V, I, P, B, U = C.c_void_p, C.c_long, C.c_char_p, C.create_string_buffer, C.c_int
S = C.CDLL(os.path.join(HERE, 'libshort.so'))
for f, r, a in (('st_new', V, [P, I, U, U, U, P, P]), ('st_pub', None, [V, P]), ('st_up', I, [I, U]), ('st_down', I, []), ('st_shared', I, []), ('st_free', None, [V]), ('st_grow', None, [V, U]),
                ('st_query', None, [P, I, U, U, U, V, U, P, P]), ('st_answer', None, [V, P, U, P]), ('st_decode', None, [P, I, U, U, U, U, V, U, P, P, P, P])):
    getattr(S, f).restype = r; getattr(S, f).argtypes = a
pr.L.gt_fill.argtypes = [V, U, U]; pr.L.gt_free.argtypes = [V, U]
clock = time.perf_counter


class Long:
    """nb blocks of R records of 1,638 bytes. The records given fill the first blocks, and the other blocks repeat those."""
    def __init__(s, R, nb, data, id):
        s.R, s.nb, s.id = R, nb, id; s.m = -(-len(data) // (R * pr.RW)); s.t = pr.L.gt_new(pr.PAR, R, id); s.ctr = [0] * s.m
        for b in range(0, s.m, 8):
            k = min(8, s.m - b); part = data[b * R * pr.RW:(b + k) * R * pr.RW]
            while not pr.L.gt_put(s.t, b, k, part, len(part) // pr.RW, b''.join(s.salt(j) for j in range(b, b + k))):
                for j in range(b, b + k): s.ctr[j] += 1
        s.grow(max(nb, s.m))
    def grow(s, nb):
        s.nb = nb; pr.L.gt_fill(s.t, nb, s.m); s.sh = B(pr.L.gt_shared()); pr.L.gt_pub(s.t, s.sh); s.offer = len(s.sh.raw) + nb   # masks, and a counter for each block
    salt = lambda s, j: pr.H(bytes([s.ctr[j]]))
    def read(s, places, cover=1.):
        u, d, k = pr.L.gt_up(s.R, s.nb), pr.L.gt_down(), len(places); up, re, out = B(u * k), B(d * k), []; sd = [os.urandom(32) for _ in places]
        t0 = clock()
        for i, p in enumerate(places): pr.L.gt_query(pr.PAR, s.R, s.nb, s.id, p, sd[i], C.cast(C.byref(up, i * u), P))
        c = min(s.nb, max(1 + max(places) // s.R, math.ceil(cover * s.nb))); t1 = clock(); pr.L.gt_answer(s.t, up, k, re, (U * c)(*range(c)), c); t2 = clock()
        for i, p in enumerate(places): x = B(pr.RW); pr.L.gt_decode(pr.PAR, s.R, s.id, p, s.salt(p // s.R), sd[i], s.sh, re.raw[i * d:i * d + d], x); out.append(x.raw)
        return out, len(up) + len(re), t1 - t0 + clock() - t2, t2 - t1
    def free(s): pr.L.gt_free(s.t, s.m)


class Short:
    """nb blocks of R entries of 192 bytes. A request is (block, up to three entries), and gets their sum."""
    def __init__(s, R, nb, data, id):
        s.R, s.nb, s.id = R, nb, id; s.m = len(data) // (R * 192); assert s.m == nb or s.m % 8 == 0 and s.m < nb
        s.ctr = B(nb); s.t = S.st_new(pr.PAR, R, id, nb, s.m, data, s.ctr); s.sh = B(S.st_shared()); S.st_pub(s.t, s.sh); s.offer = len(s.sh.raw) + nb
    def grow(s, nb): s.nb = nb; S.st_grow(s.t, nb); S.st_pub(s.t, s.sh); s.offer = len(s.sh.raw) + nb
    def read(s, asks, cover=1.):
        u, d, k = S.st_up(s.R, s.nb), S.st_down(), len(asks); up, re, out = B(u * k), B(d * k), []; sd = [os.urandom(32) for _ in asks]
        sel = [(C.c_uint32 * len(e))(*e) for _, e in asks]; t0 = clock()
        for i, (j, e) in enumerate(asks): S.st_query(pr.PAR, s.R, s.nb, s.id, j, sel[i], len(e), sd[i], C.cast(C.byref(up, i * u), P))
        t1 = clock(); S.st_answer(s.t, up, k, re); t2 = clock()
        for i, (j, e) in enumerate(asks): x = B(192); S.st_decode(pr.PAR, s.R, s.id, j, j % s.m, s.ctr.raw[j % s.m], sel[i], len(e), sd[i], s.sh, re.raw[i * d:i * d + d], x); out.append(x.raw)
        return out, len(up) + len(re), t1 - t0 + clock() - t2, t2 - t1
    def free(s): S.st_free(s.t)


if __name__ == '__main__':   # server time per request, 64 answered together: seconds = blocks x (a x R + b) + c
    import numpy as np, random
    for T, w, m, shapes in ((Long, 1638, 8, ((2048, 64), (2048, 512), (8192, 64), (8192, 256), (32768, 32), (32768, 96))), (Short, 192, 64, ((2048, 128), (2048, 2048), (8192, 128), (8192, 1024), (32768, 128), (32768, 512)))):
        X, y = [], []
        for R, nb in shapes:
            data = os.urandom(m * R * w); t0 = clock(); t = T(R, nb, data, 0); build = clock() - t0
            ask = [random.randrange(m * R) for _ in range(64)]; q = ask if T is Long else [(p // R, [p % R]) for p in ask]
            runs = [t.read(q) for _ in range(3)]; assert all(r[0] == [data[p * w:p * w + w] for p in ask] for r in runs)
            sv = sorted(r[3] for r in runs)[1] / 64; one = sorted(t.read(q[:1])[3] for _ in range(3))[1]
            print('%-5s R %5d, %4d blocks: %6d bytes a request; server %.4f s among 64, %.3f s alone; client %.2f ms; %d blocks built in %.1f s' % (T.__name__, R, nb, runs[0][1] // 64, sv, one, runs[1][2] / 64 * 1e3, m, build), flush=True)
            X.append([nb * R / sv, nb / sv, 1 / sv]); y.append(1); t.free()
        print(T.__name__, 'a, b, c = %.3g, %.3g, %.3g' % tuple(np.linalg.lstsq(np.array(X), np.array(y), rcond=None)[0]), flush=True)
