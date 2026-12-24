"""coordmath.py MOULIN WORK: the arithmetic, hashing and encodings of the coordinator (caller/coord_math.h) against Python integers and hashlib, at borders and on random values."""
import ctypes as C, hashlib, os, random, re, subprocess, sys
M, W = sys.argv[1:3]; os.makedirs(W, exist_ok=True); src = open(M + '/caller/coord_math.h').read(); P, Q = 16291530649, 8380417; R = random.Random(1); bad = n = 0
open(W + '/m.c', 'w').write('#include <stdint.h>\n' + src.replace('static inline ', '').replace('\nstatic ', '\n') + '''
u64 red2(u64 hi, u64 lo, u64 m) { return red((u128)hi << 64 | lo, m); }
u64 round2(u64 l, u64 x, int64_t e) { return roundP(l, x, e); }
void four(u8 *o, const u8 *x, u64 *n, u64 before) { sp s[4]; const u8 *p[4]; u8 *y[4]; for (int k = 0; k < 4; k++) cstart(s + k, -1, 0), soak(s + k, x, before), p[k] = x + before, y[k] = o + 200 * k; soak4(s, p, n); squeeze4(s, y, 200); }''')
subprocess.run(f'gcc -O1 -w -fPIC -shared -fsanitize=undefined -fno-sanitize=alignment -fno-sanitize-recover=all {W}/m.c -o {W}/m.so', shell=True, check=True); L = C.CDLL(os.path.abspath(W + '/m.so')); U = C.c_uint64
def call(f, *a): g = getattr(L, f); g.restype = U; return g(*[U(x % 2**64) if isinstance(x, int) else x for x in a])
def words(v, k=0): return (U * (len(v) + k))(*v)
def same(name, a, b):
    global bad, n; n += 1
    if a != b: bad += 1; print('FAIL', name, str(a)[:80], str(b)[:80])
mark = re.search(r'pair ML-DSA-\d\d v1', src)[0].encode()
def cshake(x, k): h = hashlib.new('KECCAK-KMAC-256'); h.update((bytes([1, 136, 1, 0, 1, 136]) + mark).ljust(136, b'\0') + x); return h.digest(k)
def basis(xs, i, m):
    p = [1]
    for j, x in enumerate(xs):
        if j != i: d = pow(xs[i] - x, -1, m); p = [(a - b * x) * d % m for a, b in zip([0] + p, p + [0])]
    return p
L.roots_init()
for m in P, Q:
    E = [0, 1, 2, m // 2, m // 2 + 1, m - 2, m - 1] + [R.randrange(m) for _ in range(9)]
    for x in [0, m - 1, m, 2 * m - 1, 2 * m, 3 * m - 1, 3 * m, 2**64 - 1, 2**64, 2**96 - 1, 2**96, 2**97, 2**108 - 1] + [m * R.randrange(2**k) + d for k in range(1, 74) for d in (0, 1, m - 1)]: same('red', call('red2', x >> 64, x, m), x % m)
    for a in E:
        same('inv', call('inv', a, m), pow(a, m - 2, m))
        for b in E: same('add sub mul pw', [call(f, a, b, m) for f in ('add', 'sub', 'mul', 'pw')], [(a + b) % m, (a - b) % m, a * b % m, pow(a, b, m)])
    for k in 1, 2, 5, 128:
        xs = R.sample(range(1, 200), k); B = [basis(xs, i, m) for i in range(k)]; c = words([0] * k * k); w = words([0] * k); z = R.randrange(m)
        call('coefs', c, words(xs), k, m); same('coefs', list(c), [B[i][r] for r in range(k) for i in range(k)])
        call('lagr', w, words(xs), k, z, m); same('lagr', list(w), [sum(a * pow(z, r, m) for r, a in enumerate(b)) % m for b in B])
for k in 1, 7, 8, 9, 40:
    xs = [R.randrange(1, P) for _ in range(k)]; a = words(xs); call('binv', a, k); same('binv', list(a), [pow(x, -1, P) for x in xs])
    o = words([0] * k); same('roots', (call('roots', o, words([x * x % P for x in xs]), k) & 1, list(o)), (1, [min(x, P - x) for x in xs]))
    for y in 0, 17, 17**3, pow(17, 5, P), pow(17, 7, P): ys = [x * x % P for x in xs]; ys[-1] = ys[-1] * y % P; same('no root', (call('roots', o, words(ys), k) & 1, o[k - 1]), (0, 0))
same('root at the half', (call('roots', o, words([(P // 2)**2 % P]), 1) & 1, o[0]), (1, P // 2))
for _ in range(3000):
    l, x = R.choice([1, 54, 81, 108, 486]), R.choice([0, 1, P - 1, R.randrange(P)]); b = Q * (l * x % P); e = R.choice([0, 1, -1, R.randrange(-2**40, 2**40), -b - P // 2, -b - P // 2 - 1, -b + P // 2, -b + P // 2 + 1, -b - P - P // 2 - 1])
    same('roundP', call('round2', l, x, e), (2 * (b + e) + P) // (2 * P) % Q)
x = R.randbytes(3000); o = C.create_string_buffer(40000)
for k in 0, 1, 135, 136, 137, 271, 272, 273, 1000:
    for j in 1, 136, 137: call('cshake', o, j, x, k); same('cshake', o.raw[:j], cshake(x[:k], j)); call('shake', o, j, x, k, x, 7); same('shake', o.raw[:j], hashlib.shake_256(x[:k] + x[:7]).digest(j))
    ns = [k, k + 1, 2 * k + 136, 1500]; call('four', o, x, words(ns), k % 50); same('four states', o.raw[:800], b''.join(cshake(x[:k % 50 + j], 200) for j in ns))
for k in 1, 4095, 4096, 4097, 16383, 16384, 16385, 36000: call('stream', o, k, 9, x, 70); same('stream', o.raw[:k], b''.join(cshake(bytes([9, b, 0]) + x[:70], 4096) for b in range(9))[:k])
o = C.create_string_buffer(4096 * 260); call('stream', o, 4096 * 259 + 1, 9, x, 3); same('block 258', o.raw[4096 * 258:4096 * 259], cshake(bytes([9, 2, 1]) + x[:3], 4096))
for k in 0, 1, 2, 5, 6:
    for top in range(-1, k):
        p, q = [R.choice([0, P - 1, R.randrange(P)]) for _ in range(k)], [R.choice([0, Q - 1, R.randrange(Q)]) for _ in range(k)]
        if top >= 0: p[top], q[top] = R.choice([P, 2**34 - 1]), R.choice([Q, 2**24 - 1])
        bp = b''.join((p[i] + (p[i + 1] << 34)).to_bytes(9, 'little') if i + 1 < k else p[i].to_bytes(5, 'little') for i in range(0, k, 2)); bq = b''.join(v.to_bytes(3, 'little') for v in q)
        o = C.create_string_buffer(b'\xaa' * 99); end = call('putV', o, words(p), k, words(q), k) - C.addressof(o); same('putV', o.raw[:end + 1], k.to_bytes(4, 'little') * 2 + bp + bq + b'\xaa'); same('lenP', call('lenP', k), len(bp))
        a, b = words([7] * k), words([7] * k); same('get', (call('getP', a, bp, k) & 1, call('getQ', b, bq, k) & 1, list(a), list(b)), (top < 0, top < 0, p, q))
o = C.create_string_buffer(b'\xaa' * 12); call('le', o, 10, 2**64 - 2); same('le', o.raw[:11], b'\xfe' + b'\xff' * 7 + b'\0\0\xaa')
open(W + '/t.c', 'w').write('#include <stdio.h>\ntypedef unsigned long long u64; typedef unsigned __int128 u128;\n#include "gauss_tail.h"\nint main(void) { for (volatile int k = 0; k < 155; k++) printf("%llu %llu\\n", (u64)(TAIL(k) >> 64), (u64)TAIL(k)); }')
subprocess.run(f'gcc -w -fsanitize=address -I{M}/caller {W}/t.c -o {W}/t', shell=True, check=True); sys.path.insert(0, M + '/ref'); from num import TAIL
same('tails of Gauss', subprocess.run(W + '/t', capture_output=True, text=True).stdout.split(), [str(v) for t in TAIL[1:] for v in divmod(t, 2**64)])
print(n, 'comparisons,', bad, 'differ'); sys.exit(bad > 0)
