# reference.py DIR: a second verifier, in plain formulas, for the objects that dump.cpp writes. It follows Section 4 of the main page and Parts 1, 2, 3, 5 and 6 of the instance page:
# all queries, the native rules, the native values of slots over nodes and of void slots (one equation after another), and Check of the top.
# The native values of slots over payments are read from the dump. The last lines are controls: one change each, which must be refused.
import sys, hashlib, numpy as np
from blake3 import blake3
from Crypto.Hash import TurboSHAKE256
# ---- fields. An element of K is eight symbols; arrays have them on the last axis
def g8(a, b):
    r = 0
    while b: r ^= a * (b & 1); a = (a << 1 ^ (0x11b if a & 128 else 0)); b >>= 1
    return r
G8 = [[g8(a, b) for b in range(256)] for a in range(256)]
def m16(a, b): a0, a1, b0, b1 = a & 255, a >> 8, b & 255, b >> 8; z = G8[a1][b1]; return G8[a0][b0] ^ z | (G8[a0][b1] ^ G8[a1][b0] ^ G8[0x21][z]) << 8
for gen in range(256, 999):
    E = [1]; x = gen
    while x != 1: E.append(x); x = m16(x, gen)
    if len(E) == 65535: break
EX = np.array(E + E + [0] * 140000, np.uint16); LG = np.full(65536, 131070, np.int64); LG[EX[:65535]] = np.arange(65535)
mB = lambda a, b: EX[LG[a] + LG[b]]
def gen_times(a):   # times the generator of the field of a
    n = a.shape[-1]
    if n == 1: return mB(a, 256)
    lo, hi = a[..., :n // 2], a[..., n // 2:]; return np.concatenate([hi, lo ^ gen_times(hi)], -1)
def mul(a, b):
    n = a.shape[-1]
    if n == 1: return mB(a, b)
    h = n // 2; z0, z2 = mul(a[..., :h], b[..., :h]), mul(a[..., h:], b[..., h:]); z1 = mul(a[..., :h] ^ a[..., h:], b[..., :h] ^ b[..., h:])
    return np.concatenate([z0 ^ z2, z1 ^ z0 ^ z2 ^ gen_times(z2)], -1)
def K(b, w=8): a = np.frombuffer(bytes(b), '<u2').reshape(-1, w); return np.pad(a, ((0, 0), (0, 8 - w)))
def num(x): return K(int(x).to_bytes(16, 'little'))[0]
BETA = np.array([num(1 << i) for i in range(128)]); ONE, ZERO = num(1), num(0); B16 = BETA[::16]
total = lambda a, ax=0: np.bitwise_xor.reduce(a, ax)
dot = lambda a, b: total(mul(a, b))
sym = lambda s, a: mB(np.asarray(s)[..., None], a)          # symbol times element
def frob(a, n):
    for _ in range(n): a = mul(a, a)
    return a
def tensor(s, n):
    o = ONE[None]
    for y in s: o = np.concatenate([o, mul(o, y)])
    return o[:n]
def basis(x, n):    # X_I(x), I < n
    s = [x]
    while 2 ** len(s) < n: s.append(mul(s[-1], s[-1]) ^ s[-1])
    return tensor(s, n)
def powers(x, n):
    s = [x]
    while 2 ** len(s) < n: s.append(mul(s[-1], s[-1]))
    return tensor(s, n)
CB = [1]
for i in range(15): x = np.arange(2, 65536); CB.append(int(x[(mB(x, x) ^ x) == CB[-1]][0]))
WB = np.zeros(1, np.uint16)
for c in CB: WB = np.concatenate([WB, WB ^ c])
point = lambda q: num(WB[q])
def basis_b(q, n): return basis(point(q), n)[:, 0]
def lagrange(x, n):
    o = []
    for i in range(n):
        others = [j for j in range(n) if j != i]; d = int(LG[WB[np.array(others) ^ i]].sum() % 65535); f = x ^ np.array([point(j) for j in others])
        while len(f) > 1: f = np.concatenate([mul(f[:len(f) // 2], f[len(f) // 2:len(f) // 2 * 2]), f[len(f) // 2 * 2:]])
        o.append(sym(EX[65535 - d], f[0]))
    return np.array(o)
x = np.arange(65536); TR = np.zeros(65536, np.uint16)
for i in range(16): TR ^= x.astype(np.uint16); x = mB(x, x)
def dual(b):
    x = np.arange(65536); m = sum(TR[mB(x, e)].astype(np.int64) << u for u, e in enumerate(b)); return [int(np.flatnonzero(m == 1 << u)[0]) for u in range(16)]
DUAL = np.array(dual([1 << u for u in range(16)]))
bits = lambda a: np.unpackbits(np.ascontiguousarray(a).view(np.uint8), axis=-1, bitorder='little')
def inverse2(m):
    n = len(m); a = np.concatenate([m, np.eye(n, dtype=np.uint8)], 1)
    for k in range(n):
        p = k + np.flatnonzero(a[k:, k])[0]; a[[k, p]] = a[[p, k]]; r = np.flatnonzero(a[:, k]); a[r[r != k]] ^= a[k]
    return a[:, n:]
# ---- the 196 gates on K^1621
RC = []; s = 1
for i in range(24):
    c = 0
    for j in range(7): c |= (s & 1) << (1 << j) - 1; s = (s << 1 ^ (s >> 7) * 0x71) & 255
    RC.append(c)
RC = RC[12:]; OFF = [0] * 25; x, y = 1, 0
for t in range(24): OFF[x + 5 * y] = (t + 1) * (t + 2) // 2 % 64; x, y = y, (2 * x + 3 * y) % 5
def lin(a):
    C = [total(a[x::5]) for x in range(5)]; b = np.zeros_like(a)
    for x in range(5):
        for y in range(5): b[y + 5 * ((2 * x + 3 * y) % 5)] = np.roll(a[x + 5 * y] ^ C[x - 1] ^ np.roll(C[(x + 1) % 5], 1, 0), OFF[x + 5 * y], 0)
    return b
def lin_inv(b):
    a = np.array([np.roll(b[i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5)], -OFF[i], 0) for i in range(25)]); P = C = [total(a[x::5]) for x in range(5)]
    for e in (1, 2, 4, 8, 16, 32, 128): C = [C[x] ^ C[(x - e) % 5] ^ np.roll(C[(x + e) % 5], e % 64, 0) for x in range(5)]
    return np.array([a[i] ^ P[i % 5] ^ C[i % 5] for i in range(25)])
nx = lambda d: [i - i % 5 + (i + d) % 5 for i in range(25)]
chi = lambda a: a ^ mul(a[nx(1)] ^ ONE, a[nx(2)])
def gates(v):
    a = v[:1600].reshape(25, 64, 8); bk = lin_inv(a ^ mul(a[nx(1)] ^ ONE, chi(a)[nx(2)])).reshape(1600, 8)
    for t in range(3):
        if t: a = chi(lin(a))
        a = a.copy()
        for j in range(4): a[0][[z for z in range(64) if RC[3 * j + t] >> z & 1]] ^= v[1600 + j]
    pack = lambda u, w: total(mul(u.reshape(-1, w, 8), BETA[:w]), 1); sp = lambda u: np.concatenate([pack(u[:1088], 16), pack(u[1088:], 128)])
    return np.concatenate([ONE[None], sp(bk), sp(a.reshape(1600, 8)), mul(v[:46], v[64:110]), mul(pack(bk[:512] ^ bk[512:1024], 128), v[1620]), ZERO[None]])
# ---- h, strings, G
def blocks(m, tag, aligned=False):
    if aligned: n = -(-len(m) // 128); m += bytes(128 * n - len(m)); b = b''.join(m[128 * i:128 * i + 128] + bytes(8) for i in range(n))[:-8]
    else: n = -(-(len(m) + 8) // 136); b = m + bytes(136 * n - 8 - len(m))
    return b + bytes([tag, 0, 0, 0, 0, 0])
h = lambda b: TurboSHAKE256.new(data=b).read(64)
KEY = blake3(b'logged merges: G').digest(); G = lambda b, n=32: blake3(b, key=KEY).digest(n); le = lambda x, n: int(x).to_bytes(n, 'little')
d = sys.argv[1]; L = open(d + '/leaves.txt').read().split('\n'); PAY_CALLS, T_TXID = map(int, L[0].split()); LEAF = []
for l in L[1:3]: w = l.split(); n = list(map(int, w[1:])); LEAF.append(dict(id=bytes.fromhex(w[0]), step=n[0], grind=n[1:5], dual=dual(n[5:21]), gates=list(zip(n[21::2], n[22::2]))))
LEAF.append(LEAF[1])
# ---- types (Appendix A, Part 5). A layout lists, for each call, the call before it in its sponge and lane 16 of its block, if fixed
pad = lambda t: t | 0x1f << 48 | 0x80 << 56
class Type:
    def __init__(T, num, f, j, jw, ell, t, r, sub, b):
        T.num, T.f, T.G, T.W, T.ell, T.t, T.r, T.sub, T.b = num, f, j, jw, ell, t, r, sub, b; T.eight = f == 4; T.mu = 1 + T.eight; T.seed = 4 // T.mu; T.m = 196 + 4 * T.eight; T.vecs = 1 if T.eight else f
        T.side = 4 * j + 3 * jw; T.rows = 4 * j + 2 * jw; T.lanes = f * T.rows // T.mu; T.col = 8 * T.lanes; T.nb = -(-(T.col + 8) // 136); T.depth = (ell // sub).bit_length() - 1; T.family = 1 + max(T.vecs, 1)
        T.n2 = 5 * (T.side - 1) + 1; T.ng = T.mu * 1621 + r; T.nz = 2 * 1621 + 255 if T.eight else 1621 + 131; J = 2 * T.m - 1
        T.len = [64 * sub + 64, 2 * T.seed * T.ng, 16 * 380 * f, 16 * T.n2 * f] + ([16 * J * f, 16 * 13, 16 * 1621] if T.eight else [16 * (J + 1621) * f]) + [2 * T.nz]; T.R = len(T.len)
        per = 64 // t; T.cc = lambda q, b: 64 * (b // per) + t * (b % per) + q; n = t * (T.nb + T.depth); T.prev = [-1] * n; T.pad = [pad(2)] * n; used = set()
        for q in range(t):
            for b in range(T.nb): c = T.cc(q, b); used.add(c); T.prev[c] = T.cc(q, b - 1) if b else -1; T.pad[c] = pad(1) if b == T.nb - 1 else None
        free = [c for c in range(n) if c not in used]; T.pc = lambda q, k: free[q * T.depth + k]; T.at = []
        for i, ln in enumerate(T.len):
            al = i in (0, T.R - 1); k = -(-ln // 128) if al else -(-(ln + 8) // 136); T.at.append((len(T.prev), 64 if al else 68, k))
            for e in range(k): T.prev.append(len(T.prev) - 1 if i or e else -1); T.pad.append(pad(10 + i) if e == k - 1 else 0 if al else None)
        T.calls = len(T.prev)
b6 = lambda x: [10, 18, 10, 10, 10, x]
TYPE = {T.num: T for T in [Type(2, 2, 23, 1, 20480, 32, 135, 40, b6(15)), Type(3, 2, 24, 2, 20480, 32, 135, 40, b6(15)), Type(4, 2, 28, 2, 20480, 32, 135, 40, b6(15)), Type(5, 1, 28, 2, 65536, 21, 192, 32, b6(18)), Type(6, 4, 28, 2, 65536, 29, 690, 64, [10, 18] + [10] * 5 + [17])]}
ADMITS = {2: [0, 1], 3: [0, 2, 3, 5], 4: range(7), 5: range(7), 6: range(7)}; FAMILY = {0: 0, 1: 1, **{k: T.family for k, T in TYPE.items()}}
chain = G(bytes(32) + le(1, 1) + le(8190, 2) + le(64, 1) + le(62, 1) + le(PAY_CALLS, 2))
for l in LEAF[:2]: chain = G(chain + le(1, 1) + l['id'])
par = lambda T: b''.join(le(x, 4) for x in [T.num, T.f, T.G, T.W, T.ell, T.t, T.r, T.sub, T.m, sum(1 << a for a in ADMITS[T.num])] + T.b + [0] * (8 - len(T.b)))
for T in TYPE.values(): chain = G(chain + le(1, 1) + par(T)); assert all(TYPE[a].calls <= 64 * T.G - 16 for a in ADMITS[T.num] if a > 1)
for T in TYPE.values(): T.id = G(chain + le(2, 1) + par(T))
exec(open(__file__.replace('reference.py', 'reference_node.py')).read())
