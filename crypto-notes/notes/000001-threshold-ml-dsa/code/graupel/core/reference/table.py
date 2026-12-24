"""Section 7: rows, halves, the table's bytes, the dealer."""
import os, math, random
import numpy as np
from fractions import Fraction
from params import *
from hashes import G, Hash, nbits, num
from ring import eval_R1, eval_R2, coef_R1, coef_R2
import mldsa
from block import key_test, key_a, star
from appendix import ConjFactor, M_BAR4, M_PIBAR

# name, rows, ring, key, level, special primes, digit starts, source
ROWS = [
    ('signing-key', 1, 2, 'ok', 6, 0, None, None),
    ('zero', 3, 2, 'ok', 6, 0, None, None),
    ('lock', 20, 2, 'ok', 6, 2, (0, 3), None),
    ('relinearize', 6, 1, 'sk', 29, 5, (0, 5, 10, 15, 20, 25), 'square'),
    ('to-opening', 6, 1, 'ok', 6, 2, (0, 1, 2, 3, 4, 5), (1, 0, 0, 0)),
    ('rotate-16', 6, 1, 'sk', 29, 5, (0, 5, 10, 15, 20, 25), (449, 0, 0, 0)),
    ('frobenius', 6, 1, 'sk', 29, 5, (0, 5, 10, 15, 20, 25), (257, 2, 3, 5)),
    ('invert-zeta5', 3, 1, 'sk', 9, 4, (0, 3, 6), (1, 2, 0, 0)),
    ('rotate-source', 7, 1, 'sk', 29, 5, (0, 4, 8, 12, 16, 20, 25), (5, 0, 0, 0)),
    ('zeta11-source', 2, 1, 'sk', 18, 5, (0, 9), (1, 0, 0, 1)),
    ('invert-source', 3, 1, 'sk', 27, 5, (0, 9, 17), (511, 0, 2, 0)),
    ('seed', 3, 1, 'sk', 29, 0, None, None),
    ('conjugate-key', 5, 1, 'sk', 8, 0, None, None),
    ('gamma', 1, 1, 'sk', 6, 0, None, None),
]
KIND = {r[0]: r for r in ROWS}
SMALL = ('signing-key', 'zero', 'lock')
def primes_of(name):
    r = KIND[name]; return list(range(r[4])) + list(range(29, 29 + r[5]))
def entries_of(name): return 15360 if KIND[name][2] == 2 else 61440
def table_size(names=None):
    return SEED_BYTES + sum(r[1] * sum((entries_of(r[0]) * nbits(QS[i]) + 7) // 8 for i in primes_of(r[0])) for r in ROWS if names is None or r[0] in names)

# ---- fast packing and Uniform for moduli below 2^63 ----
def pack_np(v, M):
    b = nbits(M); v = np.ascontiguousarray(np.asarray(v).ravel(), dtype='<u8')
    assert v.size == 0 or int(v.max()) < M
    bits = np.unpackbits(v.view(np.uint8).reshape(-1, 8), axis=1, bitorder='little')[:, :b]
    return np.packbits(bits.ravel(), bitorder='little').tobytes()
def unpack_np(data, M, n):
    b = nbits(M)
    if len(data) != (n * b + 7) // 8: raise ValueError('length')
    bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder='little')
    if bits[n * b:].any(): raise ValueError('filling bit')
    full = np.zeros((n, 64), dtype=np.uint8); full[:, :b] = bits[:n * b].reshape(n, b)
    v = np.packbits(full, axis=1, bitorder='little').view('<u8').ravel().astype(np.int64)
    if n and int(v.max()) >= M: raise ValueError('value')
    return v
def uniform_np(stream, M, n):
    """Uniform of section 2. Each pass reads as many words as values are missing, so no word is read past the last value."""
    b = nbits(M); nb = (b + 7) // 8; out = []; have = 0; run = 0
    while have < n:
        k = n - have
        raw = np.frombuffer(stream.read(nb * k), dtype=np.uint8).reshape(k, nb)
        full = np.zeros((k, 8), dtype=np.uint8); full[:, :nb] = raw
        v = full.view('<u8').ravel() & np.uint64((1 << b) - 1); keep = v < np.uint64(M)
        at = np.flatnonzero(keep); gaps = np.diff(np.concatenate([[-1 - run], at, [k]])) - 1
        if gaps.max() >= DROP_CAP:                      # the cap: word by word
            o = []
            for x, kp in zip(v.tolist(), keep.tolist()):
                if kp: o.append(x); run = 0
                else:
                    run += 1
                    if run == DROP_CAP: o.append(0); run = 0
            v = np.array(o, dtype=np.uint64)
        else: v = v[keep]; run = int(gaps[-1])
        out.append(v); have += v.size
    return np.concatenate(out).astype(np.int64)
def pack_modQ(a):
    """a: (6, ...) residues -> six vectors, prime after prime."""
    return b''.join(pack_np(a[i], QS[i]) for i in range(6))

def half(seed, name, r, i):
    return uniform_np(G('uniform-half', seed, name, r, num(QS[i], 4)), QS[i], entries_of(name)).reshape(-1, 256)

def automorphism(x, e, a, b, c):
    """[e,a,b,c] on an element of R1 by coefficient (240, 256)."""
    x = np.asarray(x).reshape(4, 6, 10, 256); out = np.zeros_like(x)
    idx = (np.arange(256) * e) % 512
    sg = np.where(idx >= 256, -1, 1); out[..., idx % 256] = x * sg
    return np.roll(out, (a, b, c), axis=(0, 1, 2)).reshape(240, 256)

def table_hash(data):
    return Hash('table', b''.join(Hash('table-piece', data[o:o + 2**20]) for o in range(0, len(data), 2**20)))

def lock_secret_poly(g):
    out = np.zeros((60, 256), dtype=np.int64); out[:, :16] = np.asarray(g).reshape(60, 16); return out

def payload(name, r, i, sec):
    """Payload of row r of a kind at prime number i, in evaluation form. sec: the dealer's secrets."""
    _, _, ring, key, level, nsp, digits, src = KIND[name]; p = QS[i]
    ev = eval_R2 if ring == 2 else eval_R1
    if digits is not None:
        g = r % 2 if name == 'lock' else r
        ends = list(digits[1:]) + [level]
        if not (digits[g] <= i < ends[g]): return np.zeros((entries_of(name) // 256, 256), dtype=np.int64)
        Mp = math.prod(QS[29:29 + nsp]) % p
        if name == 'lock':
            j, h = r // 4, (r // 2) % 2
            s = eval_R2(lock_secret_poly(sec['g'][j]), i)
            if h: s = s * eval_R2(sec['ok'], i) % p
        elif src == 'square': s = eval_R1(sec['sk'], i)**2 % p
        else: s = eval_R1(automorphism(sec['sk'], *src), i)
        return s * Mp % p
    if name == 'signing-key':
        x = np.zeros((60, 256), dtype=np.int64); x[:5] = sec['s'][:5] * (((2 * Q + q) // (2 * q)) % p) % p
        return eval_R2(x, i)
    if name == 'zero': return np.zeros((60, 256), dtype=np.int64)
    if name == 'gamma':
        x = np.zeros((240, 256), dtype=np.int64); f = (2 * Q + P4) // (2 * P4)
        x[0, :128] = [int(g) * f % p for g in sec['Gamma']]
        return eval_R1(x, i)
    if name == 'conjugate-key':
        x = sum(ConjFactor(r, j)[:, None] * star(sec['s'][j])[None, :] for j in range(11))
        return eval_R1(x, i) * pow_pi_eval(i, -4) % p
    raise KeyError(name)

def pow_pi_eval(i, e):
    """pi^e in evaluation form at prime i, (240, 1): it depends on the zeta5 index alone."""
    from ring import ctx
    k = ctx(i); p = k.q
    vals = [sum(c * k.M5[a][ap] for ap, c in enumerate((-9, 16, -9, 16))) % p for a in range(4)]
    return np.repeat(np.array([pow(v, e, p) for v in vals], dtype=np.int64), 60)[:, None]

def make_row(seed, name, r, sec, err):
    """ct0 of the row at each of its primes, in the form in which the table writes it. err: integer error by coefficient."""
    ring, key = KIND[name][2], KIND[name][3]; out = []
    for i in primes_of(name):
        p = QS[i]; c1 = half(seed, name, r, i)
        if ring == 2:
            ph = (payload(name, r, i, sec) + eval_R2(err, i)) % p
            out.append(coef_R2((ph - eval_R2(c1, i) * eval_R2(sec['ok'], i)) % p, i))
        else:
            kk = eval_R1(sec['sk'], i) if key == 'sk' else np.tile(eval_R2(sec['ok'], i), (4, 1))
            if name == 'seed': ph = eval_R1(err, i) * pow_pi_eval(i, -1) % p
            else: ph = (payload(name, r, i, sec) + eval_R1(err, i)) % p
            out.append((ph - c1 * kk) % p)
    return out
def row_bytes(name, ct0): return b''.join(pack_np(ct0[k], QS[i]) for k, i in enumerate(primes_of(name)))

def load_small(data):
    """Reads the rows in R2 from the front of a table; returns them in evaluation form, both halves."""
    seed = data[:SEED_BYTES]; off = SEED_BYTES; rows = {}
    for name in SMALL:
        rows[name] = []
        for r in range(KIND[name][1]):
            c0 = []; c1 = []
            for i in primes_of(name):
                n = (15360 * nbits(QS[i]) + 7) // 8
                c0.append(eval_R2(unpack_np(data[off:off + n], QS[i], 15360).reshape(60, 256), i)); off += n
                c1.append(eval_R2(half(seed, name, r, i), i))
            rows[name].append((np.array(c0), np.array(c1)))
    z = [row[1] for row in rows['zero']]
    if np.any((z[0] == 0) & (z[1] == 0) & (z[2] == 0)): raise ValueError('zero rows vanish at an entry')
    return rows

# ---- the dealer ----
def gamma0():
    (n1, w1), (n2, w2) = TUNED['squares']
    return Fraction(w1 * n1 * w2 * n2 * P**8, 20480 * (w1 * n1 + w2 * n2) * (TUNED['K1'] * q)**2)
def gamma_bar(s):
    a = key_a(s); g = gamma0()
    return [g * (49 * int(a[0]) if k == 0 else 2 * int(a[k])) for k in range(128)]
def dgauss(rng, sigma, shape):
    t = int(13 * sigma) + 1; x = np.arange(-t, t + 1); w = np.exp(-x.astype(float)**2 / (2 * sigma * sigma))
    return rng.choice(x, size=shape, p=w / w.sum()).astype(np.int64)
def ternary(rng, p0, shape): return rng.choice([-1, 0, 1], size=shape, p=[(1 - p0) / 2, p0, (1 - p0) / 2]).astype(np.int64)
def embed_abs(x):
    """Sizes at all complex embeddings of an element of R2 or R1, shape (.., 6, 10, 256)."""
    n5 = x.shape[0] // 60
    X = np.exp(1j * np.pi * np.outer(np.arange(256), 2 * np.arange(256) + 1) / 256)
    v = (x.astype(complex) @ X).reshape(n5, 6, 10, 256)
    mat = lambda p, g: np.array([[np.exp(2j * np.pi * pow(g, a + b, p) / p) for b in range(p - 1)] for a in range(p - 1)])
    v = np.einsum('cd,abdt->abct', mat(11, 2), v); v = np.einsum('bd,adct->abct', mat(7, 3), v)
    if n5 == 4: v = np.einsum('ad,dbct->abct', mat(5, 2), v)
    return np.abs(v)

def deal(T, N, seedv, full=False):
    """Test dealer (numpy's generator stands for true randomness)."""
    rng = np.random.default_rng(seedv); rb = lambda n: rng.bytes(n)
    while True:
        key = mldsa.keygen_internal(rb(32)); s = np.concatenate([key['s1'], key['s2']])
        if key_test(s): break
    Gam = []
    for gb in gamma_bar(s):
        lo = math.ceil(gb - 27); xs = np.arange(lo, math.floor(gb + 27) + 1)
        w = np.exp(-np.array([float(x - gb) for x in xs.tolist()])**2 / 8); Gam.append(int(rng.choice(xs, p=w / w.sum())))
    while True:
        ok = ternary(rng, .5, (60, 256))
        if embed_abs(ok).max() <= 902.5: break
    while True:
        sk = ternary(rng, 15 / 16, (240, 256)); e = embed_abs(sk)
        if e.max() <= 643.8 and (e**2).sum(axis=3).max() <= 2255000 and (e**2).sum() / 2 <= 230680000: break
    g = []
    while len(g) < 5:
        x = ternary(rng, .5, 960)
        if (x * x).sum() <= 27**2: g.append(x)
    sec = dict(s=s, key=key, Gamma=Gam, ok=ok, sk=sk, g=g)
    sec['e_seed'] = dgauss(rng, 284.3, (3, 240, 256))
    seed = rb(SEED_BYTES); parts = [seed]
    for name, cnt, ring, *_ in ROWS:
        if not full and name not in SMALL: continue
        for r in range(cnt):
            err = sec['e_seed'][r] if name == 'seed' else dgauss(rng, 4.53, (60 if ring == 2 else 240, 256))
            parts.append(row_bytes(name, make_row(seed, name, r, sec, err)))
    table = b''.join(parts)
    handle = table_hash(table)
    group = handle + bytes([T, N]) + key['pk'] + table_hash(table)
    coef = [np.array([rng.integers(0, QS[i], (60, 256)) for i in range(6)]) for _ in range(T - 1)]
    pk_ = {(i, j): rb(32) for i in range(1, N + 1) for j in range(i + 1, N + 1)}
    keys = {}
    mods = np.array(QS[:6]).reshape(6, 1, 1)
    for i in range(1, N + 1):
        sh = np.zeros((6, 60, 256), dtype=np.int64)
        for c in reversed(coef): sh = (sh + c) * i % mods
        sh = (sh + ok[None]) % mods
        keys[i] = dict(group=group, i=i, share=pack_modQ(sh), ck=rb(32),
                       pair=[bytes(32) if j == i else pk_[min(i, j), max(i, j)] for j in range(1, N + 1)])
    return table, group, keys, sec
