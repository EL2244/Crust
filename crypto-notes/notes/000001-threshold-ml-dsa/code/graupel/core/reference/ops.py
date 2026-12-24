"""Sections 8 (block form, certificate) and 9 (operations under the opening key).
A ciphertext is a pair of int64 arrays (6, 60, 256) in evaluation form."""
import struct, math
import numpy as np
from fractions import Fraction
from params import *
from hashes import Hash, G
from ring import eval_R2, coef_R2, ntt_R, crt, ctx
from mldsa import intt_mod, ntt_mod
from table import pack_modQ, uniform_np
from appendix import Weights
from block import place, e_of, refused
from samplers import xpow

MODS = np.array(QS[:6], dtype=np.int64).reshape(6, 1, 1)
LOCKP = list(range(6)) + [29, 30]
def ev6(a): return np.array([eval_R2(a[i], i) for i in range(6)])
def co6(a): return np.array([coef_R2(a[i], i) for i in range(6)])
def poly6(a): return np.array([ntt_R(a, i) for i in range(6)])[:, None, :]
def add(x, y): return tuple((a + b) % MODS for a, b in zip(x, y))
def sub(x, y): return tuple((a - b) % MODS for a, b in zip(x, y))
def pmul(a, ct):
    e = poly6(a); return tuple(e * np.asarray(h, dtype=np.int64) % MODS for h in ct)

def CtHash(ct, form='coef'):
    f = co6 if form == 'coef' else (lambda a: a)
    return Hash('ciphertext', pack_modQ(f(np.asarray(ct[0], dtype=np.int64))), pack_modQ(f(np.asarray(ct[1], dtype=np.int64))))
def block_list(B):
    """The ciphertexts of a block in the order of BlockHash, each with the form in which it is hashed."""
    x = [(c, 'coef') for c in B['x']]
    u = [(c, 'eval') for k in range(7) for c in B['u'][k]]
    d = x + u + [(c, 'eval') for c in B['hot']] + [(B['heads'], 'eval')]
    assert len(d) == 137
    return d
def BlockHash(B):
    return Hash('ciphertexts', b''.join(CtHash(c, f) for c, f in block_list(B)), b''.join(struct.pack('<Q', b) for a in B['bounds'] for b in a))

def block_passes(bounds):
    """bounds: 7 lists of 14 bit patterns (unsigned 64-bit integers)."""
    t = TUNED['noise_thr_bits']
    for b in bounds:
        if any(b[i] > t[i] for i in range(3)) or any(x > t[1] for x in b[3:]): return False
        unit = Fraction(2)**TUNED['x_sumsq_round_log2']; s = 0
        for x in b[3:]:
            s += (math.ceil(Fraction(struct.unpack('<d', struct.pack('<Q', x))[0]) / unit) * unit)**2
        if s > Fraction(2)**TUNED['x_sumsq_bound_log2']: return False
    return True

def lagrange(i, S):
    lam = 1
    for j in S:
        if j != i: lam = lam * j * pow(j - i, -1, Q) % Q
    return lam
def Share(i, S, okshare, ct):
    """okshare in evaluation form; the share by coefficient, residues (6, 60, 256)."""
    lam = np.array([lagrange(i, S) % p for p in QS[:6]], dtype=np.int64).reshape(6, 1, 1)
    y = np.asarray(ct[1], dtype=np.int64) * okshare % MODS * lam % MODS
    if i == min(S): y = (y + ct[0]) % MODS
    return co6(y)
def ReadOut(shares, k):
    """shares: the eight shares of ct_x. Returns 2816 integers mod Q."""
    joined = [np.concatenate(shares[4 * c:4 * c + 4], axis=1) for c in range(2)]
    out = np.array([np.einsum('r,pra->pa', Weights(k, j), joined[place(k, j)[0] // 2]) % MODS[:, 0] for j in range(11)])
    return crt(out.transpose(1, 0, 2).reshape(6, 2816), range(6))

def Dot(a, U):
    a = np.asarray(a, dtype=np.int64); acc = (np.zeros((6, 60, 256), dtype=np.int64),) * 2
    for i in range(16):
        f = np.zeros(256, dtype=np.int64); f[0] = a[i]
        for m in range(1, 16): f[256 - 16 * m] = -a[16 * m + i]        # X^(-16m) = -X^(256-16m)
        if f.any(): acc = add(acc, pmul(f, U[i]))
    return acc
def Const(y):
    v = (2 * Q * y + P4) // (2 * P4)
    c0 = np.zeros((6, 60, 256), dtype=np.int64) + np.array([v % p for p in QS[:6]], dtype=np.int64).reshape(6, 1, 1)
    return (c0, np.zeros((6, 60, 256), dtype=np.int64))     # the unit 1 has 1 at each entry in evaluation form
def as_poly(v): out = np.zeros(256, dtype=np.int64); out[:len(v)] = v; return out
ONE = as_poly([1])
def ct_v_bare(B, k, c, ac, UG):
    x = pmul(xpow(ONE, -32 * k), B['heads'])
    return sub(sub(x, Dot(c, B['u'][k])), Dot(as_poly(ac), UG))
def ct_v(B, k, c, UG): return add(ct_v_bare(B, k, c, e_of(c), UG), Const(TUNED['E1']))
def ct_delta(cv, vp): return add(cv, Const(-vp % P4))
def ct_b_of(B, k, rf): return Dot(xpow(as_poly(rf), 32 * k), B['hot'])
def ct_b(B, k, vp): return ct_b_of(B, k, refused(vp))
def ct_z(c, row): return pmul(c, row)

def digits(ct):
    d = {}
    for h in range(2):
        co = co6(ct[h])
        for g in range(2):
            M = QS[3 * g] * QS[3 * g + 1] * QS[3 * g + 2]
            x = crt(co[3 * g:3 * g + 3], range(3 * g, 3 * g + 3)); x = np.where(x > M // 2, x - M, x)
            d[h, g] = [eval_R2((x % QS[i]).astype(np.int64), i) for i in LOCKP]
    return d
def Switch(j, ct, lock, d=None):
    d = d or digits(ct); out = []
    for s in range(2):
        y = []
        for n, i in enumerate(LOCKP):
            acc = sum(d[h, g][n] * lock[4 * j + 2 * h + g][s][n] % QS[i] for h in range(2) for g in range(2)) % QS[i]
            y.append(coef_R2(acc, i))
        r = crt(np.array(y[6:]), (29, 30)); r = np.where(r > QP // 2, r - QP, r).astype(np.int64)
        out.append(np.array([eval_R2((y[i] - r) % QS[i] * pow(QP, -1, QS[i]) % QS[i], i) for i in range(6)]))
    return tuple(out)

def lock_shape(n):
    nb = 4 if n <= 8 else 3 if n <= 32 else 2
    return nb, -(-256 // nb)
def Encode(pos, n, uk):
    nb, nc = lock_shape(n); x = int.from_bytes(uk, 'little'); out = np.zeros(nc * n, dtype=np.int64)
    out[pos * nc:(pos + 1) * nc] = [((x >> (nb * t)) & ((1 << nb) - 1)) << (11 - nb) for t in range(nc)]
    return out
def Decode(y, n):
    nb, nc = lock_shape(n); sym = ((np.asarray(y) + 2**(10 - nb)) % 2**11) // 2**(11 - nb)
    return [(sum(int(v) << (nb * t) for t, v in enumerate(sym[p * nc:(p + 1) * nc])) & (2**256 - 1)).to_bytes(32, 'little') for p in range(n)]
def lock_matrices(bid, j, ct, vp, n=None, lines=None):
    lines = lines or -(-lock_shape(n)[1] * n // 256); B = []
    for l in range(5):
        s = G('lock', bid, j, ct, l, vp // P**(3 - l) % P) if l < 4 else G('lock', bid, j, ct, 4)
        B.append((uniform_np(s, P, lines * 1024) - 384).reshape(lines, 4, 256))
    return B
def lock_products(cd, cb, lock):
    """ct[0..4] of LockShare (section 9.4)."""
    dd = digits(cd)
    return [Switch(j, cd, lock, dd) for j in range(4)] + [Switch(4, cb, lock)]
def LockHash(hv, cts):
    """Section 12.1. hv = CtHash(ct_v)."""
    return Hash('lock-ciphertexts', hv, *[Hash('ciphertext-half', pack_modQ(co6(c[1]))) for c in cts])
def LockShare(i, S, okshare, cts, B, n=None):
    """cts: the five outputs of Switch. n: the count of coordinates, n_c * |S| unless given."""
    n = n or lock_shape(len(S))[1] * len(S)
    tot = None
    for j, ct in enumerate(cts):
        y = Share(i, S, okshare, ct)[:, :, :16].reshape(6, 4, 240)
        f = []
        for p in range(6):
            k = ctx(p); col = np.zeros((4, 256), dtype=np.int64); col[:, :240] = y[p]
            prod = (ntt_mod(B[j], k.q, k.zetas) * ntt_mod(col, k.q, k.zetas)[None] % k.q).sum(axis=1) % k.q
            f.append(intt_mod(prod, k.q, k.zetas).ravel() * (pow(P, j, k.q) if j < 4 else 1) % k.q)
        f = np.array(f); tot = f if tot is None else (tot + f) % MODS[:, 0]
    return crt(tot[:, :n], range(6))
