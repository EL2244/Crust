"""A second implementation of FAEST v3.0.

The specification does not print the CRT tables, so this one reads those that the first
implementation regenerated. It is not constant time.

Conventions: a bit string b of length n is held either as bytes or as a Python int with
b[i] = (int >> i) & 1; bytes <-> int is little endian (bit i = bit i%8 of byte i//8).
Elements of F_{2^k} and polynomials in F2[x] are ints (bit i = coefficient of x^i), so
ToField / ToBits / ToPoly (Fig 3.4) are the identity on ints.
"""

import ctypes
import hashlib
import json
import os
import subprocess
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

HERE = os.path.dirname(os.path.abspath(__file__))
TABLES = os.path.join(HERE, "..", "..", "..", "lean", "tables")


def b2i(b):
    return int.from_bytes(b, "little")


def i2b(x, nbits):
    return x.to_bytes((nbits + 7) // 8, "little")


def bit(x, i):
    return (x >> i) & 1


def sl(x, a, b):
    return (x >> a) & ((1 << (b - a)) - 1)  # x[a..b)


def parity(x):
    return x.bit_count() & 1


# ---- F2[x] arithmetic
def clmul_py(a, b):
    r = 0
    while b:
        low = b & -b
        r ^= a * low
        b ^= low
    return r


def _load_c():
    so, src = os.path.join(HERE, "clmul.so"), os.path.join(HERE, "clmul.c")
    if not os.path.exists(so):
        tmp = so + ".%d" % os.getpid()
        subprocess.check_call(
            ["gcc", "-O2", "-mpclmul", "-msse2", "-shared", "-fPIC", src, "-o", tmp]
        )
        os.replace(tmp, so)
    lib = ctypes.CDLL(so)
    lib.clmul.argtypes = [
        ctypes.c_char_p,
        ctypes.c_int,
        ctypes.c_char_p,
        ctypes.c_int,
        ctypes.c_char_p,
    ]
    lib.clmul.restype = None
    f = lib.clmul
    buf = ctypes.create_string_buffer(256)

    def clmul_c(a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1:
            return b
        if b == 1:
            return a
        na, nb = (a.bit_length() + 63) >> 6, (b.bit_length() + 63) >> 6
        f(a.to_bytes(8 * na, "little"), na, b.to_bytes(8 * nb, "little"), nb, buf)
        return int.from_bytes(buf.raw[: 8 * (na + nb)], "little")

    return clmul_c


try:
    clmul = clmul_py if os.environ.get("FAEST_PUREPY") else _load_c()
except Exception:
    clmul = clmul_py


def polymod(a, m):
    dm = m.bit_length()
    while a.bit_length() >= dm:
        a ^= m << (a.bit_length() - dm)
    return a


# Section 3.2: P_k = x^k + sum of x^e
P_LOW = {
    8: (4, 3, 1, 0),
    128: (7, 2, 1, 0),
    192: (7, 2, 1, 0),
    256: (10, 5, 2, 0),
    384: (12, 3, 2, 0),
    576: (13, 4, 3, 0),
    768: (19, 17, 4, 0),
}


def field_mul(k):
    e1, e2, e3, _ = P_LOW[k]
    mask = (1 << k) - 1

    def mul(a, b):
        r = clmul(a, b)
        h = r >> k
        while h:
            r = (r & mask) ^ h ^ (h << e1) ^ (h << e2) ^ (h << e3)
            h = r >> k
        return r

    return mul


# Appendix A.1
ALPHA8 = {
    128: b2i(bytes.fromhex("0dce6055ace83fa11c9a97a955853d05")),
    192: b2i(bytes.fromhex("6397386fd5a3c8cceabd6e966cd765e662366b0e14c80b31")),
    256: b2i(bytes.fromhex("e7fede0b42889796674e47a0388dd6be6ae1f1f8459822df3358c920cfa8c904")),
}

# ---- parameters (Tables 3.1-3.3, 5.1)
# EM, lambda, ell, tau, grinding bits, T_open, n_leafcom, n_mult, key bytes, signature bytes
TABLE32 = {
    "128s": (False, 128, 960, 11, 7, 102, 3, 312, 32, 4066),
    "128f": (False, 128, 960, 17, 8, 108, 3, 312, 32, 5170),
    "192s": (False, 192, 1728, 16, 12, 162, 3, 504, 48, 9410),
    "192f": (False, 192, 1728, 24, 8, 163, 3, 504, 48, 11738),
    "256s": (False, 256, 2208, 22, 6, 225, 3, 696, 48, 16626),
    "256f": (False, 256, 2208, 33, 8, 229, 3, 704, 48, 20856),
    "EM-128s": (True, 128, 640, 11, 7, 103, 2, 312, 32, 3466),
    "EM-128f": (True, 128, 640, 17, 8, 105, 2, 312, 32, 4170),
    "EM-192s": (True, 192, 1152, 16, 8, 162, 2, 504, 48, 7874),
    "EM-192f": (True, 192, 1152, 25, 8, 171, 2, 504, 48, 9818),
    "EM-256s": (True, 256, 1792, 22, 6, 218, 2, 696, 64, 14554),
    "EM-256f": (True, 256, 1792, 33, 8, 229, 2, 704, 64, 18084),
}


class Params:
    def __init__(p, name):
        p.name = name
        (
            p.EM,
            p.lam,
            ell_tab,
            p.tau,
            p.wgrind,
            p.Topen,
            p.nleafcom,
            p.nmult,
            p.pk_bytes,
            p.sig_bytes,
        ) = TABLE32[name]
        lam = p.lam
        p.dzk = 7
        p.Nk = lam // 32
        p.Nst = lam // 32 if p.EM else 4
        p.Nst_bytes, p.Nst_bits = 4 * p.Nst, 32 * p.Nst
        p.beta = -(-lam // p.Nst_bits)
        p.R = max(p.Nk, p.Nst) + 6
        p.Ske = 0 if p.EM else 56 - lam // 8 + 28 * (lam // 256)
        p.Senc = 4 * p.Nst * p.R
        p.lke = lam + 8 * p.Ske
        p.lenc = (p.R // 2 - 1) * p.Nst_bits
        p.ell = p.lke + p.beta * p.lenc
        assert p.ell == ell_tab
        p.C = p.ell + 2 * p.Ske + p.beta * p.Senc // 2 + 1
        p.nD = lam - p.wgrind
        p.tau1 = p.nD % p.tau
        p.tau0 = p.tau - p.tau1
        p.k = p.nD // p.tau + 1
        p.d = [p.k if i < p.tau1 else p.k - 1 for i in range(p.tau)]
        p.d0 = max(p.d)
        p.N = [1 << di for di in p.d]
        p.L = sum(p.N)
        p.nmask = p.dzk + 3
        p.nmult_bar = 8 * (-(-p.nmult // 8))
        p.lhat = p.ell + p.nmask * p.d0
        size = (
            p.tau * p.ell
            + p.nmask * p.nmult_bar
            + 4 * lam
            + (p.dzk - 1) * lam
            + p.Topen * lam
            + p.nleafcom * lam * p.tau
            + lam
            + 128
            + 32
        )
        assert size == 8 * p.sig_bytes, (name, size / 8)
        t = json.load(open(os.path.join(TABLES, "t_%d_%d_%d.json" % (lam, p.tau, p.wgrind))))
        h = lambda l: [int(x, 16) for x in l]
        p.M, p.Mtree = h(t["M"]), int(t["Mt"], 16)
        p.Wcrt_cols, p.Wtree, p.Wgate, p.F, p.G = (
            h(t["Wc"]),
            h(t["Wt"]),
            h(t["Wg"]),
            h(t["F"]),
            h(t["G"]),
        )
        assert len(p.F) == len(p.G) == p.nmult and len(p.Wcrt_cols) == p.nD
        assert [m.bit_length() - 1 for m in p.M] == p.d
        p.mul = field_mul(lam)
        p.mul3 = field_mul(3 * lam)
        p.a8pow = [1]
        for _ in range(7):
            p.a8pow.append(p.mul(p.a8pow[-1], ALPHA8[lam]))
        p.shake = hashlib.shake_128 if lam == 128 else hashlib.shake_256


def ByteCombine(p, byte):  # Fig 3.4
    r = 0
    for i in range(8):
        if bit(byte, i):
            r ^= p.a8pow[i]
    return r


def matvec_rows(rows, v):
    r = 0
    for i, row in enumerate(rows):
        r |= parity(row & v) << i
    return r


def matvec_cols(cols, v):
    r = 0
    j = 0
    while v:
        if v & 1:
            r ^= cols[j]
        v >>= 1
        j += 1
    return r


# ---- Section 3.3
def PRG(sd, iv, twk, m):
    """Fig 3.6. sd, iv bytes; twk int; returns ceil(m/8) bytes with unused top bits cleared."""
    h = -(-m // 128)
    iv0 = b2i(iv[0:4])
    rest = iv[4:12] + ((b2i(iv[12:16]) + twk) % 2**32).to_bytes(4, "little")
    blocks = b"".join(((iv0 + i) % 2**32).to_bytes(4, "little") + rest for i in range(h))
    out = Cipher(algorithms.AES(sd), modes.ECB()).encryptor().update(blocks)
    if m % 8 == 0:
        return out[: m // 8]
    return i2b(sl(b2i(out), 0, m), m)


def H(p, i, m, nbits):
    return p.shake(m + bytes([i])).digest(nbits // 8)


def H0(p, iv):
    return H(p, 0, iv, 3 * p.lam)


def H1(p, m):
    return H(p, 1, m, 2 * p.lam)


def H2(p, j, m, nbits):
    return H(p, 8 + j, m, nbits)


def H3(p, m):
    return H(p, 3, m, p.lam + 128)


def H4(p, m):
    return H(p, 4, m, 128)


def H5(p, iv, e, Lab):
    out = p.shake(iv + i2b(e, 32) + i2b(Lab, p.lam) + bytes([5])).digest((p.nmask + 7) // 8)
    return sl(b2i(out), 0, p.nmask)


# ---- Section 4.1: AES / Rijndael
mul8 = lambda a, b: polymod(clmul_py(a, b), 0x11B)


def _sbox():
    s = []
    for x in range(256):
        inv = 0 if x == 0 else next(y for y in range(1, 256) if mul8(x, y) == 1)
        o = 0
        for i in range(8):
            o |= (
                bit(inv, i)
                ^ bit(inv, (i + 4) % 8)
                ^ bit(inv, (i + 5) % 8)
                ^ bit(inv, (i + 6) % 8)
                ^ bit(inv, (i + 7) % 8)
                ^ bit(0x63, i)
            ) << i
        s.append(o)
    return s


SBOX = _sbox()
RCON = [1]
for _ in range(31):
    RCON.append(mul8(RCON[-1], 2))


def KeyExpansion(p, k):  # Fig 4.2; words are lists of 4 bytes
    kb = [list(k[4 * i : 4 * i + 4]) for i in range(p.Nk)]
    for i in range(p.Nk, p.Nst * (p.R + 1)):
        tmp = list(kb[i - 1])
        if i % p.Nk == 0:
            tmp = [SBOX[b] for b in tmp[1:] + tmp[:1]]
            tmp[0] ^= RCON[i // p.Nk - 1]
        if p.Nk > 6 and i % p.Nk == 4:
            tmp = [SBOX[b] for b in tmp]
        kb.append([a ^ b for a, b in zip(kb[i - p.Nk], tmp)])
    return kb


def shift_of(p, r):
    return r + 1 if (p.Nst == 8 and r >= 2) else r


def AddRoundKey(p, st, kb, rnd):
    return [st[4 * c + r] ^ kb[rnd * p.Nst + c][r] for c in range(p.Nst) for r in range(4)]


def SubBytes(st):
    return [SBOX[b] for b in st]


def ShiftRows(p, st):
    return [st[4 * ((c + shift_of(p, r)) % p.Nst) + r] for c in range(p.Nst) for r in range(4)]


MC = [[2, 3, 1, 1], [1, 2, 3, 1], [1, 1, 2, 3], [3, 1, 1, 2]]


def MixColumns(p, st):
    o = []
    for c in range(p.Nst):
        for r in range(4):
            v = 0
            for t in range(4):
                v ^= mul8(MC[r][t], st[4 * c + t])
            o.append(v)
    return o


def Encrypt(p, inp, kb):  # Fig 4.3
    st = AddRoundKey(p, list(inp), kb, 0)
    for r in range(1, p.R):
        st = AddRoundKey(p, MixColumns(p, ShiftRows(p, SubBytes(st))), kb, r)
    return bytes(AddRoundKey(p, ShiftRows(p, SubBytes(st)), kb, p.R))


def xor1(x):
    return bytes([x[0] ^ 1]) + x[1:]


def OWF(p, k, x):  # Section 3.1.1
    if p.EM:
        return bytes(a ^ b for a, b in zip(Encrypt(p, k, KeyExpansion(p, x)), k))
    kb = KeyExpansion(p, k)
    y = Encrypt(p, x, kb)
    if p.beta == 2:
        y += Encrypt(p, xor1(x), kb)
    return y


# ---- Section 4.2 (Fig 4.4)
def horner(p, s, x0):
    y = 0
    for v in x0:
        y = p.mul(y, s) ^ v  # sum s^{n-1-i} x0[i]
    return y


def VOLEHash(p, sd, x0, x1):
    lam = p.lam
    sd = b2i(sd)
    assert len(x0) == p.ell + p.dzk - 1 and len(x1) == 4
    r = [sl(sd, i * lam, (i + 1) * lam) for i in range(4)]
    s = [sl(sd, (4 + i) * lam, (5 + i) * lam) for i in range(4)] + [sl(sd, 8 * lam, 8 * lam + 64)]
    y = [horner(p, s[j], x0) for j in range(5)]
    return [p.mul(r[j], y[0]) ^ y[j + 1] ^ x1[j] for j in range(4)]


def ZKHash(p, sd, x0, x1):
    lam = p.lam
    sd = b2i(sd)
    assert len(x0) == p.C
    r0, r1, s, t = (
        sl(sd, 0, lam),
        sl(sd, lam, 2 * lam),
        sl(sd, 2 * lam, 3 * lam),
        sl(sd, 3 * lam, 3 * lam + 64),
    )
    return p.mul(r0, horner(p, s, x0)) ^ p.mul(r1, horner(p, t, x0)) ^ x1


# ---- Section 5
def PosInTree(p, i, j):  # Fig 5.2
    if j < 2 ** (p.k - 1):
        return p.L - 1 + p.tau * j + i
    return p.L - 1 + p.tau * 2 ** (p.k - 1) + p.tau1 * (j % 2 ** (p.k - 1)) + i


def LeafCommit(p, r, iv, twk, uhash):  # Fig 5.3
    lb = p.lam // 8
    if p.EM:
        return r, PRG(r, iv, twk, 2 * p.lam)
    o = PRG(r, iv, twk, 4 * p.lam)
    sd, x1 = o[:lb], o[lb:]
    return sd, i2b(p.mul3(b2i(sd), uhash) ^ b2i(x1), 3 * p.lam)


def BAVC_Commit(p, r, iv):  # Fig 5.4
    lb = p.lam // 8
    L = p.L
    uhash = None if p.EM else b2i(H0(p, iv))
    k = [None] * (2 * L - 1)
    k[0] = r
    for a in range(L - 1):
        o = PRG(k[a], iv, a, 2 * p.lam)
        k[2 * a + 1], k[2 * a + 2] = o[:lb], o[lb:]
    sd, com, h = [], [], []
    for i in range(p.tau):
        pr = [LeafCommit(p, k[PosInTree(p, i, j)], iv, i + L - 1, uhash) for j in range(p.N[i])]
        sd.append([a for a, _ in pr])
        com.append([b for _, b in pr])
        h.append(H1(p, b"".join(com[i])))
    return H1(p, b"".join(h)), (k, com), sd


def BAVC_Open(p, decom, I):
    k, com = decom
    L = p.L
    out = [com[i][I[i]] for i in range(p.tau)]
    S = bytearray(2 * L - 1)
    nh = 0
    for i in range(p.tau):
        a = PosInTree(p, i, I[i])
        S[a] = 1
        nh += 1
        while a > 0 and S[(a - 1) // 2] == 0:
            a = (a - 1) // 2
            S[a] = 1
            nh += 1
    if nh - 2 * p.tau + 1 > p.Topen:
        return None
    for i in range(L - 2, -1, -1):
        if S[2 * i + 1] ^ S[2 * i + 2]:
            out.append(k[2 * i + 1 + S[2 * i + 1]])
    out = b"".join(out)
    total = (p.nleafcom * p.tau + p.Topen) * p.lam // 8
    assert len(out) <= total
    return out + bytes(total - len(out))


def BAVC_Reconstruct(p, decomI, I, iv):  # Fig 5.5
    lb = p.lam // 8
    L = p.L
    cl = p.nleafcom * lb
    coms = [decomI[i * cl : (i + 1) * cl] for i in range(p.tau)]
    nodes = decomI[p.tau * cl :]
    uhash = None if p.EM else b2i(H0(p, iv))
    S = bytearray(2 * L - 1)
    k = [None] * (2 * L - 1)
    for i in range(p.tau):
        S[PosInTree(p, i, I[i])] = 1
    for i in range(L - 2, -1, -1):
        S[i] = S[2 * i + 1] | S[2 * i + 2]
        if S[2 * i + 1] ^ S[2 * i + 2]:
            if len(nodes) == 0:
                return None
            k[2 * i + 1 + S[2 * i + 1]] = nodes[:lb]
            nodes = nodes[lb:]
    if any(nodes):
        return None
    for i in range(L - 1):
        if S[i] == 0:
            o = PRG(k[i], iv, i, 2 * p.lam)
            k[2 * i + 1], k[2 * i + 2] = o[:lb], o[lb:]
    sd, h = [], []
    for i in range(p.tau):
        sdi, hi = [], []
        for j in range(p.N[i]):
            a = PosInTree(p, i, j)
            if S[a]:
                s, c = None, coms[i]
            else:
                s, c = LeafCommit(p, k[a], iv, i + L - 1, uhash)
            sdi.append(s)
            hi.append(c)
        sd.append(sdi)
        h.append(H1(p, b"".join(hi)))
    return H1(p, b"".join(h)), sd


def ConvertToVOLE(sd, iv, twk, lhat):  # Fig 5.6
    N = len(sd)
    d = N.bit_length() - 1
    r = [0 if s is None else b2i(PRG(s, iv, twk, lhat)) for s in sd]
    v = [0] * d
    for j in range(d):
        nxt = []
        for i in range(N >> (j + 1)):
            v[j] ^= r[2 * i + 1]
            nxt.append(r[2 * i] ^ r[2 * i + 1])
        r = nxt
    return r[0], v


def DecodeAllChall3(p, chall):  # Fig 5.7
    c = b2i(chall)
    if sl(c, p.lam - p.wgrind, p.lam) != 0:
        return None
    out = []
    for i in range(p.tau):
        lo = i * p.k if i < p.tau1 else p.tau1 * p.k + (i - p.tau1) * (p.k - 1)
        out.append(sl(c, lo, lo + p.d[i]))
    return out


# ---- Section 6
def row(cols, j):
    r = 0
    for c, col in enumerate(cols):
        r |= bit(col, j) << c
    return r


def tree_shares(p, Vs, m):
    """(r~_{m,0} || ... || r~_{m,tau-1}); Fig 6.2 line 17 / Fig 6.3 line 19"""
    lm = p.ell + m * p.d0
    out = 0
    pos = 0
    for i in range(p.tau):
        acc = 0
        for t in range(p.d[i]):
            acc ^= row(Vs[i], lm + t) << t
        out |= polymod(acc, p.M[i]) << pos
        pos += p.d[i]
    return out


def lift_rows(p, cols):
    """row j -> W_crt * (row j of [V_0 ... V_{tau-1}]), j in [0..ell)"""
    out = [0] * p.ell
    for c, col in enumerate(cols):
        w = p.Wcrt_cols[c]
        s = bin(sl(col, 0, p.ell))[:1:-1]
        for j, ch in enumerate(s):
            if ch == "1":
                out[j] ^= w
    return out


def VOLECommit(p, r, iv):  # Fig 6.2
    lam, ell = p.lam, p.ell
    com, decom, sd = BAVC_Commit(p, r, iv)
    us, Vs = [], []
    for i in range(p.tau):
        ui, vi = ConvertToVOLE(sd[i], iv, i + 2**31, p.lhat)
        us.append(ui)
        Vs.append(vi)
    u = sl(us[0], 0, ell)
    c = [u ^ sl(us[i], 0, ell) for i in range(1, p.tau)]
    uhi_all = b2i(PRG(r, iv, 2**31 - 1, p.nmask * p.wgrind))
    ubar, rt = [], []
    for m in range(p.nmask):
        lm = ell + m * p.d0
        ulow = 0
        pos = 0
        for i in range(p.tau):
            ulow |= sl(us[i], lm, lm + p.d[i]) << pos
            pos += p.d[i]
        uhi = sl(uhi_all, m * p.wgrind, (m + 1) * p.wgrind)
        ub = matvec_cols(p.Wcrt_cols, ulow) ^ clmul_py(p.Mtree, uhi)
        assert ub.bit_length() <= lam
        ubar.append(ub)
        rt.append(tree_shares(p, Vs, m))
    cols = [col for Vi in Vs for col in Vi]
    a = [sl(col, 0, lam) for col in cols]
    vt = [0] * p.nmask
    cm = [0] * p.nmask
    for e in range(p.nmult):
        L0 = matvec_cols(a, p.G[e])
        L1 = L0 ^ sl(u, 0, lam)
        h0, h1 = H5(p, iv, e, L0), H5(p, iv, e, L1)
        for m in range(p.nmask):
            vt[m] |= bit(h0, m) << e
            cm[m] |= (bit(h0, m) ^ bit(h1, m) ^ parity(p.F[e] & ubar[m])) << e
    vbar = [matvec_rows(p.Wtree, rt[m]) ^ matvec_rows(p.Wgate, vt[m]) for m in range(p.nmask)]
    return com, decom, c, cm, u, lift_rows(p, cols), ubar, vbar


def VOLEReconstruct(p, chall3, decomI, c, cm, iv):  # Fig 6.3
    lam = p.lam
    I = DecodeAllChall3(p, chall3)
    if I is None:
        return None
    rec = BAVC_Reconstruct(p, decomI, I, iv)
    if rec is None:
        return None
    com, sd = rec
    Qs = []
    Dp = 0
    pos = 0
    for i in range(p.tau):
        sdp = [None] + [sd[i][j ^ I[i]] for j in range(1, p.N[i])]
        _, q = ConvertToVOLE(sdp, iv, i + 2**31, p.lhat)
        if i >= 1:
            q = [q[t] ^ (c[i - 1] if bit(I[i], t) else 0) for t in range(p.d[i])]
        Qs.append(q)
        Dp |= I[i] << pos
        pos += p.d[i]
    Delta = matvec_cols(p.Wcrt_cols, Dp)
    rt = [tree_shares(p, Qs, m) for m in range(p.nmask)]
    cols = [col for Qi in Qs for col in Qi]
    a = [sl(col, 0, lam) for col in cols]
    qt = [0] * p.nmask
    for e in range(p.nmult):
        g = parity(p.G[e] & Dp)
        he = H5(p, iv, e, matvec_cols(a, p.G[e]))
        for m in range(p.nmask):
            qt[m] |= (bit(he, m) ^ (g & bit(cm[m], e))) << e
    qbar = [matvec_rows(p.Wtree, rt[m]) ^ matvec_rows(p.Wgate, qt[m]) for m in range(p.nmask)]
    return com, lift_rows(p, cols), qbar, Delta


# ---- Section 7: VOLE-ZK operations (Figs 7.1, 7.3)
class Signer:
    """a degree-d commitment is the tuple of d+1 coefficients (x_0, ..., x_{d-1}, x)"""

    def __init__(z, p):
        z.p = p

    def add(z, a, b):
        d = max(len(a), len(b))
        a = (0,) * (d - len(a)) + a
        b = (0,) * (d - len(b)) + b
        return tuple(s ^ t for s, t in zip(a, b))

    def addc(z, a, c):
        return a[:-1] + (a[-1] ^ c,)

    def scal(z, a, c):
        return tuple(z.p.mul(s, c) for s in a)

    def mul(z, a, b):
        o = [0] * (len(a) + len(b) - 1)
        for i, s in enumerate(a):
            for j, t in enumerate(b):
                o[i + j] ^= z.p.mul(s, t)
        return tuple(o)

    def const(z, x):
        return (0, x)

    def lift(z, a, f):
        if a[-1] != 0:
            z.violated = True
        return (0,) * f + a[:-1] + (0,)

    violated = False


class Verifier:
    """a degree-d commitment is (d, gamma)"""

    def __init__(z, p, Delta):
        z.p = p
        z.D = [1]
        for _ in range(p.dzk):
            z.D.append(p.mul(z.D[-1], Delta))

    def add(z, a, b):
        d = max(a[0], b[0])
        m = z.p.mul
        return (d, m(z.D[d - a[0]], a[1]) ^ m(z.D[d - b[0]], b[1]))

    def addc(z, a, c):
        return (a[0], a[1] ^ z.p.mul(z.D[a[0]], c))

    def scal(z, a, c):
        return (a[0], z.p.mul(a[1], c))

    def mul(z, a, b):
        return (a[0] + b[0], z.p.mul(a[1], b[1]))

    def const(z, x):
        return (1, z.p.mul(x, z.D[1]))

    def lift(z, a, f):
        return (a[0] + f, z.p.mul(a[1], z.D[f]))


def zsum(z, *xs):
    r = xs[0]
    for x in xs[1:]:
        r = z.add(r, x)
    return r


def const_bits(z, bs):
    return [z.const(bit(b, i)) for b in bs for i in range(8)]


def ZK_ByteCombine(z, x):  # Fig 7.4
    return zsum(z, *[z.scal(x[i], z.p.a8pow[i]) for i in range(8)])


SQ = [(0, 4, 6), (4, 6, 7), (1, 5), (4, 5, 6, 7), (2, 4, 7), (5, 6), (3, 5), (6, 7)]


def SquareBits(z, x):  # Fig 7.5
    return [zsum(z, *[x[i] for i in t]) for t in SQ]


def SquareAndCombine(z, x):
    return ZK_ByteCombine(z, SquareBits(z, x))


def Conjugates(z, s):
    y = []
    for i in range(z.p.Nst_bytes):
        x = s[8 * i : 8 * i + 8]
        yi = []
        for j in range(7):
            yi.append(ZK_ByteCombine(z, x))
            x = SquareBits(z, x)
        yi.append(ZK_ByteCombine(z, x))
        y.append(yi)
    return y


def InverseAffine(z, s, n):  # Fig 7.6
    o = []
    for i in range(n):
        x = s[8 * i : 8 * i + 8]
        for j in range(8):
            o.append(
                zsum(
                    z,
                    x[(j - 1) % 8],
                    x[(j - 3) % 8],
                    x[(j - 6) % 8],
                    z.const(1 if j in (0, 2) else 0),
                )
            )
    return o


def InverseSBoxEval(z, bits):  # Fig 7.7
    cj = Conjugates(z, InverseAffine(z, bits, z.p.Nst_bytes))
    b = []
    for j in range(z.p.Nst_bytes):
        t = cj[j][1]
        for i in range(2, 8):
            t = z.mul(t, cj[j][i])
        b.append(t)
    return b


CHI = (0x05, 0x09, 0xF9, 0x25, 0xF4, 0x01, 0xB5, 0x8F, 0x63)


def SBoxEval(z, bits):
    cj = Conjugates(z, bits)
    zeta = [ByteCombine(z.p, c) for c in CHI]
    out = []
    for j in range(z.p.Nst_bytes):
        s = cj[j]
        p1 = [z.mul(s[2 * i], s[2 * i + 1]) for i in range(4)]
        f1 = [
            z.add(z.scal(s[2 * i + 1], zeta[2 * i]), z.scal(s[2 * i], zeta[2 * i + 1]))
            for i in range(4)
        ]
        p2 = [z.mul(p1[2 * i], p1[2 * i + 1]) for i in range(2)]
        f2 = [
            z.add(z.mul(f1[2 * i], p1[2 * i + 1]), z.mul(f1[2 * i + 1], p1[2 * i]))
            for i in range(2)
        ]
        out.append(z.addc(z.add(z.mul(f2[0], p2[1]), z.mul(f2[1], p2[0])), zeta[8]))
    return out


def ZK_MixColumns(z, x):  # Fig 7.8
    nu = {t: ByteCombine(z.p, t) for t in (1, 2, 3)}
    return [
        zsum(z, *[z.scal(x[4 * c + t], nu[MC[r][t]]) for t in range(4)])
        for c in range(z.p.Nst)
        for r in range(4)
    ]


def ZK_BitwiseMixColumns(z, s):  # Fig 7.9
    o = []
    for c in range(z.p.Nst):
        a = [s[32 * c + 8 * r : 32 * c + 8 * r + 8] for r in range(4)]
        b = [
            [t[7], z.add(t[0], t[7]), t[1], z.add(t[2], t[7]), z.add(t[3], t[7]), t[4], t[5], t[6]]
            for t in a
        ]
        for terms in (
            (b[0], a[3], a[2], b[1], a[1]),
            (b[1], a[0], a[3], b[2], a[2]),
            (b[2], a[1], a[0], b[3], a[3]),
            (b[3], a[2], a[1], b[0], a[0]),
        ):
            o += [zsum(z, *[t[i] for t in terms]) for i in range(8)]
    return o


def ZK_ShiftRows(z, s):  # Fig 7.10
    Nst = z.p.Nst
    o = [None] * (4 * Nst)
    for r in range(4):
        for c in range(Nst):
            if Nst != 8 or r in (0, 1):
                o[4 * c + r] = s[4 * ((c + r) % Nst) + r]
            else:
                o[4 * c + r] = s[4 * ((c + r + 1) % Nst) + r]
    return o


def ZK_InverseShiftRows(z, s):  # Fig 7.11
    Nst = z.p.Nst
    o = [None] * (32 * Nst)
    for r in range(4):
        for c in range(Nst):
            i = (
                4 * ((c - r) % Nst) + r
                if (Nst != 8 or r in (0, 1))
                else 4 * ((c - r - 1) % Nst) + r
            )
            o[8 * (4 * c + r) : 8 * (4 * c + r) + 8] = s[8 * i : 8 * i + 8]
    return o


def ZK_AddRoundKey(z, s, k):  # Fig 7.12
    return [z.add(s[i], k[i]) for i in range(z.p.Nst_bits)]


def ZK_AddRoundKeyBytes(z, s, k):
    return [z.add(s[i], ZK_ByteCombine(z, k[8 * i : 8 * i + 8])) for i in range(z.p.Nst_bytes)]


def ExtendWitness(p, k, x):  # Fig 7.13
    if not p.EM:
        kb = KeyExpansion(p, k)
        w = [b for wd in kb[: p.Nk] for b in wd]
        ik = p.Nk
        for j in range(p.Ske // 4):
            w += kb[ik]
            ik += 6 if p.lam == 192 else 4
        ins = [x, xor1(x)][: p.beta]
    else:
        kb = KeyExpansion(p, x)
        w = list(k)
        ins = [k]
    for b in range(p.beta):
        st = AddRoundKey(p, list(ins[b]), kb, 0)
        for j in range(1, p.R - 1):
            st = ShiftRows(p, SubBytes(st))
            if j % 2 == 0:
                w += st
            st = AddRoundKey(p, MixColumns(p, st), kb, j)
    assert 8 * len(w) == p.ell
    return bytes(w)


def KeyExpFwd(z, w):  # Fig 7.14
    p = z.p
    y = list(w[: p.lam])
    iwd = p.lam
    for j in range(p.Nk, 4 * (p.R + 1)):
        if j % p.Nk == 0 or (p.Nk > 6 and j % p.Nk == 4):
            y += w[iwd : iwd + 32]
            iwd += 32
        else:
            y += [z.add(y[32 * (j - p.Nk) + i], y[32 * (j - 1) + i]) for i in range(32)]
    assert len(y) == (p.R + 1) * 128
    return y


def KeyExpBkwd(z, x, xkey):  # Fig 7.15
    p = z.p
    y = []
    iwd = 0
    rconEvry = 4 * (p.lam // 128)
    for j in range(p.Ske):
        xt = []
        for i in range(8):
            t = z.add(x[8 * j + i], xkey[iwd + 8 * (j % 4) + i])
            if j % rconEvry == 0:
                t = z.addc(t, bit(RCON[j // rconEvry], i))
            xt.append(t)
        y += InverseAffine(z, xt, 1)
        if j % 4 == 3:
            iwd += 192 if p.lam == 192 else 128
    return y


def KeyExpCstrnts(z, w):  # Fig 7.16
    p = z.p
    k = KeyExpFwd(z, w)
    wb = KeyExpBkwd(z, w[p.lam :], k)
    iwd = 32 * (p.Nk - 1)
    rot = True
    out = []
    for j in range(p.Ske // 4):
        kh, ks, wh, ws = [None] * 4, [None] * 4, [None] * 4, [None] * 4
        for r in range(4):
            rp = (r + 3) % 4 if rot else r
            kh[rp] = ZK_ByteCombine(z, k[iwd + 8 * r : iwd + 8 * r + 8])
            ks[rp] = SquareAndCombine(z, k[iwd + 8 * r : iwd + 8 * r + 8])
            wh[r] = ZK_ByteCombine(z, wb[32 * j + 8 * r : 32 * j + 8 * r + 8])
            ws[r] = SquareAndCombine(z, wb[32 * j + 8 * r : 32 * j + 8 * r + 8])
        if p.lam == 256:
            rot = not rot
        for r in range(4):
            out.append(z.add(z.mul(ks[r], wh[r]), kh[r]))
            out.append(z.add(z.mul(kh[r], ws[r]), wh[r]))
        iwd += 192 if p.lam == 192 else 128
    return out, k


def EncCstrnts(z, inp, out, w, k):  # Fig 7.17
    p = z.p
    nb = p.Nst_bits
    zs = []
    sb = ZK_AddRoundKey(z, inp, k[0])
    for r in range(p.R // 2):
        st = ZK_AddRoundKeyBytes(
            z, ZK_MixColumns(z, ZK_ShiftRows(z, SBoxEval(z, sb))), k[2 * r + 1]
        )
        if r == p.R // 2 - 1:
            s = ZK_AddRoundKey(z, out, k[p.R])
        else:
            s = w[nb * r : nb * (r + 1)]
        b = InverseSBoxEval(z, ZK_InverseShiftRows(z, s))
        zs += [z.add(b[i], st[i]) for i in range(p.Nst_bytes)]
        if r != p.R // 2 - 1:
            sb = ZK_AddRoundKey(z, ZK_BitwiseMixColumns(z, s), k[2 * r + 2])
    return zs


def OWFConstraints(z, w, x, y):  # Fig 7.18
    p = z.p
    nb = p.Nst_bits
    zs = [z.lift(z.mul(w[0], w[1]), p.dzk - 2)]
    if p.EM:
        k = const_bits(z, [b for wd in KeyExpansion(p, x) for b in wd])
        inp = list(w[: p.lam])
        outs = [[z.add(a, b) for a, b in zip(w[: p.lam], const_bits(z, y))]]
    else:
        inp = const_bits(z, x)
        outs = [const_bits(z, y[16 * b : 16 * b + 16]) for b in range(p.beta)]
        zt, k = KeyExpCstrnts(z, w[: p.lke])
        zs += [z.lift(t, p.dzk - 2) for t in zt]
    rk = [k[nb * i : nb * (i + 1)] for i in range(p.R + 1)]
    for b in range(p.beta):
        wt = w[p.lke + b * p.lenc : p.lke + (b + 1) * p.lenc]
        if b == 1:
            inp[0] = z.add(inp[0], z.const(1))
        zs += EncCstrnts(z, inp, outs[b], wt, rk)
    assert len(zs) == p.C - p.ell
    return zs


def all_constraints(z, w, x, y):
    return [z.lift(z.mul(wi, z.add(z.const(1), wi)), z.p.dzk - 2) for wi in w] + OWFConstraints(
        z, w, x, y
    )


def OWFProve(p, w, V, ubar, vbar, x, y, chall2):  # Fig 7.19
    z = Signer(p)
    d = p.dzk
    zs = all_constraints(z, [(V[i], bit(w, i)) for i in range(p.ell)], x, y)
    assert all(len(t) == d + 1 for t in zs)
    if z.violated or any(t[d] for t in zs):
        raise ValueError("witness does not satisfy the constraints (invalid key?)")
    masks = [vbar[0]] + [ubar[j - 1] ^ vbar[j] for j in range(1, d - 1)] + [ubar[d - 2]]
    return [ZKHash(p, chall2, [t[j] for t in zs], masks[j]) for j in range(d)]


def OWFVerify(p, dvec, Q, qbar, x, y, chall2, Delta, at):  # at = [a~_1 .. a~_{dzk-1}]
    z = Verifier(p, Delta)
    w = [(1, Q[i] ^ (Delta if bit(dvec, i) else 0)) for i in range(p.ell)]
    qs = 0
    for j in range(p.dzk - 1):
        qs ^= p.mul(qbar[j], z.D[j])
    zs = all_constraints(z, w, x, y)
    assert all(t[0] == p.dzk for t in zs)
    r = ZKHash(p, chall2, [t[1] for t in zs], qs)
    for j in range(1, p.dzk):
        r ^= p.mul(at[j - 1], z.D[j])
    return r


# ---- Section 8
def KeyGen(p, rand=os.urandom):  # Fig 8.1
    while True:
        k = rand(p.lam // 8)
        if (k[0] & 1) & ((k[0] >> 1) & 1) == 0:
            break
    x = rand(p.Nst_bytes)
    return k, (x, OWF(p, k, x))


def fcat(p, xs):
    return b"".join(i2b(v, p.lam) for v in xs)


def Sign(p, msg, k, pk, rho, h3_sk="k"):  # Fig 8.2
    """h3_sk is "k" to hash sk = k (Fig 8.1), or "xk" to hash the encoding x || k (Sec 8.1).

    rho has lambda bits in Fig 8.2. Other lengths are allowed, as the official vectors use 128.
    """
    lam, dz = p.lam, p.dzk
    x, y = pk
    if len(k) != lam // 8 or len(x) != p.Nst_bytes or len(x + y) != p.pk_bytes:
        raise ValueError("a key has the wrong length")
    mu = H2(p, 0, x + y + msg, 2 * lam)
    o = H3(p, (k if h3_sk == "k" else x + k) + mu + rho)
    r, ivpre = o[: lam // 8], o[lam // 8 :]
    iv = H4(p, ivpre + mu)
    com, decom, c, cm, u, V, ubar, vbar = VOLECommit(p, r, iv)
    cb = b"".join(i2b(ci, p.ell) for ci in c)
    cmb = b"".join(i2b(rw, p.nmult_bar) for rw in cm)
    chall1 = H2(p, 1, mu + com + cb + cmb + ivpre, 8 * lam + 64)
    ut = VOLEHash(p, chall1, [bit(u, i) for i in range(p.ell)] + ubar[: dz - 1], ubar[dz - 1 :])
    Vt = VOLEHash(p, chall1, V + vbar[: dz - 1], vbar[dz - 1 :])
    w = b2i(ExtendWitness(p, k, x))
    db = i2b(w ^ u, p.ell)
    chall2 = H2(p, 2, chall1 + fcat(p, ut) + fcat(p, Vt) + db, 3 * lam + 64)
    at = OWFProve(p, w, V, ubar, vbar, x, y, chall2)
    ctr = -1
    decomI = None
    while decomI is None:
        if ctr == 2**32 - 1:
            return None
        ctr += 1
        chall3 = H2(p, 3, chall2 + fcat(p, at) + i2b(ctr, 32), lam)
        if sl(b2i(chall3), lam - p.wgrind, lam) != 0:
            continue
        decomI = BAVC_Open(p, decom, DecodeAllChall3(p, chall3))
    sig = cb + cmb + fcat(p, ut) + db + fcat(p, at[1:]) + decomI + chall3 + ivpre + i2b(ctr, 32)
    assert len(sig) == p.sig_bytes
    return sig


def layout(p):
    lb = p.lam // 8
    return [
        ("c", (p.tau - 1) * p.ell // 8),
        ("cmult", p.nmask * p.nmult_bar // 8),
        ("utilde", 4 * lb),
        ("d", p.ell // 8),
        ("a", (p.dzk - 1) * lb),
        ("decomI", (p.nleafcom * p.tau + p.Topen) * lb),
        ("chall3", lb),
        ("ivpre", 16),
        ("ctr", 4),
    ]


def Verify(p, msg, pk, sig):  # Fig 8.3
    lam, dz, lb = p.lam, p.dzk, p.lam // 8
    x, y = pk
    if len(sig) != p.sig_bytes or len(x) != p.Nst_bytes or len(y) != p.beta * p.Nst_bytes:
        return False
    f = {}
    pos = 0
    for n, ln in layout(p):
        f[n] = sig[pos : pos + ln]
        pos += ln
    split = lambda b, n: [b2i(b[i : i + n]) for i in range(0, len(b), n)]
    c, cm, ut, at = (
        split(f["c"], p.ell // 8),
        split(f["cmult"], p.nmult_bar // 8),
        split(f["utilde"], lb),
        split(f["a"], lb),
    )
    mu = H2(p, 0, x + y + msg, 2 * lam)
    iv = H4(p, f["ivpre"] + mu)
    if sl(b2i(f["chall3"]), lam - p.wgrind, lam) != 0:
        return False
    rec = VOLEReconstruct(p, f["chall3"], f["decomI"], c, cm, iv)
    if rec is None:
        return False
    com, Q, qbar, Delta = rec
    chall1 = H2(p, 1, mu + com + f["c"] + f["cmult"] + f["ivpre"], 8 * lam + 64)
    Qt = VOLEHash(p, chall1, Q + qbar[: dz - 1], qbar[dz - 1 :])
    D = [Qt[j] ^ p.mul(Delta, ut[j]) for j in range(4)]
    chall2 = H2(p, 2, chall1 + f["utilde"] + fcat(p, D) + f["d"], 3 * lam + 64)
    a0 = OWFVerify(p, b2i(f["d"]), Q, qbar, x, y, chall2, Delta, at)
    return f["chall3"] == H2(p, 3, chall2 + fcat(p, [a0] + at) + f["ctr"], lam)
