"""An implementation of FAEST v3.0, with the CRT tables that crt_tables.py regenerates.

It is not constant time, and it keeps secrets for the tests to inspect. Signing raises
ValueError if a key has the wrong length or the secret key does not fit the public key.
Verification rejects a public key or a signature of the wrong length.

    scheme = Faest("128f")
    k, pk = scheme.keygen()
    signature = scheme.sign(b"message", k, pk)
    assert scheme.verify(b"message", pk, signature)

A public key is the pair (x, y). Bit vectors and field elements are integers.
"""

import ctypes
import hashlib
import os
import platform
import subprocess
import sys

import numpy as np

from crt_tables import tables, product, remainder, par, comp


def load_helper():
    """Compile helper.c on first use, and load it."""
    here = os.path.dirname(os.path.abspath(__file__))
    source, library = os.path.join(here, "helper.c"), os.path.join(here, "helper.so")
    if platform.machine() != "x86_64":
        sys.exit("first/faest.py needs an x86-64 processor with PCLMULQDQ")
    if not os.path.exists(library):
        temporary = f"{library}.{os.getpid()}"
        flags = ["-O2", "-mpclmul", "-shared", "-fPIC", "-Wno-deprecated-declarations"]
        subprocess.check_call(["gcc", *flags, source, "-o", temporary, "-lcrypto"])
        os.replace(temporary, library)
    return ctypes.CDLL(library)


lib = load_helper()
lib.gfmul.argtypes = [
    ctypes.c_char_p,
    ctypes.c_int,
    ctypes.c_char_p,
    ctypes.c_int,
    ctypes.c_uint64,
    ctypes.c_char_p,
]
lib.prg.argtypes = [
    ctypes.c_char_p,
    ctypes.c_int,
    ctypes.c_char_p,
    ctypes.c_uint32,
    ctypes.c_int,
    ctypes.c_char_p,
]
# The low terms of the field polynomials, and the generators of F_256 (Appendix A.1).
TAP = {
    128: 0x87,
    192: 0x87,
    256: 0x425,
    384: (1 << 12) | 0xD,
    576: (1 << 13) | 0x19,
    768: (1 << 19) | (1 << 17) | 0x11,
}
A8 = {
    128: "0dce6055ace83fa11c9a97a955853d05",
    192: "6397386fd5a3c8cceabd6e966cd765e662366b0e14c80b31",
    256: "e7fede0b42889796674e47a0388dd6be6ae1f1f8459822df3358c920cfa8c904",
}
# Table 3.2: lambda, Even-Mansour or not, ell, tau, grinding bits, T_open, n_mult, signature bytes.
PARAMS = {
    "128s": (128, 0, 960, 11, 7, 102, 312, 4066),
    "128f": (128, 0, 960, 17, 8, 108, 312, 5170),
    "192s": (192, 0, 1728, 16, 12, 162, 504, 9410),
    "192f": (192, 0, 1728, 24, 8, 163, 504, 11738),
    "256s": (256, 0, 2208, 22, 6, 225, 696, 16626),
    "256f": (256, 0, 2208, 33, 8, 229, 704, 20856),
    "EM-128s": (128, 1, 640, 11, 7, 103, 312, 3466),
    "EM-128f": (128, 1, 640, 17, 8, 105, 312, 4170),
    "EM-192s": (192, 1, 1152, 16, 8, 162, 504, 7874),
    "EM-192f": (192, 1, 1152, 25, 8, 171, 504, 9818),
    "EM-256s": (256, 1, 1792, 22, 6, 218, 696, 14554),
    "EM-256f": (256, 1, 1792, 33, 8, 229, 704, 18084),
}
# Bytes to an integer and back, little endian.
I = lambda b: int.from_bytes(b, "little")
B = lambda x, n: x.to_bytes(n, "little")


def xt(a):
    """Multiply by x in F_256."""
    return ((a << 1) ^ 0x11B) if a & 0x80 else a << 1


def m8(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a = xt(a)
        b >>= 1
    return r


def inv8(a):
    r = 1
    for _ in range(254):
        r = m8(r, a)
    return r


SB = []
for a in range(256):
    b = inv8(a)
    SB.append(
        sum(
            (
                (
                    b >> i
                    ^ b >> (i + 4) % 8
                    ^ b >> (i + 5) % 8
                    ^ b >> (i + 6) % 8
                    ^ b >> (i + 7) % 8
                    ^ 0x63 >> i
                )
                & 1
            )
            << i
            for i in range(8)
        )
    )
RC = [1]
for _ in range(30):
    RC.append(xt(RC[-1]))


def keyexp(k, Nk, Nst, R):
    w = [list(k[4 * i : 4 * i + 4]) for i in range(Nk)]
    for i in range(Nk, Nst * (R + 1)):
        t = list(w[i - 1])
        if i % Nk == 0:
            t = [SB[x] for x in t[1:] + t[:1]]
            t[0] ^= RC[i // Nk - 1]
        if Nk > 6 and i % Nk == 4:
            t = [SB[x] for x in t]
        w.append([a ^ b for a, b in zip(w[i - Nk], t)])
    return w


def shift(s, Nst, inv=False):
    o = [None] * (4 * Nst)
    for r in range(4):
        sh = r if (Nst != 8 or r < 2) else r + 1
        for c in range(Nst):
            o[4 * c + r] = s[4 * ((c + (-sh if inv else sh)) % Nst) + r]
    return o


def mixc(s):
    o = []
    for c in range(len(s) // 4):
        a = s[4 * c : 4 * c + 4]
        o += [
            m8(2, a[r]) ^ m8(3, a[(r + 1) % 4]) ^ a[(r + 2) % 4] ^ a[(r + 3) % 4] for r in range(4)
        ]
    return o


def rk(w, Nst, j):
    """Round key j."""
    return [b for x in w[Nst * j : Nst * (j + 1)] for b in x]


def enc(inp, w, Nst, R, save=None):
    """Encrypt one block, appending to save the states that belong to the witness."""
    s = [a ^ b for a, b in zip(inp, rk(w, Nst, 0))]
    for j in range(1, R + 1):
        s = shift([SB[x] for x in s], Nst)
        if save is not None and j % 2 == 0 and j < R - 1:
            save += s
        if j < R:
            s = mixc(s)
        s = [a ^ b for a, b in zip(s, rk(w, Nst, j))]
    return bytes(s)


class Oracles:
    """SHAKE with a domain byte. A simulator can override answers in prog."""

    def __init__(self, lam):
        self.sh = hashlib.shake_128 if lam == 128 else hashlib.shake_256
        self.prog = {}

    def __call__(self, tag, m, nbytes):
        v = self.prog.get((tag, m))
        return v if v is not None else self.sh(m + bytes([tag])).digest(nbytes)


class Faest:
    """The scheme for one parameter set."""

    dzk = 7
    nmask = 10

    def __init__(self, name):
        self.name = name
        self.lam, self.EM, self.ell, self.tau, self.w, self.Topen, self.nm_spec, self.sz_spec = (
            PARAMS[name]
        )
        lam = self.lam
        self.lb = lam // 8
        T = self.T = tables(lam, self.tau, self.w)
        self.ds = T["ds"]
        self.k = T["k"]
        self.t1 = T["t1"]
        self.d0 = max(self.ds)
        self.N = [1 << d for d in self.ds]
        self.L = sum(self.N)
        self.lh = self.ell + self.nmask * self.d0
        self.nD = lam - self.w
        self.nmult = T["nmult"]
        assert self.nmult == self.nm_spec
        self.nmb = (self.nmult + 7) // 8
        self.nlc = 2 if self.EM else 3
        self.Nk = lam // 32
        self.Nst = self.Nk if self.EM else 4
        self.R = max(self.Nk, self.Nst) + 6
        self.beta = -(-lam // (32 * self.Nst))
        self.Ske = 0 if self.EM else -lam // 8 + 56 + 28 * (lam // 256)
        self.lke = lam + 8 * self.Ske
        self.lenc = (self.R // 2 - 1) * 32 * self.Nst
        assert self.ell == self.lke + self.beta * self.lenc
        self.H = Oracles(lam)
        self._o = ctypes.create_string_buffer(128)
        self._p = ctypes.create_string_buffer(1024)
        a = I(bytes.fromhex(A8[lam]))
        self.a8 = [1]
        for _ in range(8):
            self.a8.append(self.mul(self.a8[-1], a))
        assert self.a8[8] ^ self.a8[4] ^ self.a8[3] ^ self.a8[1] ^ 1 == 0
        self.st = [sum(self.ds[:i]) for i in range(self.tau)]
        self.WcM = np.array([[c >> r & 1 for r in range(lam)] for c in T["Wc"]], dtype=np.float32)
        self.Gidx = [[j for j in range(self.nD) if g >> j & 1] for g in T["G"]]

    def mul(self, a, b):
        """Multiply in the field with 2^lambda elements."""
        if a == 0 or b == 0:
            return 0
        n = self.lb
        lib.gfmul(B(a, n), n // 8, B(b, n), n // 8, TAP[self.lam], self._o)
        return I(self._o.raw[:n])

    def mul3(self, a, u):
        """Multiply a seed by an element of the field with 2^(3 lambda) elements."""
        n = 3 * self.lb
        lib.gfmul(a, self.lb // 8, u, n // 8, TAP[3 * self.lam], self._o)
        return self._o.raw[:n]

    def prg(self, k, iv, t, bits):
        lib.prg(k, self.lam, iv, t, -(-bits // 128), self._p)
        return self._p.raw[: -(-bits // 8)]

    def bc(self, x):
        """ByteCombine: embed a byte in the large field."""
        return comp(x, self.a8)

    # ---- The one-way function and key generation
    def owf(self, k, x, save=None):
        if self.EM:
            w = keyexp(x, self.Nk, self.Nst, self.R)
            c = enc(k, w, self.Nst, self.R, save)
            return bytes(a ^ b for a, b in zip(c, k))
        w = keyexp(k, self.Nk, 4, self.R)
        y = b""
        for b in range(self.beta):
            y += enc(bytes([x[0] ^ b]) + x[1:], w, 4, self.R, save)
        return y

    def keygen(self, rnd=os.urandom):
        while True:
            k = rnd(self.lb)
            if k[0] & 3 != 3:
                break
        x = rnd(4 * self.Nst)
        return k, (x, self.owf(k, x))

    def fits(self, pk):
        """Whether both parts of a public key have the lengths of this set."""
        return [len(part) for part in pk] == [4 * self.Nst, 4 * self.Nst * self.beta]

    def extend(self, k, pk):
        """The extended witness."""
        w = list(k)
        if not self.EM:
            kb = keyexp(k, self.Nk, 4, self.R)
            ik = self.Nk
            for j in range(self.Ske // 4):
                w += kb[ik]
                ik += 6 if self.lam == 192 else 4
        self.owf(k, pk[0], w)
        assert 8 * len(w) == self.ell
        return I(bytes(w))

    # ---- The tree of keys (Figures 5.2 to 5.7)
    def pos(self, i, j):
        """The position in the tree of leaf j of block i."""
        h = 1 << (self.k - 1)
        return (
            self.L - 1 + self.tau * j + i
            if j < h
            else self.L - 1 + self.tau * h + self.t1 * (j % h) + i
        )

    def leaf(self, r, iv, i, uh):
        """The seed and the commitment of a leaf."""
        if self.EM:
            return r, self.prg(r, iv, i + self.L - 1, 2 * self.lam)
        o = self.prg(r, iv, i + self.L - 1, 4 * self.lam)
        sd = o[: self.lb]
        return sd, B(I(self.mul3(sd, uh)) ^ I(o[self.lb :]), 3 * self.lb)

    def uh(self, iv):
        return None if self.EM else self.H(0, iv, 3 * self.lb)

    def commit(self, r, iv):
        uh = self.uh(iv)
        k = [None] * (2 * self.L - 1)
        k[0] = r
        for a in range(self.L - 1):
            o = self.prg(k[a], iv, a, 2 * self.lam)
            k[2 * a + 1] = o[: self.lb]
            k[2 * a + 2] = o[self.lb :]
        sd = []
        cm = []
        h = b""
        for i in range(self.tau):
            l = [self.leaf(k[self.pos(i, j)], iv, i, uh) for j in range(self.N[i])]
            sd.append([x[0] for x in l])
            cm.append([x[1] for x in l])
            h += self.H(1, b"".join(cm[-1]), 2 * self.lb)
        return self.H(1, h, 2 * self.lb), (k, cm), sd

    def hidden(self, Iv):
        """The hidden leaves for the index vector Iv, and their ancestors."""
        S = set()
        for i in range(self.tau):
            a = self.pos(i, Iv[i])
            S.add(a)
            while a > 0 and (a - 1) // 2 not in S:
                a = (a - 1) // 2
                S.add(a)
        return S

    def revealed(self, S):
        """The other children of the hidden nodes S, in the order of the signature."""
        return [
            2 * i + 1 + ((2 * i + 1) in S)
            for i in sorted((a for a in S if a < self.L - 1), reverse=True)
            if ((2 * i + 1) in S) != ((2 * i + 2) in S)
        ]

    def open(self, dec, Iv):
        """The opening, or None if it needs more than T_open keys."""
        S = self.hidden(Iv)
        if len(S) - 2 * self.tau + 1 > self.Topen:
            return None
        rv = self.revealed(S)
        assert len(rv) == len(S) - 2 * self.tau + 1
        o = b"".join(dec[1][i][Iv[i]] for i in range(self.tau)) + b"".join(dec[0][a] for a in rv)
        return o + bytes((self.nlc * self.tau + self.Topen) * self.lb - len(o))

    def recon(self, dI, Iv, iv):
        """The commitment and the opened seeds, or None if the opening is malformed."""
        cl = self.nlc * self.lb
        hc = [dI[i * cl : (i + 1) * cl] for i in range(self.tau)]
        nodes = dI[self.tau * cl :]
        uh = self.uh(iv)
        S = self.hidden(Iv)
        rv = self.revealed(S)
        if len(rv) > self.Topen or any(nodes[len(rv) * self.lb :]):
            return None
        k = [None] * (2 * self.L - 1)
        for t, a in enumerate(rv):
            k[a] = nodes[t * self.lb : (t + 1) * self.lb]
        for a in range(self.L - 1):
            if a not in S:
                o = self.prg(k[a], iv, a, 2 * self.lam)
                k[2 * a + 1] = o[: self.lb]
                k[2 * a + 2] = o[self.lb :]
        sd = []
        h = b""
        for i in range(self.tau):
            l = [
                (None, hc[i]) if j == Iv[i] else self.leaf(k[self.pos(i, j)], iv, i, uh)
                for j in range(self.N[i])
            ]
            sd.append([x[0] for x in l])
            h += self.H(1, b"".join(x[1] for x in l), 2 * self.lb)
        return self.H(1, h, 2 * self.lb), sd

    def conv(self, sd, iv, t):
        """ConvertToVOLE."""
        m = (1 << self.lh) - 1
        r = [0 if x is None else I(self.prg(x, iv, t, self.lh)) & m for x in sd]
        v = []
        while len(r) > 1:
            a = 0
            for x in r[1::2]:
                a ^= x
            v.append(a)
            r = [r[2 * i] ^ r[2 * i + 1] for i in range(len(r) // 2)]
        return r[0], v

    def decode(self, ch3):
        """The index vector of a last challenge, or None if a grinding bit is set."""
        c = I(ch3)
        if c >> self.nD:
            return None
        return [c >> self.st[i] & (self.N[i] - 1) for i in range(self.tau)]

    # ---- The VOLE (Figures 6.2 and 6.3)
    def lift_rows(self, cols):
        """Apply W_crt to each witness row."""
        nb = self.ell // 8
        m = (1 << self.ell) - 1
        A = np.unpackbits(
            np.frombuffer(b"".join(B(c & m, nb) for c in cols), dtype=np.uint8).reshape(
                len(cols), nb
            ),
            axis=1,
            bitorder="little",
        ).T.astype(np.float32)
        R = (A @ self.WcM).astype(np.int64) & 1
        P = np.packbits(R.astype(np.uint8), axis=1, bitorder="little")
        return [I(x.tobytes()) for x in P]

    def treeshare(self, cols, m):
        """The residues, modulo the tree moduli, that belong to mask m."""
        lm = self.ell + m * self.d0
        r = 0
        for i in range(self.tau):
            d = self.ds[i]
            acc = 0
            # sum_t x^t * row_t = sum_b x^b * (column b restricted to the d rows)
            for b in range(d):
                acc ^= (cols[self.st[i] + b] >> lm & ((1 << d) - 1)) << b
            r |= remainder(acc, self.T["M"][i]) << self.st[i]
        return r

    def recomb(self, tr, gt):
        """Combine tree residues and gate bits into a field element."""
        return sum(
            (par(self.T["Wt"][r] & tr) ^ par(self.T["Wg"][r] & gt)) << r for r in range(self.lam)
        )

    def H5(self, iv, e, L):
        return I(self.H(5, iv + B(e, 4) + B(L, self.lb), 2)) & ((1 << self.nmask) - 1)

    def labels(self, cols):
        """The label of each gate."""
        m = (1 << self.lam) - 1
        a = [c & m for c in cols]
        o = []
        for idx in self.Gidx:
            t = 0
            for j in idx:
                t ^= a[j]
            o.append(t)
        return o

    def fvec(self, ub):
        """The left input of each gate, for the mask ub."""
        return sum(par(f & ub) << e for e, f in enumerate(self.T["F"]))

    def volecommit(self, r, iv):
        com, dec, sd = self.commit(r, iv)
        us = []
        cols = []
        for i in range(self.tau):
            u, v = self.conv(sd[i], iv, i + 2**31)
            us.append(u)
            cols += v
        m = (1 << self.ell) - 1
        u = us[0] & m
        c = [u ^ (us[i] & m) for i in range(1, self.tau)]
        hi = I(self.prg(r, iv, 2**31 - 1, self.nmask * self.w))
        ub = []
        tr = []
        for t in range(self.nmask):
            lm = self.ell + t * self.d0
            low = sum((us[i] >> lm & (self.N[i] - 1)) << self.st[i] for i in range(self.tau))
            ub.append(
                comp(low, self.T["Wc"])
                ^ product(self.T["Mt"], hi >> (t * self.w) & ((1 << self.w) - 1))
            )
            tr.append(self.treeshare(cols, t))
        L0 = self.labels(cols)
        off = u & ((1 << self.lam) - 1)
        vt = [0] * self.nmask
        cm = [self.fvec(x) for x in ub]
        for e in range(self.nmult):
            h0 = self.H5(iv, e, L0[e])
            h1 = self.H5(iv, e, L0[e] ^ off)
            for t in range(self.nmask):
                vt[t] |= (h0 >> t & 1) << e
                cm[t] ^= ((h0 ^ h1) >> t & 1) << e
        vb = [self.recomb(tr[t], vt[t]) for t in range(self.nmask)]
        return com, dec, c, cm, u, self.lift_rows(cols), ub, vb

    def volerecon(self, ch3, dI, c, cm, iv):
        Iv = self.decode(ch3)
        if Iv is None:
            return None
        rec = self.recon(dI, Iv, iv)
        if rec is None:
            return None
        com, sd = rec
        cols = []
        for i in range(self.tau):
            _, q = self.conv([sd[i][j ^ Iv[i]] for j in range(self.N[i])], iv, i + 2**31)
            if i:
                q = [x ^ (c[i - 1] if Iv[i] >> b & 1 else 0) for b, x in enumerate(q)]
            cols += q
        Dp = I(ch3)
        De = comp(Dp, self.T["Wc"])
        Lp = self.labels(cols)
        qt = [0] * self.nmask
        for e in range(self.nmult):
            h = self.H5(iv, e, Lp[e])
            g = par(self.T["G"][e] & Dp)
            for t in range(self.nmask):
                qt[t] |= ((h >> t ^ (g & cm[t] >> e)) & 1) << e
        qb = [self.recomb(self.treeshare(cols, t), qt[t]) for t in range(self.nmask)]
        return com, self.lift_rows(cols), qb, De, Lp

    # ---- Universal hashes (Figure 4.4)
    def horner(self, x, v):
        a = 0
        for t in v:
            a = self.mul(a, x) ^ t
        return a

    def volehash(self, ch, x):
        n = self.lb
        r = [I(ch[i * n : (i + 1) * n]) for i in range(8)]
        pts = r[4:] + [I(ch[8 * n :])]
        y = [self.horner(p, x[:-4]) for p in pts]
        return [self.mul(r[j], y[0]) ^ y[j + 1] ^ x[-4 + j] for j in range(4)]

    def zkhash(self, ch, x0, x1):
        n = self.lb
        r0, r1, ss = [I(ch[i * n : (i + 1) * n]) for i in range(3)]
        t = I(ch[3 * n :])
        return self.mul(r0, self.horner(ss, x0)) ^ self.mul(r1, self.horner(t, x0)) ^ x1

    # ---- The constraints (Figures 7.3 to 7.19)
    def constraints(self, Z, w, pk):
        """All constraints, computed in the signer's or the verifier's algebra Z."""
        add, mul, sc, cst, lift = Z.add, Z.mul, Z.sc, Z.cst, Z.lift

        def bcomb(x):
            a = x[0]
            for i in range(1, 8):
                a = add(a, sc(x[i], self.a8[i]))
            return a

        def A(*xs):
            a = xs[0]
            for x in xs[1:]:
                a = add(a, x)
            return a

        sq = lambda x: [
            A(x[0], x[4], x[6]),
            A(x[4], x[6], x[7]),
            A(x[1], x[5]),
            A(x[4], x[5], x[6], x[7]),
            A(x[2], x[4], x[7]),
            A(x[5], x[6]),
            A(x[3], x[5]),
            A(x[6], x[7]),
        ]

        def conj(x):
            o = []
            for j in range(8):
                o.append(bcomb(x))
                x = sq(x) if j < 7 else x
            return o

        invaff = lambda x: [
            A(x[(j - 1) % 8], x[(j - 3) % 8], x[(j - 6) % 8], cst(1 if j in (0, 2) else 0))
            for j in range(8)
        ]
        ze = [self.bc(c) for c in (0x05, 0x09, 0xF9, 0x25, 0xF4, 0x01, 0xB5, 0x8F, 0x63)]

        def sbox(x):
            c = conj(x)
            p1 = [mul(c[2 * i], c[2 * i + 1]) for i in range(4)]
            f1 = [add(sc(c[2 * i + 1], ze[2 * i]), sc(c[2 * i], ze[2 * i + 1])) for i in range(4)]
            p2 = [mul(p1[2 * i], p1[2 * i + 1]) for i in range(2)]
            f2 = [
                add(mul(f1[2 * i], p1[2 * i + 1]), mul(f1[2 * i + 1], p1[2 * i])) for i in range(2)
            ]
            return Z.addc(add(mul(f2[0], p2[1]), mul(f2[1], p2[0])), ze[8])

        def isbox(x):
            c = conj(invaff(x))
            a = c[1]
            for i in range(2, 8):
                a = mul(a, c[i])
            return a

        by = lambda b: [b[8 * i : 8 * i + 8] for i in range(len(b) // 8)]
        vx = lambda a, b: [add(x, y) for x, y in zip(a, b)]

        def bmix(b):
            o = []
            Bs = by(b)
            for c in range(self.Nst):
                a = Bs[4 * c : 4 * c + 4]
                d = [
                    [
                        x[7],
                        add(x[0], x[7]),
                        x[1],
                        add(x[2], x[7]),
                        add(x[3], x[7]),
                        x[4],
                        x[5],
                        x[6],
                    ]
                    for x in a
                ]
                for r in range(4):
                    o += [
                        A(
                            d[r][t],
                            a[(r + 3) % 4][t],
                            a[(r + 2) % 4][t],
                            d[(r + 1) % 4][t],
                            a[(r + 1) % 4][t],
                        )
                        for t in range(8)
                    ]
            return o

        n2, n3 = self.bc(2), self.bc(3)
        nb = 32 * self.Nst

        def enccs(inp, out, ww, K):
            z = []
            stt = vx(inp, K[0])
            for r in range(self.R // 2):
                x = shift([sbox(b) for b in by(stt)], self.Nst)
                x = [
                    A(
                        sc(x[4 * c + q], n2),
                        sc(x[4 * c + (q + 1) % 4], n3),
                        x[4 * c + (q + 2) % 4],
                        x[4 * c + (q + 3) % 4],
                    )
                    for c in range(self.Nst)
                    for q in range(4)
                ]
                x = [add(a, bcomb(kb)) for a, kb in zip(x, by(K[2 * r + 1]))]
                stl = vx(out, K[self.R]) if r == self.R // 2 - 1 else ww[nb * r : nb * (r + 1)]
                b = [isbox(t) for t in shift(by(stl), self.Nst, True)]
                z += vx(b, x)
                if r != self.R // 2 - 1:
                    stt = vx(bmix(stl), K[2 * r + 2])
            return z

        cb = lambda bs: [cst(v >> i & 1) for v in bs for i in range(8)]
        z = [lift(mul(x, add(cst(1), x)), 5) for x in w]
        z.append(lift(mul(w[0], w[1]), 5))
        x, y = pk
        if self.EM:
            kw = keyexp(x, self.Nk, self.Nst, self.R)
            K = [cb(rk(kw, self.Nst, j)) for j in range(self.R + 1)]
            inp = w[: self.lam]
            outs = [vx(w[: self.lam], cb(y))]
        else:
            inp = cb(x)
            outs = [cb(y[16 * b : 16 * b + 16]) for b in range(self.beta)]
            k = list(w[: self.lam])
            iw = self.lam
            for j in range(self.Nk, 4 * (self.R + 1)):
                if j % self.Nk == 0 or (self.Nk > 6 and j % self.Nk == 4):
                    k += w[iw : iw + 32]
                    iw += 32
                else:
                    k += vx(
                        k[32 * (j - self.Nk) : 32 * (j - self.Nk + 1)], k[32 * (j - 1) : 32 * j]
                    )
            wb = []
            iw = 0
            rc = 4 * (self.lam // 128)
            xx = w[self.lam :]
            for j in range(self.Ske):
                t = vx(xx[8 * j : 8 * j + 8], k[iw + 8 * (j % 4) : iw + 8 * (j % 4) + 8])
                if j % rc == 0:
                    t = [Z.addc(t[i], RC[j // rc] >> i & 1) for i in range(8)]
                wb += invaff(t)
                if j % 4 == 3:
                    iw += 192 if self.lam == 192 else 128
            iw = 32 * (self.Nk - 1)
            rot = True
            for j in range(self.Ske // 4):
                kh = [None] * 4
                ks = [None] * 4
                wh = []
                ws = []
                for r in range(4):
                    rp = (r + 3) % 4 if rot else r
                    t = k[iw + 8 * r : iw + 8 * r + 8]
                    kh[rp] = bcomb(t)
                    ks[rp] = bcomb(sq(t))
                    t = wb[32 * j + 8 * r : 32 * j + 8 * r + 8]
                    wh.append(bcomb(t))
                    ws.append(bcomb(sq(t)))
                if self.lam == 256:
                    rot = not rot
                for r in range(4):
                    z += [
                        lift(add(mul(ks[r], wh[r]), kh[r]), 5),
                        lift(add(mul(kh[r], ws[r]), wh[r]), 5),
                    ]
                iw += 192 if self.lam == 192 else 128
            K = [k[128 * j : 128 * j + 128] for j in range(self.R + 1)]
        for b in range(self.beta):
            if b == 1:
                inp = [add(inp[0], cst(1))] + inp[1:]
            z += enccs(
                inp, outs[b], w[self.lke + b * self.lenc : self.lke + (b + 1) * self.lenc], K
            )
        return z

    def prove(self, w, V, ub, vb, pk, ch2, check=True):
        """The coefficients a_0 to a_6."""
        F = self

        class Z:
            def add(a, b):
                if len(a) < len(b):
                    a, b = b, a
                d = len(a) - len(b)
                return a[:d] + [x ^ y for x, y in zip(a[d:], b)]

            def mul(a, b):
                o = [0] * (len(a) + len(b) - 1)
                for i, x in enumerate(a):
                    for j, y in enumerate(b):
                        o[i + j] ^= F.mul(x, y)
                return o

            sc = lambda a, c: [F.mul(x, c) for x in a]
            cst = lambda c: [0, c]
            addc = lambda a, c: a[:-1] + [a[-1] ^ c]
            lift = lambda a, f: [0] * f + a

        z = self.constraints(Z, [[V[i], w >> i & 1] for i in range(self.ell)], pk)
        self.C = len(z)
        assert all(len(p) == 8 for p in z)
        if check and any(p[7] for p in z):
            raise ValueError("the secret key does not fit the public key")
        mk = [vb[0]] + [ub[j - 1] ^ vb[j] for j in range(1, 6)] + [ub[5]]
        return [self.zkhash(ch2, [p[j] for p in z], mk[j]) for j in range(7)]

    def owfverify(self, d, Q, qb, pk, ch2, De, a):
        """The verifier's a_0, from a_1 to a_6."""
        F = self
        P = [1]
        for _ in range(8):
            P.append(self.mul(P[-1], De))

        class Z:
            def add(a, b):
                if a[1] < b[1]:
                    a, b = b, a
                return (a[0] ^ (b[0] if a[1] == b[1] else F.mul(b[0], P[a[1] - b[1]])), a[1])

            mul = lambda a, b: (F.mul(a[0], b[0]), a[1] + b[1])
            sc = lambda a, c: (F.mul(a[0], c), a[1])
            cst = lambda c: (De if c else 0, 1)
            addc = lambda a, c: (a[0] ^ F.mul(P[a[1]], c), a[1])
            lift = lambda a, f: (F.mul(a[0], P[f]), a[1] + f)

        z = self.constraints(
            Z, [(Q[i] ^ (De if d >> i & 1 else 0), 1) for i in range(self.ell)], pk
        )
        assert all(x[1] == 7 for x in z)
        qs = 0
        for j in range(6):
            qs ^= self.mul(qb[j], P[j])
        r = self.zkhash(ch2, [x[0] for x in z], qs)
        for j in range(1, 7):
            r ^= self.mul(a[j - 1], P[j])
        return r

    # ---- Signing and verification (Figures 8.2 and 8.3)
    def fe(self, v):
        """Encode field elements."""
        return b"".join(B(x, self.lb) for x in v)

    def cbytes(self, c, cm):
        """Encode the correction vectors and the gate corrections."""
        return b"".join(B(x, self.ell // 8) for x in c) + b"".join(B(x, self.nmb) for x in cm)

    def sign(self, msg, k, pk, rho=None):
        n = self.lb
        if len(k) != n or not self.fits(pk):
            raise ValueError("a key has the wrong length")
        rho = os.urandom(n) if rho is None else rho
        mu = self.H(8, pk[0] + pk[1] + msg, 2 * n)
        t = self.H(3, k + mu + rho, n + 16)
        r, ivp = t[:n], t[n:]
        iv = self.H(4, ivp + mu, 16)
        com, dec, c, cm, u, V, ub, vb = self.volecommit(r, iv)
        cb = self.cbytes(c, cm)
        ch1 = self.H(9, mu + com + cb + ivp, 8 * n + 8)
        ut = self.volehash(ch1, [u >> i & 1 for i in range(self.ell)] + ub)
        Vt = self.volehash(ch1, V + vb)
        w = self.extend(k, pk)
        d = w ^ u
        db = B(d, self.ell // 8)
        ch2 = self.H(10, ch1 + self.fe(ut) + self.fe(Vt) + db, 3 * n + 8)
        a = self.prove(w, V, ub, vb, pk, ch2)
        ctr = -1
        dI = None
        while dI is None:
            ctr += 1
            ch3 = self.H(11, ch2 + self.fe(a) + B(ctr, 4), n)
            Iv = self.decode(ch3)
            if Iv is not None:
                dI = self.open(dec, Iv)
        self.last = (u, V, ub, vb)
        return cb + self.fe(ut) + db + self.fe(a[1:]) + dI + ch3 + ivp + B(ctr, 4)

    def parse(self, sig):
        n = self.lb
        p = [0]

        def g(l):
            p[0] += l
            return sig[p[0] - l : p[0]]

        c = [I(g(self.ell // 8)) for _ in range(self.tau - 1)]
        cm = [I(g(self.nmb)) for _ in range(self.nmask)]
        ut = [I(g(n)) for _ in range(4)]
        d = I(g(self.ell // 8))
        a = [I(g(n)) for _ in range(6)]
        dI = g((self.nlc * self.tau + self.Topen) * n)
        ch3 = g(n)
        ivp = g(16)
        ctr = g(4)
        if p[0] != len(sig):
            raise ValueError("the signature has the wrong length")
        return c, cm, ut, d, a, dI, ch3, ivp, ctr

    def verify(self, msg, pk, sig):
        n = self.lb
        if len(sig) != self.sz_spec or not self.fits(pk):
            return False
        c, cm, ut, d, a, dI, ch3, ivp, ctr = self.parse(sig)
        mu = self.H(8, pk[0] + pk[1] + msg, 2 * n)
        iv = self.H(4, ivp + mu, 16)
        rec = self.volerecon(ch3, dI, c, cm, iv)
        if rec is None:
            return False
        com, Q, qb, De, Lp = rec
        self.lastv = (Q, qb, De)
        ch1 = self.H(9, mu + com + self.cbytes(c, cm) + ivp, 8 * n + 8)
        Dt = [x ^ self.mul(De, y) for x, y in zip(self.volehash(ch1, Q + qb), ut)]
        ch2 = self.H(10, ch1 + self.fe(ut) + self.fe(Dt) + B(d, self.ell // 8), 3 * n + 8)
        a0 = self.owfverify(d, Q, qb, pk, ch2, De, a)
        return self.H(11, ch2 + self.fe([a0] + a) + ctr, n) == ch3
