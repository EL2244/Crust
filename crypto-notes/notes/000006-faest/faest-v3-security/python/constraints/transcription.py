"""A literal transcription of the specification's constraints (Figures 7.1 and 7.3 to 7.19).

The class ZK has the specification's names, and runs over any back end with the operations
add, addc, mul, smul, const and lift. A commitment is a pair of a degree and a payload.
"""

import functools

# The field polynomials (Section 3.2) and the generators of F_256 in each field (Appendix A.1).
PL = {
    8: (1 << 8) | 0x1B,
    128: (1 << 128) | 0x87,
    192: (1 << 192) | 0x87,
    256: (1 << 256) | (1 << 10) | (1 << 5) | (1 << 2) | 1,
}
A8HEX = {
    128: "0dce6055ace83fa11c9a97a955853d05",
    192: "6397386fd5a3c8cceabd6e966cd765e662366b0e14c80b31",
    256: "e7fede0b42889796674e47a0388dd6be6ae1f1f8459822df3358c920cfa8c904",
}


class GF:
    """The field with 2^n elements, as integers."""

    def __init__(self, n, a8=None):
        self.n = n
        self.P = PL[n]
        self.a8 = (
            a8
            if a8 is not None
            else (2 if n == 8 else int.from_bytes(bytes.fromhex(A8HEX[n]), "little"))
        )
        if n == 8:
            self.T = [[self._mul(a, b) for b in range(256)] for a in range(256)]
            self.mul = lambda a, b: self.T[a][b]
        else:
            self.mul = self._mul
        self.a8p = [1]
        for i in range(7):
            self.a8p.append(self.mul(self.a8p[-1], self.a8))

    def _mul(self, a, b):
        if a == 0 or b == 0:
            return 0
        if a == 1:
            return b
        if b == 1:
            return a
        r = 0
        if a.bit_length() < b.bit_length():
            a, b = b, a
        while b:
            l = b & -b
            r ^= a << (l.bit_length() - 1)
            b ^= l
        n = self.n
        low = self.P ^ (1 << n)
        while r >> n:
            h = r >> n
            r &= (1 << n) - 1
            t = low
            while t:
                l = t & -t
                r ^= h << (l.bit_length() - 1)
                t ^= l
        return r

    def pw(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            e >>= 1
        return r

    def bytecomb(self, x):  # ByteCombine on a public byte, little endian bits
        r = 0
        for i in range(8):
            if (x >> i) & 1:
                r ^= self.a8p[i]
        return r


class Verifier:
    """The payload is the value at Delta = D. With D = 1 this evaluates the constraints."""

    def __init__(self, F, D):
        self.F = F
        self.Dp = [1]
        for i in range(8):
            self.Dp.append(F.mul(self.Dp[-1], D))

    def add(self, a, b):
        d = max(a[0], b[0])
        m = self.F.mul
        return (d, m(self.Dp[d - a[0]], a[1]) ^ m(self.Dp[d - b[0]], b[1]))

    def addc(self, a, c):
        return (a[0], a[1] ^ self.F.mul(self.Dp[a[0]], c))

    def mul(self, a, b):
        return (a[0] + b[0], self.F.mul(a[1], b[1]))

    def smul(self, c, a):
        return (a[0], self.F.mul(c, a[1]))

    def const(self, c):
        return (1, self.F.mul(c, self.Dp[1]))

    def lift(self, a, f):
        return (a[0] + f, self.F.mul(a[1], self.Dp[f]))


class Signer:
    """The payload is the list of coefficients."""

    def __init__(self, F, literal=True):
        self.F = F
        self.literal = literal

    def add(self, a, b):
        d = max(a[0], b[0])
        x = [0] * (d - a[0]) + a[1]
        y = [0] * (d - b[0]) + b[1]
        return (d, [p ^ q for p, q in zip(x, y)])

    def addc(self, a, c):
        x = list(a[1])
        x[-1] ^= c
        return (a[0], x)

    def mul(self, a, b):
        r = [0] * (a[0] + b[0] + 1)
        m = self.F.mul
        for i, p in enumerate(a[1]):
            if p:
                for j, q in enumerate(b[1]):
                    r[i + j] ^= m(p, q)
        return (a[0] + b[0], r)

    def smul(self, c, a):
        return (a[0], [self.F.mul(c, p) for p in a[1]])

    def const(self, c):
        return (1, [0, c])

    def lift(self, a, f):  # Fig 7.3: top coefficient is overwritten by 0
        top = 0 if self.literal else a[1][-1]
        return (a[0] + f, [0] * f + a[1][:-1] + [top])


class Taint:
    """The payload is the set of witness coordinates on which a value depends, as a bit mask."""

    def __init__(self, F):
        self.F = F

    def add(self, a, b):
        return (max(a[0], b[0]), a[1] | b[1])

    def addc(self, a, c):
        return a

    def mul(self, a, b):
        return (a[0] + b[0], a[1] | b[1])

    def smul(self, c, a):
        return a

    def const(self, c):
        return (1, 0)

    def lift(self, a, f):
        return (a[0] + f, a[1])


class Param:
    """The parameters of a one-way function (Table 3.3)."""

    def __init__(self, lam, em):
        self.lam = lam
        self.em = em
        self.Nk = lam // 32
        self.Nst = lam // 32 if em else 4
        self.Nb = 4 * self.Nst
        self.Nbits = 32 * self.Nst
        self.beta = -(-lam // self.Nbits)
        self.R = max(self.Nk, self.Nst) + 6
        self.Ske = 0 if em else -lam // 8 + 56 + 28 * (lam // 256)
        self.Senc = 4 * self.Nst * self.R
        self.lke = lam + 8 * self.Ske
        self.lenc = (self.R // 2 - 1) * self.Nbits
        self.l = self.lke + self.beta * self.lenc
        self.C = self.l + 2 * self.Ske + self.beta * self.Senc // 2 + 1


RCON = [1]
for _ in range(30):
    RCON.append(((RCON[-1] << 1) ^ (0x11B if RCON[-1] & 0x80 else 0)) & 0x1FF)
CHI = [0x05, 0x09, 0xF9, 0x25, 0xF4, 0x01, 0xB5, 0x8F, 0x63]


class ZK:
    """The constraints for the parameters p, over the back end B."""

    def __init__(self, B, p):
        self.B = B
        self.p = p
        self.F = B.F
        self.dzk = 7

    def sum(self, *xs):
        return functools.reduce(self.B.add, xs)

    def ByteCombine(self, x):
        return self.sum(*[self.B.smul(self.F.a8p[i], x[i]) for i in range(8)])

    def SquareBits(self, x):
        S = self.sum
        return [
            S(x[0], x[4], x[6]),
            S(x[4], x[6], x[7]),
            S(x[1], x[5]),
            S(x[4], x[5], x[6], x[7]),
            S(x[2], x[4], x[7]),
            S(x[5], x[6]),
            S(x[3], x[5]),
            S(x[6], x[7]),
        ]

    def SquareAndCombine(self, x):
        return self.ByteCombine(self.SquareBits(x))

    def Conjugates(self, st):
        y = []
        for i in range(len(st) // 8):
            x = st[8 * i : 8 * i + 8]
            row = []
            for j in range(0, 7):
                row.append(self.ByteCombine(x))
                x = self.SquareBits(x)
            row.append(self.ByteCombine(x))
            y.append(row)
        return y

    def InverseAffine(self, st, n):
        y = []
        for i in range(n):
            x = st[8 * i : 8 * i + 8]
            for j in range(8):
                c = 1 if j in (0, 2) else 0
                y.append(self.sum(x[(j - 1) % 8], x[(j - 3) % 8], x[(j - 6) % 8], self.B.const(c)))
        return y

    def InverseSBoxEval(self, st):
        n = len(st) // 8
        cj = self.Conjugates(self.InverseAffine(st, n))
        return [functools.reduce(self.B.mul, cj[j][1:8]) for j in range(n)]

    def SBoxEval(self, st):
        B = self.B
        cj = self.Conjugates(st)
        z = [self.F.bytecomb(c) for c in CHI]
        out = []
        for c in cj:
            p1 = [B.mul(c[2 * i], c[2 * i + 1]) for i in range(4)]
            f1 = [
                B.add(B.smul(z[2 * i], c[2 * i + 1]), B.smul(z[2 * i + 1], c[2 * i]))
                for i in range(4)
            ]
            p2 = [B.mul(p1[2 * i], p1[2 * i + 1]) for i in range(2)]
            f2 = [
                B.add(B.mul(f1[2 * i], p1[2 * i + 1]), B.mul(f1[2 * i + 1], p1[2 * i]))
                for i in range(2)
            ]
            out.append(B.addc(B.add(B.mul(f2[0], p2[1]), B.mul(f2[1], p2[0])), z[8]))
        return out

    def MixColumns(self, x):
        B = self.B
        n1, n2, n3 = [self.F.bytecomb(c) for c in (1, 2, 3)]
        y = [None] * len(x)
        M = [[n2, n3, n1, n1], [n1, n2, n3, n1], [n1, n1, n2, n3], [n3, n1, n1, n2]]
        for c in range(self.p.Nst):
            for r in range(4):
                y[4 * c + r] = self.sum(*[B.smul(M[r][t], x[4 * c + t]) for t in range(4)])
        return y

    def BitwiseMixColumns(self, st):
        o = []
        A = self.B.add
        for c in range(self.p.Nst):
            a = [st[32 * c + 8 * r : 32 * c + 8 * r + 8] for r in range(4)]
            b = [
                [v[7], A(v[0], v[7]), v[1], A(v[2], v[7]), A(v[3], v[7]), v[4], v[5], v[6]]
                for v in a
            ]
            for t in (
                (b[0], a[3], a[2], b[1], a[1]),
                (b[1], a[0], a[3], b[2], a[2]),
                (b[2], a[1], a[0], b[3], a[3]),
                (b[3], a[2], a[1], b[0], a[0]),
            ):
                o += [self.sum(*[v[i] for v in t]) for i in range(8)]
        return o

    def ShiftRows(self, x):
        N = self.p.Nst
        y = [None] * len(x)
        for r in range(4):
            for c in range(N):
                y[4 * c + r] = (
                    x[4 * ((c + r) % N) + r]
                    if (N != 8 or r in (0, 1))
                    else x[4 * ((c + r + 1) % N) + r]
                )
        return y

    def InverseShiftRows(self, x):
        N = self.p.Nst
        y = [None] * len(x)
        for r in range(4):
            for c in range(N):
                i = 4 * ((c - r) % N) + r if (N != 8 or r in (0, 1)) else 4 * ((c - r - 1) % N) + r
                y[8 * (4 * c + r) : 8 * (4 * c + r) + 8] = x[8 * i : 8 * i + 8]
        return y

    def AddRoundKey(self, a, k):
        return [self.B.add(a[i], k[i]) for i in range(self.p.Nbits)]

    def AddRoundKeyBytes(self, a, k):
        return [self.B.add(a[i], self.ByteCombine(k[8 * i : 8 * i + 8])) for i in range(self.p.Nb)]

    def KeyExpFwd(self, w):
        p = self.p
        y = [None] * ((p.R + 1) * 128)
        y[: p.lam] = w[: p.lam]
        iwd = p.lam
        for j in range(p.Nk, 4 * (p.R + 1)):
            if j % p.Nk == 0 or (p.Nk > 6 and j % p.Nk == 4):
                y[32 * j : 32 * j + 32] = w[iwd : iwd + 32]
                assert len(w[iwd : iwd + 32]) == 32
                iwd += 32
            else:
                for i in range(32):
                    y[32 * j + i] = self.B.add(y[32 * (j - p.Nk) + i], y[32 * (j - 1) + i])
        assert iwd == p.lke
        return y

    def KeyExpBkwd(self, x, xk, rcon=lambda lam: 4 * (lam // 128)):
        p = self.p
        y = []
        iwd = 0
        re = rcon(p.lam)
        for j in range(p.Ske):
            t = []
            for i in range(8):
                v = self.B.add(x[8 * j + i], xk[iwd + 8 * (j % 4) + i])
                if j % re == 0:
                    v = self.B.addc(v, (RCON[j // re] >> i) & 1)
                t.append(v)
            y += self.InverseAffine(t, 1)
            if j % 4 == 3:
                iwd += 192 if p.lam == 192 else 128
        return y

    def KeyExpCstrnts(self, w, **kw):
        p = self.p
        B = self.B
        k = self.KeyExpFwd(w)
        wb = self.KeyExpBkwd(w[p.lam :], k, **kw)
        iwd = 32 * (p.Nk - 1)
        rot = True
        z = []
        for j in range(p.Ske // 4):
            kh = [None] * 4
            ks = [None] * 4
            wh = [None] * 4
            ws = [None] * 4
            for r in range(4):
                rp = (r + 3) % 4 if rot else r
                kh[rp] = self.ByteCombine(k[iwd + 8 * r : iwd + 8 * r + 8])
                ks[rp] = self.SquareAndCombine(k[iwd + 8 * r : iwd + 8 * r + 8])
                wh[r] = self.ByteCombine(wb[32 * j + 8 * r : 32 * j + 8 * r + 8])
                ws[r] = self.SquareAndCombine(wb[32 * j + 8 * r : 32 * j + 8 * r + 8])
            if p.lam == 256:
                rot = not rot
            for r in range(4):
                z.append(B.add(B.mul(ks[r], wh[r]), kh[r]))
                z.append(B.add(B.mul(kh[r], ws[r]), wh[r]))
            iwd += 192 if p.lam == 192 else 128
        return z, k

    def EncCstrnts(self, inn, out, w, k):
        p = self.p
        z = []
        sb = self.AddRoundKey(inn, k[0])
        for r in range(p.R // 2):
            st = self.AddRoundKeyBytes(
                self.MixColumns(self.ShiftRows(self.SBoxEval(sb))), k[2 * r + 1]
            )
            if r == p.R // 2 - 1:
                t = self.AddRoundKey(out, k[p.R])
            else:
                t = w[p.Nbits * r : p.Nbits * (r + 1)]
            b = self.InverseSBoxEval(self.InverseShiftRows(t))
            z += [self.B.add(b[i], st[i]) for i in range(p.Nb)]
            if r != p.R // 2 - 1:
                sb = self.AddRoundKey(self.BitwiseMixColumns(t), k[2 * r + 2])
        return z

    def OWFConstraints(self, w, x, y, keyexp, **kw):  # x,y lists of public bits
        p = self.p
        B = self.B
        z = [B.lift(B.mul(w[0], w[1]), self.dzk - 2)]
        out = []
        if p.em:
            kb = keyexp(x)
            kf = [B.const(c) for c in kb]
            inn = list(w[: p.lam])
            out.append([B.add(w[i], B.const(y[i])) for i in range(p.lam)])
        else:
            inn = [B.const(c) for c in x]
            out.append([B.const(c) for c in y[:128]])
            if p.beta == 2:
                out.append([B.const(c) for c in y[128:256]])
            zt, kf = self.KeyExpCstrnts(w[: p.lke], **kw)
            z += [B.lift(a, self.dzk - 2) for a in zt]
        k = [kf[p.Nbits * i : p.Nbits * (i + 1)] for i in range(p.R + 1)]
        for b in range(p.beta):
            wt = w[p.lke + b * p.lenc : p.lke + (b + 1) * p.lenc]
            if b == 1:
                inn[0] = B.add(inn[0], B.const(1))
            z += self.EncCstrnts(inn, out[b], wt, k)
        return z

    def All(self, w, x, y, keyexp, **kw):  # Fig 7.19 lines 9,11
        B = self.B
        return [
            B.lift(B.mul(a, B.add(B.const(1), a)), self.dzk - 2) for a in w
        ] + self.OWFConstraints(w, x, y, keyexp, **kw)
