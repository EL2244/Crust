"""Checks the fields, the gadgets and the whole constraint system of the six one-way functions.

The checks on single bytes are exhaustive. Those on the whole system use sampled keys;
check_wiring.py covers all inputs.
"""

import random

from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

import rijndael as RJ
from common import bits, irreducible, ok, to_bytes
from transcription import CHI, GF, ZK, Param, Signer, Taint, Verifier

# The exponents in the polynomial form of each generator, as Appendix A.1 prints them.
EXPONENTS = {
    128: """
        122 120 117 116 115 114 112 111 106 104 102 100 98 96 95 93 91 88 87 84 82 81 80 79 76 75
        73 68 67 66 63 61 56 53 52 51 50 49 48 47 46 45 43 39 37 35 34 30 28 26 24 22 21 15 14 11
        10 9 3 2 0
    """,
    192: """
        189 188 184 179 177 176 175 174 171 164 162 155 154 153 150 149 147 145 144 141 140 138
        137 134 133 129 127 126 125 122 121 118 117 114 112 111 110 108 106 105 104 102 101 99 98
        95 92 90 89 86 85 83 82 81 79 77 76 75 74 72 71 70 69 67 65 63 62 59 58 55 54 51 47 45 41
        40 39 38 36 34 32 30 29 27 26 25 24 21 20 19 15 12 10 9 8 6 5 1 0
    """,
    256: """
        250 247 246 243 240 239 237 235 231 230 227 226 225 224 221 215 214 211 208 206 204 203
        197 196 193 192 191 190 188 187 186 185 184 181 177 175 172 171 166 162 160 159 158 157
        156 155 151 150 149 148 144 143 142 141 136 134 133 131 129 127 125 124 123 122 121 119
        118 116 114 113 111 107 106 104 101 100 99 95 93 86 82 81 80 78 75 74 73 70 69 66 65 64 63
        60 58 57 55 52 50 49 48 47 43 38 33 27 25 24 23 22 20 19 18 17 15 14 13 12 11 10 9 7 6 5 2
        1 0
    """,
}
random.seed(1)


def rb(n):
    """n random bytes."""
    return bytes(random.getrandbits(8) for _ in range(n))


# ---- The cipher
pt = bytes.fromhex("00112233445566778899aabbccddeeff")
for n, ct in (
    (16, "69c4e0d86a7b0430d8cdb78070b4c55a"),
    (24, "dda97ca4864cdfe06eaf70a0ec0d7191"),
    (32, "8ea2b7ca516745bfeafc49904b496089"),
):
    ok("FIPS-197 App.C AES-%d" % (8 * n), RJ.enc(bytes(range(n)), pt).hex() == ct)
ok(
    "AES vs OpenSSL, 300 random",
    all(
        (lambda k, m: RJ.enc(k, m) == Cipher(algorithms.AES(k), modes.ECB()).encryptor().update(m))(
            rb(n), rb(16)
        )
        for n in (16, 24, 32)
        for _ in range(100)
    ),
)
print("Rijndael192/192 zero:", RJ.enc(bytes(24), bytes(24)).hex())
print("Rijndael256/256 zero:", RJ.enc(bytes(32), bytes(32)).hex())

# ---- The fields: fact (F1)
F8 = GF(8)
for n in (8, 128, 192, 256):
    ok("P_%d irreducible (Rabin)" % n, irreducible(n))
FK = {}
for n in (128, 192, 256):
    F = FK[n] = GF(n)
    a = F.a8
    ok("polynomial form = hex form %d" % n, sum(1 << int(i) for i in EXPONENTS[n].split()) == a)
    ok("P8(alpha8)=0 in F_2^%d" % n, F.pw(a, 8) ^ F.pw(a, 4) ^ F.pw(a, 3) ^ a ^ 1 == 0)
    ok(
        "ByteCombine multiplicative & injective %d (32896 unordered pairs)" % n,
        len({F.bytecomb(x) for x in range(256)}) == 256
        and all(
            F.mul(F.bytecomb(x), F.bytecomb(y)) == F.bytecomb(RJ.gm(x, y))
            for x in range(256)
            for y in range(x, 256)
        ),
    )
# The constants zeta_i of Appendix A.2, by their exponents.
A2 = [
    [2, 0],
    [3, 0],
    [7, 6, 5, 4, 3, 0],
    [5, 2, 0],
    [7, 6, 5, 4, 2],
    [0],
    [7, 5, 4, 2, 0],
    [7, 3, 2, 1, 0],
    [6, 5, 1, 0],
]
ok(
    "App A.2 zeta_i = ByteCombine(chi_i)",
    all(sum(1 << e for e in A2[i]) == CHI[i] for i in range(9)),
)

# ---- The gadgets for one byte, on all inputs, in F_256 and each large field: (F2) to (F4)
for name, F in [("F256", F8)] + [("K%d" % n, FK[n]) for n in FK]:
    Z = ZK(Verifier(F, 1), Param(128, False))
    c = lambda x: [(1, b) for b in bits([x])]
    v = lambda l: to_bytes([t[1] for t in l])[0]
    ok(name + " SquareBits", all(v(Z.SquareBits(c(x))) == RJ.gm(x, x) for x in range(256)))
    ok(name + " InverseAffine", all(v(Z.InverseAffine(c(RJ.aff(x)), 1)) == x for x in range(256)))
    ok(
        name + " Conjugates",
        all(
            [t[1] for t in Z.Conjugates(c(x))[0]]
            == [F.bytecomb(F8.pw(x, 1 << j)) for j in range(8)]
            for x in range(256)
        ),
    )
    ok(
        name + " SBoxEval",
        all(Z.SBoxEval(c(x))[0] == (7, F.bytecomb(RJ.SB[x])) for x in range(256)),
    )
    ok(
        name + " InverseSBoxEval",
        all(Z.InverseSBoxEval(c(RJ.SB[x]))[0] == (7, F.bytecomb(x)) for x in range(256)),
    )
ok(
    "Prop 7.4 exhaustive",
    all(
        ((F8.mul(F8.mul(a, a), b) == a and F8.mul(a, F8.mul(b, b)) == b) == (b == RJ.INV[a]))
        for a in range(256)
        for b in range(256)
    ),
)

# ---- The whole system. Table 3.3 gives ell, C, ell_ke, ell_enc, S_ke and S_enc.
TAB = {
    (128, 0): (960, 1121, 448, 512, 40, 160),
    (192, 0): (1728, 1985, 448, 640, 32, 192),
    (256, 0): (2208, 2537, 672, 768, 52, 224),
    (128, 1): (640, 721, 128, 512, 0, 160),
    (192, 1): (1152, 1297, 192, 960, 0, 288),
    (256, 1): (1792, 2017, 256, 1536, 0, 448),
}


def OWF(p, k, x):
    if p.em:
        return bytes(a ^ b for a, b in zip(RJ.enc(x, k), k))
    y = RJ.enc(k, x)
    if p.beta == 2:
        y += RJ.enc(k, bytes([x[0] ^ 1]) + x[1:])
    return y


def Ext(p, k, x):  # Fig 7.13, using the reference cipher's trace
    if not p.em:
        W, _ = RJ.expand(k, 4)
        w = bytes(k)
        ik = p.Nk
        for j in range(p.Ske // 4):
            w += bytes(W[ik])
            ik += 6 if p.lam == 192 else 4
        ins = [x] + ([bytes([x[0] ^ 1]) + x[1:]] if p.beta == 2 else [])
        key = k
    else:
        w = bytes(k)
        ins = [k]
        key = x
    for m in ins:
        tr = {}
        RJ.enc(key, m, tr)
        for j in range(1, p.R - 1):
            if j % 2 == 0:
                w += tr[j]
    return bits(w)


def kexp(p):
    """The key expansion on bits, which FAEST-EM applies to the public x."""
    return lambda xb: bits(bytes(b for wd in RJ.expand(to_bytes(xb), p.Nst)[0] for b in wd))


def key(p):
    """A random key from the restricted key space."""
    while True:
        k = rb(p.lam // 8)
        if k[0] & 3 != 3:
            return k


for lam in (128, 192, 256):
    for em in (0, 1):
        p = Param(lam, bool(em))
        nm = ("EM-" if em else "") + str(lam)
        F = FK[lam]
        ok(nm + " Table 3.3", (p.l, p.C, p.lke, p.lenc, p.Ske, p.Senc) == TAB[(lam, em)])
        Z8 = ZK(Verifier(F8, 1), p)
        ev = lambda w, x, y, **kw: [
            t[1] for t in Z8.All([(1, b) for b in w], bits(x), bits(y), kexp(p), **kw)
        ]
        good = True
        for t in range(20):
            k = key(p) if t else bytes(lam // 8)
            x = rb(p.Nbits // 8) if t else bytes(p.Nbits // 8)
            y = OWF(p, k, x)
            w = Ext(p, k, x)
            z = ev(w, x, y)
            good &= len(w) == p.l and len(z) == p.C and not any(z) and w[:lam] == bits(k)
        ok(nm + " CS1 on 20 keys (incl. all-zero), |z|=C", good)
        k = bytearray(key(p))
        k[0] |= 3
        k = bytes(k)
        z = ev(Ext(p, k, x), x, OWF(p, k, x))
        ok(
            nm + " key outside K violates exactly the key constraint",
            [i for i, t in enumerate(z) if t] == [p.l],
        )
        if lam == 192 and not em:
            k = key(p)
            y = OWF(p, k, x)
            print(
                "     constraints violated if rconEvry is read with a ceiling:",
                sum(1 for t in ev(Ext(p, k, x), x, y, rcon=lambda l: 8) if t),
            )

        # Which witness bits does each constraint read?
        ZT = ZK(Taint(F8), p)
        zt = ZT.All([(1, 1 << i) for i in range(p.l)], bits(x), bits(y), kexp(p))
        ok(nm + " all constraints have formal degree 7", all(t[0] == 7 for t in zt))
        # The segments, in the order in which they are forced: key words, then the states.
        segs = [(lam + 32 * j, 32) for j in range(p.Ske // 4)] + [
            (p.lke + b * p.lenc + r * p.Nbits, p.Nbits)
            for b in range(p.beta)
            for r in range(p.R // 2 - 1)
        ]
        groups = [list(range(p.l + 1 + 8 * j, p.l + 1 + 8 * j + 8)) for j in range(p.Ske // 4)]
        final = []
        base = p.l + 1 + 2 * p.Ske
        for b in range(p.beta):
            for r in range(p.R // 2):
                g = list(
                    range(
                        base + (b * (p.R // 2) + r) * p.Nb, base + (b * (p.R // 2) + r + 1) * p.Nb
                    )
                )
                (groups if r < p.R // 2 - 1 else final).append(g)
        tri = True
        plan = []
        for (s0, ln), g in zip(segs, groups):
            cover = {}
            for c in g:
                new = zt[c][1] >> s0
                tri &= new >> ln == 0  # no later witness bits
                lo = (new & -new).bit_length() - 1
                tri &= lo % 8 == 0 and new == 0xFF << lo  # exactly one byte of the new segment
                cover.setdefault(lo // 8, []).append(c)
            tri &= sorted(cover) == list(range(ln // 8))
            plan.append((s0, ln, cover))
        ok(
            nm + " each constraint reads earlier segments and one new byte; all bytes are covered",
            tri and len(segs) == len(groups) and sum(l for _, l in segs) + lam == p.l,
        )

        # Solve the constraints from k, for a wrong y, trying 256 values in each byte of a segment.
        k = key(p)
        x = rb(p.Nbits // 8)
        ytrue = OWF(p, k, x)
        y = bytearray(ytrue)
        y[random.randrange(len(y))] ^= 1 << random.randrange(8)
        y = bytes(y)
        w = bits(k) + [random.getrandbits(1) for _ in range(p.l - lam)]
        uniq = True
        for s0, ln, cover in plan:
            sol = {b: [] for b in cover}
            for val in range(256):
                w[s0 : s0 + ln] = bits(bytes([val]) * (ln // 8))
                z = ev(w, x, y)
                for b, cs in cover.items():
                    if not any(z[c] for c in cs):
                        sol[b].append(val)
            uniq &= all(len(v) == 1 for v in sol.values())
            w[s0 : s0 + ln] = bits(bytes(sol[b][0] for b in range(ln // 8)))
        z = ev(w, x, y)
        viol = [i for i, t in enumerate(z) if t]
        ok(
            nm + " the only solution is ExtendWitness; a wrong y violates exactly one constraint",
            uniq
            and w == Ext(p, k, x)
            and len(viol) == 1
            and any(viol[0] in g for g in final)
            and not any(ev(w, x, ytrue)),
        )

        # Over the large field: homogeneity, and agreement of the signer with the verifier.
        D = random.getrandbits(lam)
        t = random.getrandbits(lam)
        q = [random.getrandbits(lam) for _ in range(p.l)]
        a = ZK(Verifier(F, D), p).All([(1, v) for v in q], bits(x), bits(y), kexp(p))
        b = ZK(Verifier(F, F.mul(t, D)), p).All(
            [(1, F.mul(t, v)) for v in q], bits(x), bits(y), kexp(p)
        )
        t7 = F.pw(t, 7)
        ok(
            nm + " homogeneity G(tq,tD)=t^7 G(q,D) at a random point of K",
            all(F.mul(t7, u[1]) == v[1] for u, v in zip(a, b)),
        )
        V = [random.getrandbits(lam) for _ in range(p.l)]

        def cons(wv, yy, literal):
            S = ZK(Signer(F, literal), p).All(
                [(1, [V[i], wv[i]]) for i in range(p.l)], bits(x), bits(yy), kexp(p)
            )
            Vv = ZK(Verifier(F, D), p).All(
                [(1, V[i] ^ F.mul(wv[i], D)) for i in range(p.l)], bits(x), bits(yy), kexp(p)
            )
            P = ZK(Verifier(F, 1), p).All([(1, c) for c in wv], bits(x), bits(yy), kexp(p))
            Dp = [F.pw(D, i) for i in range(8)]
            r = True
            for s_, v_, f_ in zip(S, Vv, P):
                e = 0
                for i in range(7):
                    e ^= F.mul(s_[1][i], Dp[i])
                r &= e ^ F.mul(f_[1], Dp[7]) == v_[1]
            return r, P

        r, P = cons(w, ytrue, True)
        ok(
            nm + " honest: signer coeffs a0..a6 evaluate to verifier value; f=0 over K",
            r and not any(c[1] for c in P),
        )
        wk = [random.getrandbits(lam) for _ in range(p.l)]
        r, P = cons(wk, y, True)
        ok(nm + " arbitrary w in K^l: verifier value = sum a_j D^j + f(w) D^7", r)
