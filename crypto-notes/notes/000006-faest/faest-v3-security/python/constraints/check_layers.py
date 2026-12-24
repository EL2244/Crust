"""Checks the linear layers, the indices in the key schedule, and the three largest fields."""

import rijndael as RJ
from common import irreducible, ok, to_bytes
from transcription import GF, PL, ZK, Param, Verifier

F8 = GF(8)

# Fact (F5). These layers only add and scale, so it is enough to check them on a basis.
for Nst, p in ((4, Param(128, True)), (6, Param(192, True)), (8, Param(256, True))):
    Z = ZK(Verifier(F8, 1), p)
    n = 4 * Nst
    sh = {4: (0, 1, 2, 3), 6: (0, 1, 2, 3), 8: (0, 1, 3, 4)}[Nst]
    SR = lambda s: [s[4 * ((c + sh[r]) % Nst) + r] for c in range(Nst) for r in range(4)]
    MC = lambda s: [
        RJ.gm(2, s[4 * c + r])
        ^ RJ.gm(3, s[4 * c + (r + 1) % 4])
        ^ s[4 * c + (r + 2) % 4]
        ^ s[4 * c + (r + 3) % 4]
        for c in range(Nst)
        for r in range(4)
    ]
    ok("ShiftRows perm Nst=%d" % Nst, Z.ShiftRows(list(range(n))) == SR(list(range(n))))
    lab = [(i, j) for i in SR(list(range(n))) for j in range(8)]
    ok(
        "InverseShiftRows o ShiftRows = id Nst=%d" % Nst,
        Z.InverseShiftRows(lab) == [(i, j) for i in range(n) for j in range(8)],
    )
    g = True
    for i in range(8 * n):
        e = [0] * (8 * n)
        e[i] = 1
        s = list(to_bytes(e))
        g &= list(to_bytes([t[1] for t in Z.BitwiseMixColumns([(1, b) for b in e])])) == MC(s)
        g &= [t[1] for t in Z.MixColumns([(7, b) for b in s])] == MC(s)
    ok("MixColumns, BitwiseMixColumns on all basis vectors Nst=%d" % Nst, g)

# For each S-box of the key schedule: its input, the word added to it, and its round constant.
for lam in (128, 192, 256):
    p = Param(lam, False)
    Nk = p.Nk
    J = [j for j in range(Nk, 4 * (p.R + 1)) if j % Nk == 0 or (Nk > 6 and j % Nk == 4)]
    ok("lambda=%d: #SubWord words = Ske/4 = %d, J=%s" % (lam, p.Ske // 4, J), len(J) == p.Ske // 4)
    step = 192 if lam == 192 else 128
    re = 4 * (lam // 128)
    g = True
    for t, j in enumerate(J):
        g &= j == Nk + (6 if lam == 192 else 4) * t  # Fig 7.13 ik
        g &= step * t == 32 * (j - Nk)  # Fig 7.15 iwd
        g &= 32 * (Nk - 1) + step * t == 32 * (j - 1)  # Fig 7.16 iwd
        rot = (t % 2 == 0) if lam == 256 else True
        g &= rot == (j % Nk == 0)
        for r in range(4):
            s = 4 * t + r
            has = s % re == 0
            g &= has == (j % Nk == 0 and r == 0)
            if has:
                g &= s // re == j // Nk - 1
    ok("lambda=%d: ik, iwd (x2), doRotWord, rconEvry indices agree with Fig 4.2" % lam, g)

# The fields of the leaf commitments.
for n, t in ((384, (12, 3, 2)), (576, (13, 4, 3)), (768, (19, 17, 4))):
    PL[n] = (1 << n) | sum(1 << e for e in t) | 1
    ok("P_%d irreducible" % n, irreducible(n))
