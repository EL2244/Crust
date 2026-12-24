"""The chain from level 29 to level 9: residues, look-ups, lifts and signs. Most copies of a product under a later key are carried before its drop."""
from _acyclic_base import *

K = ["K%d" % i for i in range(10)] + ["L0"]
L = ["L%d" % i for i in range(9)]


def residues(B):
    seed, out = [B.row("seed", b, 29, 1, "A0") for b in range(48)], []
    for i in range(8):
        inner = [B.lin(Ct(0, 29, 1, 1), [(seed[b], ("a", i, g, b)) for b in range(48)]) for g in range(8)]
        half = [B.hoist([(inner[4 * h + j], rot(16 * j), 1) for j in range(4)], "A1") for h in range(2)]
        y = B.hoist([(half[h], compose(rot(64 * h), f), 1) for h in range(2) for f in (ID, FROB)], "K0")
        out.append(B.absorb(y, "%d trace=1" % i))
    return out


def walk(B, x, stops, d):
    """x is a value before its drop. A stop (key, level, wanted) carries it on at this level, and gives a copy after a drop of d primes if wanted."""
    out = {}
    for n, (key, l, wanted) in enumerate(stops):
        if n == len(stops) - 1:
            out[key] = B.carry(x, key, l, d)
        else:
            x = B.carry(x, key, l)
            if wanted:
                out[key] = B.rescale(x, d)
    return out


def look_up(B, odd, c, raw):
    """raw is a residue at level 29, before its drop. For the quarters the input of the polynomial is its square."""
    x, o, gone = B.rescale(raw, 1), 0 if odd else 1, B.gone
    keep = lambda a, b, l, to: B.mulsum([(a, b)], None, l, a.factor * b.factor % P4, 1, to, 0)
    times = lambda a, b, l, to: B.mulsum([(a, b)], None, l, a.factor * b.factor % P4, 1, to, 1)
    up, at, main = {}, {}, x
    for i in range(9):
        if 3 * odd <= i <= 6:
            up[i + 1] = keep(main, main, 28 - i, K[i + 1])
            main = B.rescale(up[i + 1], 1)
        else:
            main = times(main, main, 28 - i, K[i + 1])
        at[i + 1, K[i + 1]] = main
    put = lambda i, got: at.update({(i, k): v for k, v in got.items()})
    if odd:
        put(0, walk(B, raw, [("K1", 26, 1), ("K2", 25, 1), ("K3", 24, 1), ("K7", 23, 1)], 2))
        x3 = keep(at[0, "K1"], at[1, "K1"], 24, "K2")
        three = {"K2": B.rescale(x3, 1), **walk(B, x3, [("K3", 23, 1), ("K7", 22, 1)], 1)}
        five, seven = (keep(a, at[2, "K2"], 23, "K3") for a in (at[0, "K2"], three["K2"]))
        low = [at[0, "K3"], three["K3"], B.rescale(five, 1), B.rescale(seven, 1)]
        baby = [at[0, "K7"], three["K7"], B.carry(five, "K7", 22, 1), B.carry(seven, "K7", 22, 1)] + [times(a, at[3, "K3"], 22, "K7") for a in low]
        baby = list(zip(range(1, 16, 2), baby))
    else:
        put(1, walk(B, up[1], [("K2", 24, 1), ("K3", 23, 1), ("K7", 22, 1)], 1))
        put(2, walk(B, up[2], [("K3", 23, 1), ("K7", 22, 1)], 1))
        u3 = keep(at[1, "K2"], at[2, "K2"], 23, "K3")
        baby = [at[1, "K7"], at[2, "K7"], B.carry(u3, "K7", 22, 1), B.carry(up[3], "K7", 22, 1)] + \
               [times(a, at[3, "K3"], 22, "K7") for a in (at[1, "K3"], at[2, "K3"], B.rescale(u3, 1))]
        baby = list(zip(range(1, 8), baby))
    put(4, walk(B, up[4], [("K5", 24, 1), ("K6", 23, 1), ("K7", 22, 1)], 1))
    put(5, walk(B, up[5], [("K6", 23, 1), ("K7", 22, 1)], 1))
    put(6, walk(B, up[6], [("K7", 22, 1)], 1))
    put(7, walk(B, up[7], [("K8", 21, 1)], 1))
    g3 = keep(at[5, "K5"], at[4, "K5"], 23, "K6")
    big = [at[4, "K7"], at[5, "K7"], B.carry(g3, "K7", 22, 1), at[6, "K7"]] + \
          [times(at[6, "K6"], a, 22, "K7") for a in (at[4, "K6"], at[5, "K6"], B.rescale(g3, 1))]
    b = 16 >> o
    s, top = 8 * b, gone(19, 1)

    def piece(j, f):
        job = lambda i, g: B.lincomb([(w, c[s * j + b * i + r]) for r, w in baby], c[s * j + b * i], 21, g % P4, 1, 1)
        leaves = [job(i, f * gone(21, 1) * inv(big[i - 1].factor)) for i in range(1, 8)]
        return B.mulsum(list(zip(leaves, big)), job(0, f * gone(21, 1)), 21, f * gone(21, 1) % P4, 1, "K8", 1)

    s1, s2, s4 = at[7, "K8"], at[8, "K8"], at[9, "K9"]
    s3, early = times(s2, s1, 20, "K9"), top * gone(20, 1) % P4
    rest = early * inv(s4.factor) % P4
    q1, q2, q3 = piece(1, early * inv(s1.factor)), piece(2, early * inv(s2.factor)), piece(3, top * inv(s3.factor))
    q5, q4 = piece(5, rest * inv(s1.factor)), piece(4, rest)
    if not odd:
        q4 = B.lincomb([(q4, 1), (s2, c[6 * s])], 0, 20, rest, 1, 1)
    r = B.mulsum([(q5, s1)], q4, 20, rest, 1, "K9", 1)
    low = B.mulsum([(q1, s1), (q2, s2)], piece(0, early), 20, early, 1, "K9", 1)
    return B.mulsum([(B.carry(q3, "K9", 19), s3), (r, s4)], low, 19, top, 1, "L0", 1)


def lift_table(B, t, y):
    y = B.widen(y)
    z, y1 = B.mul(y, y, 0, "L1"), B.carry(y, "L1")
    zz, zc = B.mul(z, z, 0, "L2"), B.carry(z, "L2")
    last = B.mul(y1, B.lincomb([(z, 1)], -225, 18, z.factor, 4, 4), 2, "L2")
    leaf = [B.rescale(B.lincomb([(zz, 1), (zc, -(a + b))], a * b, 18, zz.factor, 4, 4), 2) for i in range(7) for a, b in [((i + 1)**2, (14 - i)**2)]]
    z2, z1, node = B.rescale(zz, 2), B.rescale(zc, 2), leaf + [last]
    four = [B.mul(node[2 * i], node[2 * i + 1], 1, "L3") for i in range(4)]
    z3, z4 = B.mul(z2, z1, 1, "L3"), B.mul(z2, z2, 1, "L3")
    n0, n1 = B.mul(four[0], four[1], 2, "L4"), B.mul(four[2], four[3], 2, "L4")
    za, zb = B.carry(zc, "L3", 16), B.carry(zz, "L3", 16)
    high = [B.mul(z4, x, 2, "L4") for x in (B.rescale(za, 1), B.carry(z2, "L3", 15), z3, z4)]
    base = [B.carry(za, "L4", 15, 2), B.carry(zb, "L4", 16, 3), B.carry(z3, "L4", 15, 2), B.carry(z4, "L4", 15, 2)] + high[:3]
    wf = n0.factor * n1.factor * inv(B.gone(13, 1)) % P4
    stop, wd = B.gone(10, 1), wf * inv(B.gone(12, 2)) % P4
    inner, wide, part = stop * inv(wd * wd) % P4, stop * B.gone(12, 2) % P4, []
    for i in range(4):
        f, c = [wide, wide * inv(wf), inner, inner * inv(wf)][i] * B.gone(13, 1) % P4, LIFTS[t][i]
        upper = B.lincomb(list(zip(base, c[9:])), c[8], 13, f * inv(high[3].factor) % P4, 4, 4 - i)
        part.append(B.mulsum([(upper, high[3])], B.lincomb(list(zip(base, c[1:8])), c[0], 13, f, 4, 4 - i), 13, f, 4, "L5", 1))
    w, y5 = B.mul(n0, n1, 1, "L5"), B.carry(y1, "L5", 12)
    w2 = B.mul(w, w, 2, "L6")
    both = B.mulsum([(w, part[3]), (y5, part[2])], None, 12, inner, 4, "L6", 2)
    low = B.mulsum([(w, part[1]), (y5, part[0])], None, 12, wide, 4, "L6", 2)
    return B.mulsum([(w2, both)], low, 10, stop, 4, "L7", 1)


def coset_product(B, c):
    memo = {}
    same, one, two = (B.hoist([(c, m, 1)], "L3", memo=memo) for m in (ID, Z2, Z4))
    first = B.mul(same, one, 1, "L4")
    return B.mul(first, B.carry(B.lincomb([(two, 1)], 0, 16, B.gone(16, 2) * inv(first.factor) % P4, 1, 1), "L4", d=1), 1, "L5")


def sign_pair(B, u):
    raw = B.mul(u, u, 0, "L1")
    u2 = B.rescale(raw, 1)
    odd = B.carry(B.lincomb([(u, 354)], 0, 18, B.gone(18, 1), 1, 1), "L1", d=1)
    rest = B.carry(B.lincomb([(u, 416)], 0, 17, u2.factor, 1, 1), "L1")
    first = B.mulsum([(u2, odd)], rest, 17, u2.factor, 1, "L2", 1)
    return coset_product(B, first), coset_product(B, B.truncate(B.carry(raw, "L2", d=1), 16))


def lift_sign(B, x):
    e = B.widen(x)
    e2, ec = B.mul(e, e, 0, "L6"), B.carry(e, "L6")
    e3, e4, ed = B.mul(e2, ec, 0, "L7"), B.mul(e2, e2, 2, "L7"), B.carry(ec, "L7")
    a = B.rescale(B.lincomb([(ed, 35), (e3, -35)], 0, 14, 1, 4, 4), 2)
    b = B.rescale(B.lincomb([(ed, 21), (e3, -5)], 0, 14, 1, 4, 4), 2)
    f = e4.factor * b.factor % P4
    c = B.mulsum([(e4, b)], B.lincomb([(a, 1)], 0, 12, f, 4, 4), 12, f, 4, "L8", 2)
    return replace(c, factor=c.factor * 16 % P4)
