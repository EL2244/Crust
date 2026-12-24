"""The chain from level 14 down: one-hot vectors, mixing, heads, outputs and the last stage. Two binary steps over maps share one change of key."""
from _acyclic_top import *

INV, ZETA, G5 = RS[7], RS[8], GOL[5]
xp = lambda s, sign=1: sign if s % 512 == 0 else -sign if s % 512 == 256 else ("-" if sign < 0 else "") + "x%d" % (s % 512)


def onehot(B, x):
    memo = {}
    a, b = (B.hoist([(x, m, 1)], "L6", 1, memo=memo) for m in (ID, rot(1)))
    bits = B.mul(a, b, 1, "L7")
    picked = [B.lin(bits, [(bits, picks(g))]) for g in range(3)]
    y = B.carry(B.hoist(list(zip(picked, (ID, compose(Z4, rot(2)), compose(Z2, rot(4))), (1, 1, 1))), "L8"), "M1")
    for to, steps in (("M2", (0, 1)), ("M3", (0, 2, 4, 6)), ("M4", (0, 8, 16, 24))):
        y = B.hoist([(y, rot(i), 1) for i in steps], to)
    memo = {}
    image = [B.hoist([(y, m, 1)], "M5", memo=memo) for m in (ID, rot(32), rot(64), rot(96), INV)]
    c = [B.lin(a, [(a, halves(i))], ("rows", 1, HOT_ROWS, [385 * y.factor % P4] * 32, 0)) for i, a in enumerate(image)]
    c = [B.rescale(a, 1) for a in c]
    last = B.carry(c[4], "M7", 9)
    return B.mul(B.mul(B.mul(c[0], c[1], 1, "M6"), B.mul(c[2], c[3], 1, "M6"), 1, "M7"), last, 2, "M8")


def mix(B, x, y):
    memo = {}
    p = [B.hoist([(y if i >= 5 else x, GOL[i % 5], mixer_sign(q // 2, i // 5, i % 5 + 5 * (q % 2))) for i in range(10)], "M1", memo=memo) for q in range(4)]
    memo = {}
    m = [B.hoist([(p[0], ID, 1), (p[1], G5, 1), (p[2], RS[0], s), (p[3], compose(G5, RS[0]), s)], "M2", memo=memo) for s in (1, -1)]
    for k, to in ((1, "M3"), (3, "M4"), (5, "M5"), (7, "M7")):
        memo = {}
        m = [B.hoist([(m[0], ID, 1), (m[1], RS[k], 1), (m[0], RS[k + 1], s), (m[1], compose(RS[k], RS[k + 1]), -s)], to, memo=memo) for s in (1, -1)]
    return m


def heads(B, raw, unit, sign):
    """unit is W8 under L8, and raw the wire under L7 of which it is the image."""
    c0, memo = B.carry(unit, "M1"), {}
    c1, c0 = B.hoist([(c0, ID, 1), (c0, rot(1), 1)], "M2", memo=memo), B.hoist([(c0, ID, 1)], "M2", memo=memo)
    r, memo = lambda x, *steps: [(x, rot(i), 1) for i in steps], {}
    c3, a, b = (B.hoist(t, "M3", memo=memo) for t in (r(c1, 0, 2, 4, 6), r(c1, 0), r(c1, 0) + r(c0, 2)))
    memo = {}
    c5, a, b = (B.hoist(t, "M4", memo=memo) for t in (r(c3, 0, 8, 16, 24), r(c3, 0, 8, 16) + r(a, 24), r(c3, 0, 8, 16) + r(b, 24)))
    memo = {}
    c7, a, b = (B.hoist(t, "M5", memo=memo) for t in (r(c5, 0, 32, 64, 96), r(c5, 0, 32) + r(a, 64), r(c5, 0, 32, 64) + r(b, 96)))
    memo = {}
    first = B.hoist([(c7, ID, 1), (c7, INV, 1), (a, ZETA, 1), (b, ID, -1)], "M7", memo=memo)
    second, memo = B.hoist([(b, ID, 1)], "M7", memo=memo), {}
    s0, s1 = (B.hoist([(sign, m, 1)], "M7", memo=memo) for m in (ID, rot(1)))
    x = [B.rescale(B.mul(s0, s1, 2, "M8"), 1), B.apply(raw, Z4, "M8", 2), B.mul(first, first, 2, "M8"), B.mul(second, second, 2, "M8")]
    return weigh_heads(B, x)


def to_coefficients(B, z):
    memo, baby = {}, {}
    low = [B.hoist([(z, rot(i), 1)], "T1", memo=memo) for i in range(4)]
    for i, a in enumerate(low):
        memo = {}
        baby.update({i + j: B.hoist([(a, rot(j), 1)], "T2", memo=memo) for j in (0, 4, 8, 12)})
    part = [B.lin(baby[0], [(baby[b], ("d", g, b)) for b in range(16)]) for g in range(16)]
    h = [B.hoist([(part[4 * j + i], rot(16 * i), 1) for i in range(4)], "T3") for j in range(4)]
    return B.hoist(list(zip(h, (ID, rot(64), INV, compose(rot(64), INV)), (1, 1, 1, 1))), "W")


def sweep(B, y, zeta):
    y = B.hoist([(y, GOL[i], 1) for i in range(5)], "S1")
    y = B.hoist([(y, compose(g, z), 1) for g in (ID, G5) for z in (ID, ZETA)[:1 + zeta]], "S2")
    return B.hoist([(y, m, 1) for m in (ID, Z2, Z4)], "S3")


def split(B, y):
    y, memo, four = sweep(B, y, 1), {}, (ID, FROB, rot(64), compose(FROB, rot(64)))
    T = [B.hoist([(y, m, 1) for m in four], "S4", memo=memo), B.hoist([(y, m, xp(-1, s)) for m, s in zip(four, (1, -1, -1, 1))], "S4", memo=memo)]
    out, e = {}, rot(16)[0]
    for j, t in enumerate(T):
        memo = {}
        for a in (0, 1):
            for b in (0, 1):
                k = [xp(-2 * a - 4 * b), xp(-2 * a - 4 * b, (-1)**a), xp(-2 * a * e - 4 * b, (-1)**b), xp(-2 * a * e - 4 * b, (-1)**(a + b))]
                out[j + 2 * a + 4 * b] = B.hoist(list(zip([t] * 4, (ID, rot(32), rot(16), rot(48)), k)), "S5", memo=memo)
    c = {}
    for j in range(0, 8, 2):
        w, memo = B.add(B.plain("root", out[j], 1), B.plain("root", out[j + 1], 4)), {}
        c[j] = B.hoist([(w, ID, 1), (w, rot(8), 1)], "ok", memo=memo)
        c[j + 8] = B.hoist([(w, ID, xp(-8)), (w, rot(8), xp(-8, -1))], "ok", memo=memo)
    return [B.plain("fold", c[j - j % 2], (1, -3, -1, -2) if j % 2 else (-1, -2, 1, -3)) for j in range(16)]


def join(B, h):
    """Three merges in one step of eight maps. The merge at s by the map t sends a, b to a + X^s b + t(a - X^s b)."""
    c, terms = [B.plain("dual", y, ("head%d" % k, 128)) for k, y in enumerate(h)], []
    for m1 in (0, 1):
        for m2 in (0, 1):
            for m3 in (0, 1):
                maps, y = [INV] * m1 + [rot(1)] * m2 + [rot(2)] * m3, None
                back = pow(compose(*maps)[0], 127, 512)
                for k in range(7):
                    bits = (k >> 2, k >> 1 & 1, k & 1)
                    s = bits[0] * 128 * compose(*maps)[0] + bits[1] * 64 * compose(*maps[m1:])[0] + bits[2] * 32 * compose(*maps[m1 + m2:])[0]
                    s = (s * back + 256 * (bits[0] * m1 + bits[1] * m2 + bits[2] * m3)) % 512
                    t = B.plain("power", c[k], s) if s else c[k]
                    y = B.add(y, t) if y else t
                terms.append((y, compose(*maps), 1))
    y = sweep(B, B.carry(B.hoist(terms, "T1"), "U"), 0)
    y = B.hoist([(y, m, 1) for m in (ID, FROB, rot(64), compose(FROB, rot(64)))], "S4")
    y = B.hoist([(y, rot(i), 1) for i in (0, 32, 16, 48)], "S5")
    return B.plain("fold", B.hoist([(y, ID, 1), (y, rot(8), 1)], "ok"), (-1, -1, -1, -1))


ORDER = ["A0", "A1"] + K[:10] + L + ["M%d" % i for i in range(1, 9)] + ["T1", "T2", "T3", "W", "U"] + ["S%d" % i for i in range(1, 6)] + ["ok"]


def block(B):
    phi = residues(B)
    table = [lift_table(B, i // 3, B.mark("looked", look_up(B, True, cell_poly(i // 3), phi[i]))) for i in range(6)]
    sign = [x for i in (6, 7) for x in sign_pair(B, B.mark("looked", look_up(B, False, sign_poly(), phi[i])))]
    hot = onehot(B, sign[3])
    lifted = [lift_sign(B, x) for x in sign]
    B.marks.update(residue=phi, table=table, sign=sign, hot=[hot], lifted=lifted)
    p, memo = [B.add(table[i], table[3 + i]) for i in range(3)], {}
    t = [B.hoist(x, "L8", memo=memo) for x in ([(p[0], ID, 1), (p[0], Z2, 1)], [(p[0], Z4, 1), (p[1], ID, 1)], [(p[1], Z2, 1), (p[1], Z4, 1)],
                                               [(p[2], ID, 1), (p[2], Z2, 1)], [(p[2], Z4, 1)])]
    m, n, x = mix(B, t[0], t[1]), mix(B, t[2], t[3]), []
    for w, s in enumerate(lifted):
        masked = B.carry(B.lin(s, [(s, ("rows", 4, HOT_ROWS if w == 3 else [], [], B.gone(10, 1)))]), "M7", d=1)
        x.append(B.mul((B.add if w < 2 else B.sub)(m[w % 2], n[w % 2]), replace(masked, factor=s.factor), 2, "M8"))
    h = heads(B, p[2], t[4], lifted[3])
    sbar = [B.rescale(B.row("sbar", i, 8, 4, "W"), 1) for i in range(5)]
    last = B.add(x[3], replace(B.raise_(hot), factor=x[3].factor))
    wide = [to_coefficients(B, B.add(a, B.lin(b, [(b, "delta")]))) for a, b in ((x[0], x[1]), (x[2], last))]
    under = [B.rescale(y, 1) for y in wide]
    u = [B.mul(wide[k // 3], sbar[k % 3], 1, "U") for k in range(6)]
    u.append(B.mulsum([(wide[0], sbar[3]), (wide[1], sbar[4])], None, 7, wide[0].factor * sbar[3].factor % P4, 4, "U", 1))
    holder = B.carry(wide[1], "U", d=1)
    out = [B.carry(y, "ok") for y in under] + u + h + [holder]
    B.part, ends = "last", {}
    for k in range(7):
        ends["u%d" % k] = split(B, B.plain("dual", u[k], ("all", 80)))
    y = None
    for k in range(7):
        t = B.plain("dual", holder, ("hot%d" % k, 80))
        y = B.add(y, B.plain("power", t, 32 * k)) if k else t
    ends["hot"], ends["packed"] = split(B, y), [join(B, h)]
    B.part = "load"
    ends["gamma"] = split(B, B.plain("dual", B.row("gamma", 0, 6, 4, "U"), ("zero", 80)))
    return out, ends, under[0].factor, hot.factor * inv(x[3].factor * 343) % P
