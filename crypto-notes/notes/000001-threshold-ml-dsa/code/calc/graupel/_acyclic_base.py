"""The program of a block with one key, a port of Program, LookUps and LastStage in lean/Graupel/Statement/Circuit, and the data that both programs read."""
import functools

from _acyclic_calls import *

WIDTHS = [[36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16], [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16]]
LIFTS = [[[41109836308, 116948604264, 340110195421, 102226921148, 326204155593, 303499475333, 282778374226, 195338137434, 339428749616, 279016383186,
           140052938869, 310548564182, 323230180940, 105391678521, 291194128183, 0],
          [82118666, 156339993, 234004527, 156829780, 240777119, 175551495, 137640195, 246152286, 169396753, 148153679, 263149239, 354693836, 147803070,
           29529231, 294860465, 215307381],
          [413091, 366256, 482971, 264613, 416257, 570600, 156327, 372350, 377863, 313401, 140179, 571823, 534224, 36383, 251020, 0],
          [20, 613, 303, 468, 31, 712, 110, 348, 594, 193, 509, 400, 252, 158, 453, 403]],
         [[153151568601, 286203524918, 156763400056, 34448242568, 341530487415, 323174587895, 176173742898, 271228296837, 52521744233, 95592210926,
           189091230074, 230827666522, 2127786913, 151741419315, 333086749424, 0],
          [65791477, 368508931, 45700859, 91090272, 108752696, 226941156, 410366304, 334774454, 361603510, 149580644, 24103978, 417356767, 8738172,
           149328020, 294921408, 33924615],
          [65392, 218999, 277626, 527323, 176512, 447242, 562832, 505016, 431004, 229868, 540707, 273737, 201414, 112948, 275863, 0],
          [104, 221, 720, 364, 368, 191, 324, 551, 562, 523, 648, 155, 594, 709, 109, 523]]]
G0, G1 = [1, 1, -1, 1, -1, 1, -1, -1, 1, 1], [1, 1, -1, 1, 1, 1, 1, 1, -1, -1]


def interpolate(xs, ys):
    whole = [1]
    for x in xs:
        whole = [(a - x * b) % P for a, b in zip([0] + whole, whole + [0])]
    out = [0] * len(xs)
    for x, y in zip(xs, ys):
        part, t = [0] * len(xs), 0
        for i in range(len(xs), 0, -1):
            t = (whole[i] + t * x) % P
            part[i - 1] = t
        v = functools.reduce(lambda a, c: (a * x + c) % P, reversed(part), 0)
        w = y * pow(v, -1, P) % P
        out = [(o + w * c) % P for o, c in zip(out, part)]
    return out


def cell(t, n): return sum(16 + sum(WIDTHS[t][:c]) < n for c in range(15))
@functools.cache
def cell_poly(t):
    half = interpolate([a * a % P for a in range(1, 385)], [cell(t, a) * pow(a, -1, P) % P for a in range(1, 385)])
    return [half[e // 2] if e % 2 else 0 for e in range(768)]
@functools.cache
def sign_poly(): return interpolate([a * a % P for a in range(385)], [pow(707, max(a - 1, 0) // 96, P) for a in range(385)])


rotate = lambda a, i: 128 * (a // 128) + (a + i) % 128
slot = lambda z, m, a: 256 * (20 * z + m) + a
mask_spot = lambda k, i: ([5, 11, 17][k % 3], rotate([31, 63, 95, 127, 159, 10, 42, 74, 106, 138, 170, 202][i], 2 * (k // 3)))
HOT_ROWS = [20 * (k // 3) + [5, 11, 17][k % 3] for k in range(7)]
picks = lambda g: ("spots", 1, [slot(0, *mask_spot(k, i)) for k in range(7) if k // 3 == g for i in range(5)])
halves = lambda i: ("rows", 1, HOT_ROWS, [385 - (a >> 4 - i) % 2 for a in range(32)], 0)
mixer_sign = lambda target, source, z: (G1 if source else G0)[z] if target == 0 else G0[-z % 10] if source else -G1[-z % 10]
giant = lambda g: pow(5, 16 * (g % 8), 512) * (511 if g >= 8 else 1) % 512
eps = lambda a: pow(5, a, 512) if a < 128 else 512 - pow(5, a - 128, 512)


def head_marks(k, n):
    if n == 0:
        return [(-((P4 + 2**i) // 2**(i + 1) * (P4 // 2 + 1)) % P4, slot(0, *mask_spot(k, i))) for i in range(12)]
    if n == 1:
        return [([1, 300, 90000, 385727][min(i // 40, 3)], slot(0, [5, 11, 17, 15, 1, 7][(219 * k + i) // 256], (219 * k + i) % 256)) for i in range(219)]
    return [([17365, 31483][n - 2], slot(0, [0, 2, 3, 4, 6, 8, 9][k], 0))]


SHAPES = {"rk": ("square", 29, 5, [0, 5, 10, 15, 20, 25]), "ks1": ("switch", 6, 2, range(6)), "gen": (rot(16), 29, 5, [0, 5, 10, 15, 20, 25]),
          "frob": (FROB, 29, 5, [0, 5, 10, 15, 20, 25]), "rs8": (RS[8], 9, 4, [0, 3, 6]), "x5": (rot(1), 29, 5, [0, 4, 8, 12, 16, 20, 25]),
          "z11": (GOL[1], 18, 5, [0, 9]), "x511": ((511, 0, 2, 0), 27, 5, [0, 9, 17]), "rk_mid": ("square", 18, 5, [0, 5, 9, 13]),
          "k96": (rot(96), 12, 5, [0, 4, 8]), "rs0": (RS[0], 14, 5, [0, 4, 8, 11]), "rs1": (RS[1], 13, 5, [0, 4, 8, 11]),
          **{"rs%d" % k: (RS[k], 12, 5, [0, 4, 8]) for k in range(2, 8)}, **{"gol%d" % i: (GOL[i], 9, 4, [0, 3, 6]) for i in range(1, 6)},
          "z2": (Z2, 16, 5, [0, 4, 8, 12]), "z4": (Z4, 16, 5, [0, 4, 8, 12])}
DERIVED = [("rk_mid", "rk", 1, 25), ("k96", "gen", 6, 18), ("rs0", "x5", 1, 20), ("rs1", "x5", 2, 19), ("rs2", "x5", 4, 18), ("rs3", "x5", 8, 18),
           ("rs4", "gen", 1, 18), ("rs5", "gen", 2, 18), ("rs6", "gen", 4, 18), ("rs7", "x511", 3, 22)] + \
          [("gol%d" % i, "z11", i, 18) for i in range(1, 6)] + [("z2", "x511", 4, 27), ("z4", "x511", 2, 27)]
ODD767 = (16, True, [(2**(i + 1), 2**i, 2**i, 28 - i) for i in range(9)] +
          [(3, 1, 2, 24), (5, 1, 4, 23), (7, 3, 4, 23), (9, 1, 8, 22), (11, 3, 8, 22), (13, 5, 8, 22), (15, 7, 8, 22),
           (48, 32, 16, 23), (80, 64, 16, 22), (96, 64, 32, 22), (112, 64, 48, 22), (384, 256, 128, 20)])
ALL384 = (8, False, [(2**(i + 1), 2**i, 2**i, 27 - i) for i in range(8)] +
          [(3, 1, 2, 23), (5, 1, 4, 22), (6, 2, 4, 22), (7, 3, 4, 22), (24, 16, 8, 23), (40, 32, 8, 22), (48, 32, 16, 22), (56, 32, 24, 22), (192, 128, 64, 20)])


def look_up(B, p, c, x):
    b, odd, recipes = p
    w, s, top, gone = {1: x}, 8 * b, B.gone(19, 1), B.gone
    for e, i, j, l in recipes:
        w[e] = B.mulsum([(w[i], w[j])], None, l, w[i].factor * w[j].factor % P4, 1, "rk", 1)

    def piece(j, l, f):
        job = lambda i, g: B.lincomb([(w[r], c[s * j + b * i + r]) for r in range(1, b) if not odd or r % 2], c[s * j + b * i], l, g % P4, 1, 1)
        leaves = [job(i, f * gone(l, 1) * inv(w[b * i].factor)) for i in range(1, 8)]
        return B.mulsum([(y, w[b * i]) for i, y in enumerate(leaves, 1)], job(0, f * gone(l, 1)), l, f * gone(l, 1) % P4, 1, "rk", 1)

    rest = top * inv(w[4 * s].factor) * gone(20, 1) % P4
    q = [piece(j, 21, top * inv(w[s * j].factor)) for j in (1, 2, 3)]
    q5, q4 = piece(5, 21, rest * inv(w[s].factor)), piece(4, 21, rest)
    if not odd:
        q4 = B.lincomb([(q4, 1), (w[2 * s], c[6 * s])], 0, 20, rest, 1, 1)
    r = B.mulsum([(q5, w[s])], q4, 20, rest, 1, "rk", 1)
    return B.mulsum([(q[0], w[s]), (q[1], w[2 * s]), (q[2], w[3 * s]), (r, w[4 * s])], piece(0, 20, top), 19, top, 1, "rk", 1)


def lift_table(B, t, y):
    y = B.widen(y)
    z = B.mul(y, y, 0)
    zz = B.mul(z, z, 0)
    last = B.mul(y, B.lincomb([(z, 1)], -225, z.level, z.factor, 4, 4), 2)
    leaf = [B.rescale(B.lincomb([(zz, 1), (z, -(a + b))], a * b, z.level, zz.factor, 4, 4), 2) for i in range(7) for a, b in [((i + 1)**2, (14 - i)**2)]]
    z2, z1 = B.rescale(zz, 2), B.rescale(z, 2)
    node = leaf + [last]
    four = [B.mul(node[2 * i], node[2 * i + 1], 1) for i in range(4)]
    z3, z4 = B.mul(z2, z1, 1), B.mul(z2, z2, 1)
    n0, n1 = B.mul(four[0], four[1], 2), B.mul(four[2], four[3], 2)
    high = [B.mul(z4, x, 2) for x in (z1, z2, z3, z4)]
    base = [z1, z2, B.rescale(z3, 2), B.rescale(z4, 2)] + high[:3]
    wf = n0.factor * n1.factor * inv(B.gone(13, 1)) % P4
    stop, wd = B.gone(10, 1), wf * inv(B.gone(12, 2)) % P4
    inner, part = stop * inv(wd * wd) % P4, []
    for i in range(4):
        d = 3 if i < 2 else 1
        f, c = [stop, stop * inv(wd), inner, inner * inv(wf)][i] * B.gone(13, d) % P4, LIFTS[t][i]
        upper = B.lincomb(list(zip(base, c[9:])), c[8], 13, f * inv(high[3].factor) % P4, 4, 4 - i)
        part.append(B.mulsum([(upper, high[3])], B.lincomb(list(zip(base, c[1:8])), c[0], 13, f, 4, 4 - i), 13, f, 4, "rk_mid", d))
    w = B.mul(n0, n1, 1)
    w2, w1 = B.mul(w, w, 2), B.rescale(w, 2)
    both = B.mulsum([(w, part[3]), (y, part[2])], None, 12, inner, 4, "rk_mid", 2)
    return B.mulsum([(w2, both), (w1, part[1]), (y, part[0])], None, 10, stop, 4, "rk_mid", 1)


def coset_product(B, c):
    one, two = B.apply(c, "z2"), B.apply(c, "z4")
    first = B.mul(c, one, 1)
    return B.mul(first, B.rescale(B.lincomb([(two, 1)], 0, c.level, B.gone(c.level, 2) * inv(first.factor) % P4, 1, 1), 1), 1)


def lift_sign(B, x):
    e = B.widen(x)
    e2 = B.mul(e, e, 0)
    e3, e4 = B.mul(e2, e, 0), B.mul(e2, e2, 2)
    a = B.rescale(B.lincomb([(e, 35), (e3, -35)], 0, e.level, 1, 4, 4), 2)
    b = B.rescale(B.lincomb([(e, 21), (e3, -5)], 0, e.level, 1, 4, 4), 2)
    f = e4.factor * b.factor % P4
    c = B.mulsum([(e4, b)], B.lincomb([(a, 1)], 0, e.level - 2, f, 4, 4), e.level - 2, f, 4, "rk_mid", 2)
    return replace(c, factor=c.factor * 16 % P4)


def sign_pair(B, u):
    u2 = B.mul(u, u, 1)
    odd = B.rescale(B.lincomb([(u, 354)], 0, u.level, B.gone(u.level, 1), 1, 1), 1)
    first = B.mulsum([(u2, odd)], B.lincomb([(u, 416)], 0, u2.level, u2.factor, 1, 1), u2.level, u2.factor, 1, "rk_mid", 1)
    return coset_product(B, first), coset_product(B, B.truncate(u2, first.level))


def onehot(B, x):
    x = B.rescale(x, 1)
    bits = B.mul(x, B.apply(x, "rs0"), 1)
    group = []
    for g in range(3):
        picked = B.lin(bits, [(bits, picks(g))])
        group.append(B.apply(B.apply(picked, ["", "z4", "z2"][g]), "rs%d" % g) if g else picked)
    y = B.add(B.add(group[0], group[1]), group[2])
    for k in range(5):
        y = B.add(y, B.apply(y, "rs%d" % k))
    image = [y] + [B.apply(y, k) for k in ("rs5", "rs6", "k96", "rs7")]
    c = [B.rescale(B.lin(a, [(a, halves(i))], ("rows", 1, HOT_ROWS, [385 * y.factor % P4] * 32, 0)), 1) for i, a in enumerate(image)]
    a, b = B.mul(c[0], c[1], 1), B.mul(c[2], c[3], 1)
    return B.mul(B.mul(a, b, 1), c[4], 2)


def mix(B, x, y):
    shift = [B.shift(y if i >= 5 else x, "gol%d" % (i % 5) if i % 5 else None) for i in range(10)]
    part = []
    for q in range(4):
        c = B.mixsum(x, [(shift[i], mixer_sign(q // 2, i // 5, i % 5 + 5 * (q % 2))) for i in range(10)])
        part.append(B.apply(c, "gol5") if q % 2 else c)
    m = B.add(part[0], part[1]), B.add(part[2], part[3])
    for k in range(9):
        image = B.apply(m[1], "rs%d" % k)
        low = B.sub(m[0], image)
        m = B.add(m[0], image), low
    return m


def to_coefficients(B, z):
    baby = [z]
    for i in range(1, 16):
        k = i.bit_length() - 1
        baby.append(B.apply(baby[i - 2**k], "rs%d" % k))
    part = [B.lin(z, [(baby[b], ("d", g, b)) for b in range(16)]) for g in range(16)]

    def half(o):
        a = part[o + 7]
        for i in range(7):
            a = B.add(B.apply(a, "rs4"), part[o + 6 - i])
        return a
    a = half(0)
    return B.add(a, B.apply(half(8), "rs7"))


def heads(B, unit, sign):
    c = [unit]
    for k in range(8):
        c.append(B.add(c[k], B.apply(c[k], "rs%d" % k)))
    firsts = lambda l: c[l[0]] if len(l) == 1 else B.add(c[l[0]], B.apply(firsts(l[1:]), "rs%d" % l[0]))
    whole, second = firsts([8, 6, 4, 3, 1]), firsts([6, 5, 4, 3, 1, 0])
    first = B.sub(whole, second)
    x = [B.rescale(B.mul(sign, B.apply(sign, "rs0"), 2), 1), B.rescale(unit, 2), B.mul(first, first, 2), B.mul(second, second, 2)]
    return weigh_heads(B, x)


def weigh_heads(B, x):
    return [B.rescale(B.lin(Ct(0, 7, 1, 4), [(y, ("marks", 4, head_marks(k, n), 256 * inv(y.factor) % P4)) for n, y in enumerate(x)]), 1) for k in range(7)]


def block(B):
    seed = [B.row("seed", b, 29, 1, "sk") for b in range(48)]
    phi = []
    for i in range(8):
        inner = [B.lin(Ct(0, 29, 1, 1), [(seed[b], ("a", i, g, b)) for b in range(48)]) for g in range(8)]
        y = inner[7]
        for g in range(6, -1, -1):
            y = B.add(B.apply(y, "gen"), inner[g])
        y = B.absorb(y, i)
        phi.append(B.rescale(B.mark("residue", B.add(y, B.apply(y, "frob"))), 1))
    table = [lift_table(B, i // 3, B.mark("looked", look_up(B, ODD767, cell_poly(i // 3), phi[i]))) for i in range(6)]
    sign = [x for i in (6, 7) for x in sign_pair(B, B.mark("looked", look_up(B, ALL384, sign_poly(), B.mul(phi[i], phi[i], 1, "rk"))))]
    hot = onehot(B, sign[3])
    lifted = [lift_sign(B, x) for x in sign]
    B.marks.update(table=table, sign=sign, hot=[hot], lifted=lifted)
    pair = [B.add(table[i], table[3 + i]) for i in range(3)]
    one, two = [B.apply(x, "z2") for x in pair], [B.apply(x, "z4") for x in pair]
    t = [B.add(pair[0], one[0]), B.add(two[0], pair[1]), B.add(one[1], two[1]), B.add(pair[2], one[2]), two[2]]
    m, n, x = mix(B, t[0], t[1]), mix(B, t[2], t[3]), []
    for w, s in enumerate(lifted):
        masked = B.rescale(B.lin(s, [(s, ("rows", 4, HOT_ROWS if w == 3 else [], [], B.gone(s.level, 1)))]), 1)
        x.append(B.mul((B.add if w < 2 else B.sub)(m[w % 2], n[w % 2]), replace(masked, factor=s.factor), 2))
    h = heads(B, t[4], lifted[3])
    sbar = [B.rescale(B.row("sbar", i, 8, 4, "sk"), 1) for i in range(5)]
    last = B.add(x[3], replace(B.raise_(hot), factor=x[3].factor))
    wide = [to_coefficients(B, B.add(a, B.lin(b, [(b, "delta")]))) for a, b in ((x[0], x[1]), (x[2], last))]
    under = [B.rescale(y, 1) for y in wide]
    u = [B.mul(wide[k // 3], sbar[k % 3], 1) for k in range(6)]
    u.append(B.mulsum([(wide[0], sbar[3]), (wide[1], sbar[4])], None, 7, wide[0].factor * sbar[3].factor % P4, 4, "rk_mid", 1))
    return [B.apply(y, "ks1") for y in under] + u + h + [under[1]], under[0].factor, hot.factor * inv(x[3].factor * 343) % P


def front():
    j = lambda l: " ".join(map(str, l))
    return ["eps " + j(map(eps, range(256))), "giant " + j(pow(giant(g), 127, 512) for g in range(16))] + \
           ["along " + j(rotate(a, b) for a in range(256)) for b in range(16)]


def count(q, l, shape, d):
    _, level, s, starts = shape
    cuts = [a for a in starts if a < l] + [l]
    big = max(math.prod(q[a:b]) for a, b in zip(cuts, cuts[1:]))
    return sum(math.prod(q[l - d:l]) * math.prod(q[29:29 + i]) < 2**16 * big for i in range(s))


def lines(q=BASE):
    B = Build(q)
    out, _, _ = block(B)
    kind = lambda m: m if isinstance(m, str) else "map %d %d %d %d" % m
    head = ["primes " + " ".join(map(str, q))] + ["key %s %s %d %d %s" % (n, kind(m), l, s, " ".join(map(str, d))) for n, (m, l, s, d) in SHAPES.items()]
    sp = lambda c: count(q, c.at, SHAPES[c.keys[0]], c.drop) if c.op in ("apply", "mulsum") else count(q, c.at, SHAPES["gol1"], 0) if c.op in ("shift", "mixsum") else 0
    return head + ["derive %s %s %d %d" % x for x in DERIVED] + front() + [text(c, sp(c), False) for c in B.calls] + ["outputs " + " ".join(str(x.wire) for x in out)]


def last_lines():
    """The lists split and heads of last-stage.txt."""
    def run(build):
        out = []
        def put(s): out.append("%d %s" % (len(out), s)); return len(out) - 1
        turn, add, sub = (lambda x, k: put("turn in=%d key=%s" % (x, k))), (lambda x, y: put("add in=%d,%d" % (x, y))), (lambda x, y: put("sub in=%d,%d" % (x, y)))
        def plus(y, ks):
            for t in [turn(y, k) for k in ks]:
                y = add(y, t)
            return y
        sweep = lambda y: plus(plus(plus(y, ["gol1", "gol2", "gol3", "gol4"]), ["gol5"]), ["z2", "z4"])
        folds = build(put, turn, add, sub, plus, sweep)
        return out + folds

    def split(put, turn, add, sub, plus, sweep):
        y = sweep(plus(put("input i=0"), ["rs8"]))
        f = turn(y, "frob")
        T = [plus(add(y, f), ["rs6"])]
        d = sub(y, f)
        T.append(put("power in=%d s=511" % sub(d, turn(d, "rs6"))))
        for i in (1, 2, 3):
            hi, lo = [], []
            for t in T:
                g = turn(t, "rs%d" % (6 - i))
                hi.append(add(t, g))
                lo.append(put("power in=%d s=%d" % (sub(t, g), 512 - 2**i)))
            T = hi + lo
        c = [turn(add(put("root in=%d s=1" % T[j]), put("root in=%d s=4" % T[j + 1])), "ks1") for j in range(0, 16, 2)]
        return ["fold in=%d m=%s" % (c[j // 2], "1,-3,-1,-2" if j % 2 else "-1,-2,1,-3") for j in range(16)]

    def join(put, turn, add, sub, plus, sweep):
        c = [put("dual in=%d w=head%d gain=128" % (put("input i=%d" % k), k)) for k in range(7)]
        def merge(key, s, a, b):
            if b is None:
                return plus(a, [key])
            b = put("power in=%d s=%d" % (b, s))
            return add(add(a, b), turn(sub(a, b), key))
        once = [merge("rs7", 128, c[k], c[k + 4] if k < 3 else None) for k in range(4)]
        twice = [merge("rs0", 64, once[k], once[k + 2]) for k in range(2)]
        y = sweep(merge("rs1", 32, *twice))
        for k in ("frob", "rs6", "rs5", "rs4", "rs3"):
            y = plus(y, [k])
        return ["fold in=%d m=-1,-1,-1,-1" % turn(y, "ks1")]
    return ["list split"] + run(split) + ["list heads"] + run(join)
