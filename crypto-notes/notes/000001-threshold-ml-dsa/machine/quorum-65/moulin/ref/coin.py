"""The coins of a batch (SPEC.md, section 7): noise, masks and cells on G strings of 356 bits. A wire is a vector over the coins."""
import numpy as np
from num import P, I64, mat, mul
F = [712483534798848, 691105809543520, 670369512636739, 650255398329884, 630744798333753, 611819604492168, 593462251975454,
     575655702978190, 558383430906100, 541629405037407, 525378075644419, 509614359561535, 494323626186269, 479491683900317,
     465104766898046, 451149522410191, 437612998310893, 424482631096594, 411746234225608, 399391986807559, 387408422632196,
     375784419527382, 364509189036396, 353572266404967, 342963500868732, 332673046232125, 322691351729934, 313009153163057,
     303617464300223, 294507568537703, 285671010809262, 277099589738856, 268785350028778, 260720575076197, 252897779811232,
     245309703749919, 237949304255618, 230809750002607, 223884414635805, 217166870620721, 210650883277940, 204330404996601,
     198199569621492, 192252687008565]
A = [71378065018238, 142620356097795, 213727131505162, 284698649015561, 355535165913880, 426236938995603, 496804224567744,
     567237278449775, 637536355974553, 707701711989245, 777733600856255, 847632276454141, 917397992178540, 987031000943086,
     1056531555180323]
def table(l, low, n):
    """For each bucket: the number of cut points above all of it, and the cut point inside it (0 if none)."""
    base = [sum(x >= (b + 1) << low for x in l) for b in range(n)]
    cut = [[x - (b << low) for x in l if b << low < x < (b + 1) << low] for b in range(n)]
    assert all(len(c) <= 1 for c in cut)
    return base, [c[0] if c else 0 for c in cut]
FB, FC = table(F, 42, 256)
AB, AC = table(A, 46, 16)
subs = lambda a: [x for x in range(1, a + 1) if x & ~a == 0]
join = lambda a, b: [(x, y) for x in subs(a) for y in subs(b)]
pop = lambda x: bin(x).count('1')
MOB = {n: np.array([[(-1) ** (pop(B) - pop(j)) % P if B & j == j else 0 for B in range(1 << n)] for j in range(1 << n)], dtype=I64) for n in (3, 4, 6, 7, 8)}
add = lambda *a: sum(a) % P

class Mon:
    """Monomials of n bits; steps lists the products by round."""
    def __init__(s, bits, steps, one):
        s.n, s.steps, s.m = len(bits), steps, {0: one}
        s.m.update({1 << k: b for k, b in enumerate(bits)})
    def prods(s, r): return [[(s.m[x], s.m[y])] for x, y in s.steps.get(r, [])]
    def got(s, r, it):
        for x, y in s.steps.get(r, []): s.m[x | y] = next(it)
    def hot(s): return mat(MOB[s.n], np.array([s.m[B] for B in range(1 << s.n)]))
class Less:
    def __init__(s, seg): s.c = seg
    def prods(s):
        c, out = s.c, []
        for j in range(len(c) // 2):
            out.append([(c[2 * j][1], c[2 * j + 1][0])])
            if 2 * j + 2 != len(c): out.append([(c[2 * j][1], c[2 * j + 1][1])])
        return out
    def got(s, it):
        c = s.c
        d = [(add(c[2 * j][0], next(it)), next(it) if 2 * j + 2 != len(c) else None) for j in range(len(c) // 2)]
        s.c = d + c[-1:] if len(c) % 2 else d
def compare(bucket, cuts, digits, w):
    """The relations lt, eq of each digit, top digit first."""
    out, n = [], 1 << w
    for k in reversed(range(len(digits))):
        Wk = mat(np.array([[int((c >> (w * k)) % n == v) for c in cuts] for v in range(n)], dtype=I64), bucket)
        cum = np.concatenate([np.zeros((1, Wk.shape[1]), I64), np.cumsum(digits[k], axis=0)[:-1] % P])
        out += [list(zip(Wk, cum)), list(zip(Wk, digits[k]))]
    return out

S8 = {5: [(2, 1), (8, 4), (32, 16), (128, 64)], 6: join(3, 12) + join(48, 192), 7: join(15, 240)}
S6 = {5: [(2, 1), (8, 4), (32, 16)], 6: join(3, 12), 7: join(15, 48)}
S4 = {5: [(2, 1), (8, 4)], 6: join(3, 12)}
S3 = {5: [(2, 1), (4, 1), (4, 2)], 6: [(3, 4)]}
S7 = {6: join(1, 6) + join(24, 96), 7: join(7, 120)}

class Coins:
    def __init__(s, bits):
        s.b = b = np.ascontiguousarray(bits.T)
        s.G = G = bits.shape[0]
        s.one, s.zero = one, zero = np.ones(G, I64), np.zeros(G, I64)
        s.ub, s.ud = Mon(b[42:50], S8, one), [Mon(b[6 * k:6 * k + 6], S6, one) for k in range(7)]
        s.ab, s.ad, s.r, s.top, s.al, s.rl, s.ul = [], [], [], [], [None] * 2, [None] * 2, [None] * 2
        for d in (0, 1):
            a = b[50 + 153 * d:100 + 153 * d]
            low = list(a[:46]) + [zero, zero]
            s.ab.append(Mon(a[46:], S4, one)); s.ad.append([Mon(low[3 * k:3 * k + 3], S3, one) for k in range(16)])
            s.r.append(b[169 + 153 * d:203 + 153 * d]); s.top.append(Mon(s.r[d][27:], S7, one))
    def single(s, r):
        """The parts of the group with one product, in order, as (products, taker)."""
        mon = lambda m: (m.prods(r), lambda it: m.got(r, it))
        less = lambda l: (l.prods(), l.got)
        out = [mon(s.ub)] + [mon(m) for m in s.ud]
        for d in (0, 1):
            if r >= 9: out.append(less(s.ul[d]))
            out += [mon(s.ab[d])] + [mon(m) for m in s.ad[d]]
            if r >= 8: out.append(less(s.al[d]))
            if r == 5: out.append(([[(s.r[d][2 * k + 1], s.r[d][2 * k])] for k in range(17)], lambda it, d=d: s.digits(d, [next(it) for _ in range(17)])))
            else: out += [less(s.rl[d]), mon(s.top[d])]
        return out
    def digits(s, d, pi):
        b, seg = s.r[d], []
        for k in reversed(range(17)):
            v = (P >> (2 * k)) & 3
            fn = lambda g: (g[0] + (g[1] - g[0]) * b[2 * k] + (g[2] - g[0]) * b[2 * k + 1] + (g[0] - g[1] - g[2] + g[3]) * pi[k]) % P
            seg.append((fn([int(x < v) for x in range(4)]), fn([int(x == v) for x in range(4)])))
        s.rl[d] = Less(seg)
        s.top[d].m.update({6: pi[14], 24: pi[15], 96: pi[16]})
    def many(s, r):
        if r == 7: return [p for d in (0, 1) for p in compare(s.ab[d].hot(), AC, [m.hot() for m in s.ad[d]], 3)]
        if r == 8:
            s.oh, h = s.ub.hot(), [m.hot() for m in s.ud]
            return compare(s.oh, FC, h, 6) + compare(s.oh, FC[::-1], [x[::-1] for x in h], 6)
        return []
    @staticmethod
    def flat(rels, lin=None):
        x = np.array([[p[0] for p in l] for l in rels]).transpose(2, 0, 1)
        y = np.array([[p[1] for p in l] for l in rels]).transpose(2, 0, 1)
        return x.reshape(-1), y.reshape(-1), x.shape[2], np.zeros(x.shape[0] * x.shape[1], I64) if lin is None else np.array(lin).T.reshape(-1)
    def relations(s, r):
        if r == 11: return s.last()
        s.m, s.s = s.many(r), s.single(r)
        return ([s.flat(s.m)] if s.m else []) + [s.flat([p for l, _ in s.s for p in l])]
    def got(s, r, v):
        n = len(s.m)
        a, it = v[:n * s.G].reshape(s.G, n).T, iter(v[n * s.G:].reshape(s.G, -1).T)
        for _, take in s.s: take(it)
        seg = [(a[2 * k], a[2 * k + 1]) for k in range(n // 2)]
        if r == 7: s.al = [Less(seg[:16]), Less(seg[16:])]
        if r == 8: s.ul = [Less(seg[:7]), Less(seg[7:])]
    def last(s):
        bits = np.array([s.rl[d].c[0][0] for d in (0, 1)]).T.reshape(-1)
        rels, lin, z = [], [], (s.zero, s.zero)
        number = lambda b: mat(np.array([1 << k for k in range(len(b))]), b)[0]
        for d in (0, 1):
            base = FB[::-1] if d else FB
            live, u, a, ah = mat(np.array([int(x > 0) for x in base]), s.oh)[0], s.ul[d].c, s.al[d].c, s.ab[d].hot()
            v = s.b[100 + 153 * d:169 + 153 * d]
            rels.append([(mul(u[0][1], 1 << 27), u[1][0]), (mul(a[0][1], P - (1 << 23)), a[1][0])])
            lin.append(add(mul(add(mat(np.array(base), s.oh)[0], u[0][0], P - 1), 1 << 27), mul((15 - mat(np.array(AB), ah)[0] - a[0][0]) % P, 1 << 23),
                           number(v[:23]), number(v[23:46]), number(v[46:]), number(s.r[d])))
            for cell in s.top[d].hot()[:122]: rels.append([(live, cell), z]); lin.append(s.zero)
        return [(np.zeros(0, I64), np.zeros(0, I64), 1, bits), s.flat(rels, lin)]
