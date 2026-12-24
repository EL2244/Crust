"""Appendix G: conditions, proof lengths and round errors of the 17 shapes."""
from math import ceil, comb, log2, sqrt

Q = 2.0 ** 192

# Name, shape string, and e if the shape has a region and a product lane.
SHAPES = [
    ("P", "8,25,1,1,8,1,200,5,12,35,19,3,11,28,19", 0),
    ("A, r=1", "11,52,1,1,8,1,298,6,13,38,19,4,13,24,20", 15),
    ("A, r=2", "12,52,1,1,8,1,550,6,13,43,19,4,13,26,21", 16),
    ("A, r=3", "12,52,1,1,8,1,401,6,13,46,21,5,13,25,20", 16),
    ("A, r=4", "13,52,1,1,8,1,527,6,14,42,21,5,13,26,21", 17),
    ("W, T", "17,106,1,0,0,1,864,7,11,222,17,4,10,88,14,4,10,42,14", 0),
    ("D, T", "14,106,1,0,0,1,640,7,12,62,20,5,12,30,19", 0),
    ("rel, T", "12,52,1,1,8,1,420,6,14,40,20,5,13,25,21", 0),
    ("seal, T", "11,52,1,0,0,1,512,6,14,36,21,4,13,26,19", 0),
    ("P_S", "8,25,1,1,8,1,200,5,12,35,19,3,11,17,18/38,325,3", 0),
    ("P_L", "8,25,1,1,8,1,112,5,12,36,18,4,11,16,13/26,188,3", 0),
    ("Au", "12,52,1,1,8,1,288,6,13,43,20,5,12,16,19/60,475,4", 0),
    ("J", "12,52,1,0,0,1,432,6,11,68,19,5,12,17,19/82,690,4", 0),
    ("W", "17,106,1,0,0,1,704,7,11,198,17,4,10,82,14,4,9,30,12/77,956,5", 0),
    ("D", "13,106,1,0,0,1,512,7,12,59,18,5,11,20,17/83,759,4", 0),
    ("rel, top", "12,52,1,1,8,1,376,6,14,39,21,5,13,15,18/85,629,3", 0),
    ("S", "11,52,1,0,0,1,448,6,14,36,18,4,13,16,14/93,781,4", 0),
]


def lg(x):
    return (x - 1).bit_length()


class Shape:
    def __init__(s, text, e):
        head, _, pin = text.partition("/")
        v = [int(x) for x in head.split(",")]
        s.nb, s.R, s.Ln, s.zk, s.ns, _, s.dim = v[:7]
        s.k, s.d, s.t, s.g = (v[7 + i::4] for i in range(4))
        s.J, s.ng, s.wide, s.e = len(s.k) - 1, s.nb + 2, s.k[0] == 7, e
        s.ex = max(0, e - s.ng)
        s.m = [s.nb + 8 - sum(s.k[:l + 1]) for l in range(s.J + 1)]
        s.n = [t << d for t, d in zip(s.t, s.d)]
        s.D = [(s.dim << (m - s.m[-1])) - 1 for m in s.m]
        s.pinned = bool(pin)
        if pin:
            s.seeds, s.A, s.mm = (int(x) for x in pin.split(","))
            s.w, s.K2 = 3 << s.k[-1], s.dim + (3 << s.mm) - 1
            s.mp = max(s.m[-1], lg(max(s.dim + s.seeds - 1, s.K2)))

    def check(s):
        """The conditions that read only the shape string and e."""
        assert 3 <= s.k[0] <= 7 and max(6, s.k[0] + 1) <= s.nb <= 19
        assert s.Ln in (1, 2) and max(s.k[1:]) <= 5 and s.R + 11 * s.zk < 128
        assert s.R <= 1 << s.k[0]
        assert 2 <= s.dim <= 1 << s.m[-1] and s.ns == 8 * s.zk
        for n, D, g, d, t in zip(s.n, s.D, s.g, s.d, s.t):
            assert D + 3 <= n < 1 << 28 and g <= 28 and 4 <= d <= 24 and 2 <= t <= 1024
        if s.zk:
            assert s.R >= 16 and s.t[0] <= 64 and max(s.g) <= 24 and not s.wide
            assert s.nb + s.Ln + s.k[0] <= 22
            assert s.D[0] >= 255 and (166 >> (8 - s.k[0])) + 1 < s.R
        if s.pinned:
            assert s.J > 0 and s.A >= s.dim + 3 * s.seeds - 2
            assert s.dim % (1 << s.mm) == 0 and s.mm < s.m[-1]
            assert s.mp <= s.m[-1] + 1 and max(s.A, 1 << s.mp) <= s.n[-1]
        if s.e:
            assert 6 <= s.e <= 20 and s.k[0] == 6 and s.R >= 48
            assert 2 * (2 * s.nb + s.Ln + s.k[0]) + s.t[0] <= 121
        if s.wide:
            assert s.nb >= 12 and (s.D[0] + 1) // 2 % 2048 == 0
            assert s.n[0] <= 1 << 19 and 6 <= s.d[0] <= 12 and s.R == 106

    def words(s):
        n = 4 + s.zk * (s.R + 10)
        if s.e:
            n += 15 * s.e + 30 + 24 * (4 + s.ex)
            n += 18 * (s.e - s.ex) + 27 + 6 * s.nb  # Extra in N2, N4 and L1.
        if s.wide:
            n += 6 * (s.nb + 5) + 21 + 2295 + 9 * (s.nb + 4) + 3 * (5 + 2 * s.Ln)
        else:
            n += 189 + 6 * (s.nb + 8) + 6 * s.zk + 3 * (4 + 2 * s.Ln)
        n += 6 * 8 + 3 * s.zk + 192 + 6 * s.k[0] + 6 * s.zk
        for l in range(s.J + 1):
            leaf = 3 << s.k[l] if l else s.R + 11 * s.zk
            n += 1 + s.t[l] * (leaf + 4 * s.d[l])
            if l < s.J:
                to_pin = s.pinned and l + 1 == s.J
                n += 4 + (s.dim + s.seeds - 1 if to_pin else 3) + 6 * s.k[l + 1]
            elif s.pinned:
                n += 3 * (s.dim >> s.mm) + s.K2 + 6 * (lg(s.w) + s.mp)
            else:
                n += 3 * s.dim + 6 * s.m[l]
        return n

    def level(s, l, M):
        """Theorem I's A, L and B at an unpinned level."""
        n, D = s.n[l], s.D[l]
        A = ceil(sqrt(n * D) * (1 + 1 / (2 * M)))
        assert A <= n
        return A, n * (A - D) / (A * A - n * D), 8 / 3 * n * n * (M + 0.5) ** 3 / D

    def best_M(s, l):
        """The least M in 4..1024 that minimizes the worse of queries and folds."""
        def worse(M):
            A, L, B = s.level(l, M)
            return max(2.0 ** -s.g[l] * ((A - 1) / s.n[l]) ** s.t[l], (B + 2 * L) / Q)
        return min(range(4, 1025), key=worse)

    def errors(s):
        """Every kind of round in Theorem I, with its error."""
        lv = [s.level(l, s.best_M(l)) for l in range(s.J + 1 - s.pinned)]
        L = [x[1] for x in lv] + [1, 1]
        glue = (s.Ln + 2) << s.ng
        if s.wide:
            front = {"W0": max(2 ** (3 * (s.nb - 5)) + 2 ** 13, glue), "W1": 2,
                     "W2": 7, "W3": 765, "W4": 3, "W5": 3 * s.Ln + 6}
        elif s.e:
            front = {"rho": 2 ** s.e, "X1": 5, "X2": 16, "X3": 8,
                     "last X3": 8 + ((s.Ln + 2) << max(0, s.ng - s.e)),
                     "N1": 126, "N2": 8, "N4": 3 * s.Ln + 14}
        else:
            front = {"rho": glue, "N1": 126, "N2": 2, "N4": 3 * s.Ln + 5}
        front.update({"L1": 2, "L3": 2 ** 31})
        if s.zk:
            front.update({"N3": 2, "L2": 1})
        err = {name: L[0] * x / Q for name, x in front.items()}
        for l, (A, _, B) in enumerate(lv):
            err[f"fold {l}"] = (B * Q / (Q - 1) + 2 * L[l]) / Q
            err[f"Q({l})"] = 2.0 ** -s.g[l] * (
                ((A - 1) / s.n[l]) ** s.t[l] + (s.t[l] + 1) * L[l + 1] / Q)
            if l + 1 < len(lv):
                err[f"zeta {l}"] = L[l + 1] * (L[l + 1] - 1) / 2 * 2 ** s.m[l] / Q
        if s.pinned:
            n, k, p, t = s.n[-1], s.dim, s.seeds, s.t[-1]
            err["seeds"] = 2.0 ** (p * (log2(s.w) - 64) + log2(comb(n, k + 2 * p - 1))
                                   - log2(comb(s.A - p, k + p - 1)))
            err["pinned zeta"] = (p - 1 + (k >> s.mm)) / (1 - 2.0 ** -64) / Q
            err[f"Q({s.J})"] = 2.0 ** -s.g[-1] * (
                ((max(s.A, s.K2 + p - 1) - 1) / n) ** t + t / Q)
        err["last S"] = 2 / Q
        return err

    def pads(s):
        """For a hiding shape with the lane: the last W-pad and the late G-pads."""
        order = [*range(97, 128), *range(191, 256), *range(63, s.t[0] - 1, -1)]
        count = 4 * s.nb + 2 * s.Ln + 2 * s.k[0] + 39
        assert count <= len(order)
        late = order[count - 1 - 2 * s.k[0]:count]
        last = 97 + (50 + 11 * s.e + 2 * s.ex - 1) // 2
        assert last < 256 and not any(97 <= p <= last for p in late)
        return last, late


shapes = [(name, Shape(text, e)) for name, text, e in SHAPES]
print("shape       bytes    bits  weakest round  M by level")
for name, s in shapes:
    s.check()
    err = s.errors()
    weakest = max(err, key=err.get)
    Ms = [s.best_M(l) for l in range(s.J + 1 - s.pinned)]
    print(f"{name:9} {8 * s.words():7} {-log2(err[weakest]):7.3f}  {weakest:13}  {Ms}")

print("\nBits of the rounds that the lanes add or change, and positions of pads")
for name, s in shapes:
    if s.e:
        err = s.errors()
        rounds = ("rho", "X1", "X2", "X3", "last X3", "N2", "N4", "L1")
        print(name + ": " + ", ".join(f"{r} {-log2(err[r]):.1f}" for r in rounds))
        last, late = s.pads()
        print(f"  last W-pad {last}, late G-pads {late}")

print("\nBits per query at the last level, without grinding")
for name, s in shapes:
    bits = (-log2(s.errors()[f"Q({s.J})"]) - s.g[-1]) / s.t[-1]
    print(f"{name:9} {bits:.2f}")
