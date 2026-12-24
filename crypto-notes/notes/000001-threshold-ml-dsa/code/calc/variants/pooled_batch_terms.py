"""The batch proof of the pooled pick: errors by round, ranges, completeness, the time of the reduction, and the table of specs/glaze-pooled-proof.md.
Run: python3 pooled_batch_terms.py   (under a minute). Each part has a control that must fail."""
import random
from fractions import Fraction as Fr
from math import comb, isqrt

from mpmath import ceil, cos, erfc, exp, findroot, floor, log, loggamma, mp, mpf, nint, pi, sinh, sqrt

mp.dps = 70
P = 524243 * 2**53 + 1
SHAPES = ((16, 15), (17, 15), (18, 15))
checks = []
lg = lambda x: float(log(mpf(x), 2))
up = lambda x: float(ceil(10 * log(mpf(x), 2)) / 10)      # log2, rounded up to a tenth
tail = lambda z: erfc(mpf(z) / sqrt(2)) / 2


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


class Code:
    """Words on n = 2^(bits + rate) points, degree at most D = 2^bits - 1, agreement A."""

    def __init__(c, bits, rate, A=None, dim=None):
        c.bits, c.rate, c.n = bits, rate, 2 ** (bits + rate)
        c.dim = dim or 2**bits
        c.D, c.built = c.dim - 1, A is None and dim is None
        c.A = A or isqrt(-(-65**2 * c.n * 2**bits // 64**2) - 1) + 1      # the least integer at or over (65/64) sqrt(rate) n
        c.L = c.n * (c.A - c.D) // (c.A**2 - c.n * c.D)

    def line(c, source):
        """The count of bad challenges on a line of two words."""
        n, A = mpf(c.n), mpf(c.A)
        if source == "L":      # mca_cor2_nat in lean/Aggregate/Inner/Proof/ListBound/Fold.lean, for words of any width
            return n**2 * (2 * max(c.order(), 32 * c.built) + 1) ** 3 / (3 * c.D)
        if 2 * c.A > c.n + c.D + 1:
            return n      # unique decoding
        if source == "B":      # Bordage et al., section 2.5: degree below k, rho = k / n, agreement (1 + 1/2m) sqrt(rho), m >= 3
            rho = c.dim / n
            m = max(3, int(ceil(1 / (2 * (A / sqrt(n * c.dim) - 1)) - mpf(10) ** -40)))
            return (m + mpf(1) / 2) ** 7 * n**2 / (3 * rho**1.5)
        if source == "K":      # 1.01 times the count of Ben-Sasson et al. 2020, section 5.2, which covers its three degrees as exact integers
            return mpf(101) / 100 * c.line("B")
        rho = c.D / n      # Ben-Sasson et al., Theorem 4.6: dimension k + 1, rho = k / n
        gamma = 1 - A / n
        m = max(3, int(ceil(sqrt(rho) / (1 - sqrt(rho) - gamma))))
        h = m + mpf(1) / 2
        return (2 * h**5 + 3 * h * gamma * rho) / (3 * rho**1.5) * n + h / sqrt(rho)

    def order(c):
        """The least m >= 3 that meets the premises of the count in Lean."""
        assert c.D >= 7 and 2 * c.D <= c.n and c.A <= c.n
        return next(m for m in range(3, 999) if (2 * m + 1) ** 2 * c.n * c.D <= (2 * m * c.A) ** 2)

    def degrees(c, m=None, X=None):
        """Multiplicity, weighted degree, degree in Y, degree in Y and Z, the count (2 Y^3 X + 1) Z, and whether each inequality of the proof holds."""
        m = m or max(3, int(ceil(1 / (2 * (c.A / sqrt(mpf(c.n) * c.dim) - 1)) - mpf(10) ** -40)))
        X = X or -(-(isqrt((2 * m + 1) ** 2 * c.n * c.dim - 1) + 1) // 2)
        k, Y = c.D, (X - 1) // c.D
        Z = sum(j * (X - j * k) for j in range(Y + 1))
        good = sum(X - j * k for j in range(Y + 1)) > c.n * m * (m + 1) // 2 and X <= m * c.A and (2 * X - 1) * (c.A - k - 1) > (2 * k + 1) * (c.n - k - 1) and Y < P and Y * Y * X * Z > c.n
        return m, X, Y, Z, (2 * Y**3 * X + 1) * Z, good

    def least(c, m):
        """The least weighted degree at which the system of multiplicity m has a solution."""
        a, b = 1, (m + 1) * isqrt(c.n * c.dim)
        while a < b:
            x = (a + b) // 2
            a, b = (a, x) if sum(x - j * c.D for j in range((x - 1) // c.D + 1)) > c.n * m * (m + 1) // 2 else (x + 1, b)
        return a

    def sharp(c): return next(c.degrees(m, c.least(m)) for m in range(1, 99) if c.degrees(m, c.least(m))[5])

    def miss(c, t, work): return (mpf(c.A - 1) / c.n) ** t / 2**work
    def positions(c, level, work): return next(t for t in range(1, 999) if c.miss(t, work) <= mpf(2) ** -level)


class System:
    """A shape with its codes, counts of positions, degree of the field of challenges and bytes of a digest."""

    def __init__(s, m, l, first=None, levels=None, t=None, degree=4, digest=48, level=192, work=(20, 18, 18)):
        s.m, s.l, s.degree, s.digest, s.work = m, l, degree, digest, work
        s.codes = [first or Code(l, 4)] + (levels or [Code(l - 3, 5), Code(9, 6)])
        s.folds = (3, l - 12)
        s.t = t or [c.positions(level, w) for c, w in zip(s.codes, work)]
        s.parts, s.counts = 2 ** (m - l), 2 ** (18 - m)
        s.width, s.products = 12 + s.counts, 2 * 19 + 2 + 17
        s.messages = 19 * 18 + 4 * 19 + 1 + 8 * 3 + 5 + 10 * m + s.width + 1
        s.pads = s.messages + 4 * s.products + 1 + s.t[0]
        s.conditions = 2 * s.products + 19 + 1 + 1 + 1 + s.products + 1
        blocks = s.parts * (2**l - 256) // 256
        s.nonces = blocks - -(-blocks // 257)

    def rounds(s, source, union=True):
        """The error of each kind of draw, in the order of the argument. With union, each pair of words pays for its line."""
        E, (c0, c1, c2), m = mpf(P) ** s.degree, s.codes, s.m
        many = (lambda k: k) if union else (lambda k: 1 / (1 - 1 / E))
        pairs = (lambda k: 1) if source == "L" else many
        short = Code(c0.bits, c0.rate, c0.A, s.pads)
        best = min((Code(c0.bits, c0.rate, c0.A, k) for k in [s.pads, c0.dim] + [c0.A**2 * 4 * j * j // ((2 * j + 1) ** 2 * c0.n) for j in (3, 4)] + [c0.A**2 * j * j // ((j + 1) ** 2 * c0.n) for j in (3, 4)]
                    if s.pads <= k <= c0.dim), key=lambda c: c.line(source))
        out = [("z_1", comb(c0.L, 2) * (2 * 2**m - 1) / E), ("z_2", comb(c0.L, 2) * ((10 + s.counts) * 2**m - 1) / E),
               ("alpha, beta", c0.L * 3 * (9 * 2**m + 2**18) / E), ("layers", c0.L * 2 / E), ("roots, draw", c0.L * m / E), ("roots, rounds", c0.L * 3 / E),
               ("rows, draw", c0.L * 128 / E), ("rows, top round", (c0.L * 10 + pairs(s.width * s.parts // 2) * c0.line(source)) / E), ("rows, low rounds", (c0.L * 10 + 1) / E),
               ("gamma", (c0.L + many(s.width) * c0.line(source)) / E), ("eta", c0.L / E), ("sigma", c0.L * (s.conditions - 1) / E),
               ("e", (c0.L + (short if union else best).line(source)) / E)]
        for i, (c, bits) in enumerate(((c1, s.l), (c2, s.l - 3))):
            out += [("z of level %d" % (i + 1), comb(c.L, 2) * (2**bits - 1) / E), ("positions %d" % (i + 1), s.codes[i].miss(s.t[i], s.work[i])),
                    ("xi %d" % (i + 1), c.L * (s.t[i] + 1) / E), ("fold %d" % (i + 1), (2 * c.L + pairs(2 ** (s.folds[i] - 1)) * c.line(source)) / E)]
        return out + [("positions 3", c2.miss(s.t[2], s.work[2]))]

    def size(s):
        """Bytes of the longest proof, by the count of pooled_pick_batch.py."""
        e, d, c0, t = 9 * s.degree, s.digest, s.codes[0], s.t[0]
        total = 2 * (d + e) + e * (s.messages + 3 * s.products + 2 + s.pads) + 4
        total += t * 9 * ((10 + s.counts) * s.parts + 3 * s.degree) + d * most_nodes(c0.bits + c0.rate, t)
        total += t * 9 * 2 * s.parts + d * most_nodes(c0.bits + c0.rate, t)
        for i, c in enumerate(s.codes[1:]):
            fold = s.folds[i]
            total += d + e + 2 * e * fold + 4 + s.t[i + 1] * e * 2**fold + d * most_nodes(c.bits + c.rate, s.t[i + 1])
        return total + e * 512


def most_nodes(depth, t):
    """At most 2 + (nodes on the paths at depths 1 to depth - 1) - leaves. A leaf outweighs the node that it can save, so t leaves give the most bytes."""
    return 2 + sum(min(2**k, t) for k in range(1, depth)) - t


print("1. Lists and errors for one call, log2, rounded up")
built = [System(m, l, t=[87, 71, 59]) for m, l in SHAPES]
for c, name in zip(built[0].codes, ("trees 1 and 2", "level 1", "level 2")):
    print("  %s: n 2^%d, degree %d, agreement %d, list %d, bad challenges on a line 2^%.1f (Bordage et al.), 2^%.1f (Theorem 4.6)" % (name, c.bits + c.rate, c.D, c.A, c.L, up(c.line("B")), up(c.line("T"))))
print("  pads %s; conditions %d; nonces %s" % ([s.pads for s in built], built[0].conditions, [s.nonces for s in built]))
table = [s.rounds(src, u) for src, u in (("B", True), ("T", True), ("B", False), ("T", False)) for s in built]
print("  draw: Bordage et al. at m = 16, 17, 18 | Theorem 4.6 | the same two at m = 18 with no union over pairs and the best degree for pi")
for i, (name, _) in enumerate(table[0]):
    print("  %s: %s | %s | %.1f, %.1f" % (name, ", ".join("%.1f" % up(t[i][1]) for t in table[:3]), ", ".join("%.1f" % up(t[i][1]) for t in table[3:6]), up(table[8][i][1]), up(table[11][i][1])))
top = max(x for t in table for _, x in t)
print("  largest 2^%.3f; sum of all kinds at m = 18: 2^%.3f" % (lg(top), lg(sum(x for _, x in table[2]))))
check("each draw errs with chance under 2^-192, and the counts of positions are the least", top < mpf(2) ** -192 and all(System(m, l).t == [87, 71, 59] for m, l in SHAPES))
check("control: degree 3 fails, and one position fewer fails at each tree", max(x for _, x in System(18, 15, degree=3).rounds("B")) > mpf(2) ** -192
      and all(c.miss(t - 1, w) > mpf(2) ** -192 for c, t, w in zip(built[2].codes, built[2].t, built[2].work)))
check("the constant of Bordage et al. lies over that of Theorem 4.6 on each code", all(c.line("B") > c.line("T") for c in built[0].codes + [Code(15, 4, None, s.pads) for s in built]))
E = mpf(P) ** 4
codes = built[0].codes + [Code(15, 4, None, s.pads) for s in built]
print("  section 5.2 of ePrint 2020/654 in integers: multiplicity, X, Y, Z, log2 of the count, and its ratio to (m + 1/2)^7 n^2 / 3 rho^1.5")
for c in codes:
    m, X, Y, Z, B, good = c.degrees()
    b = c.sharp()
    print("  dimension %d: %d, %d, %d, %d, %.2f, %.7f; at the least multiplicity that serves, %d: 2^%.1f" % (c.dim, m, X, Y, Z, lg(B), B / c.line("B"), b[0], up(b[4])))
check("each inequality of that proof holds, and our count in integers lies under 1.01 times that closed form; control, it lies over 1.00 times the form on the first and third codes",
      all(c.degrees()[5] and c.degrees()[4] < c.line("K") for c in codes) and all(codes[i].degrees()[4] > codes[i].line("B") for i in (0, 2)))
print("  the count in Lean: least m %s; log2 at m = 32, and 3 for pi: %s" % ([c.order() for c in codes], ", ".join("%.1f" % up(c.line("L")) for c in codes)))
check("its premises hold at m = 32 on the three codes and at m = 3 for pi; control, not at m = 31 on the first", max(c.order() for c in codes[:3]) == 32 and [c.order() for c in codes[3:]] == [3] * 3 and 63**2 * codes[0].n * codes[0].D > (62 * codes[0].A) ** 2)
k = [dict(s.rounds("K")) for s in built]
worst_of = lambda *names: up(max(x[n] for x in k for n in names))
print("  rows 6, 7, 10 and 14 at 1.01 times the count of 2020: %.1f, %.1f, %.1f, %.1f" % (worst_of("rows, top round"), worst_of("gamma"), worst_of("e"), worst_of("fold 1", "fold 2")))
k = [dict(s.rounds("L")) for s in built]
print("  errors by draw, on the count in Lean: " + ", ".join("%d %.1f" % (i + 1, worst_of(*n)) for i, n in enumerate((("alpha, beta",), ("layers",), ("roots, draw",), ("roots, rounds",), ("rows, draw",), ("rows, top round",), ("gamma",), ("eta",), ("sigma",), ("e",),
      ("z of level 1", "z of level 2"), ("positions 1", "positions 2"), ("xi 1", "xi 2"), ("fold 1", "fold 2"), ("positions 3",)))) + "; pair at degree c 2^m %.1f" % up(max(comb(97, 2) * s.width * 2**s.m / E for s in built)))
zk = {"a call meets a leaf that is not open (4, 8, 16 values)": [2**19 / mpf(P) ** (2 * s.parts) for s in built], "z in the domain or zero": [(2**19 + 1) / E],
      "seeds, 3h at h = 9, 10, 11": [3 * h * mpf(2) ** -256 for h in (9, 10, 11)], "87 positions on open leaves, with work": [(mpf(87) / 2**19) ** 87, (mpf(87) / 2**19) ** 87 / 2**20],
      "link": [(2 / mpf(P)) ** 4], "z in a subfield": [mpf(P) ** -2]}
for k, v in zk.items():
    print("  %s: %s" % (k, ", ".join("%.1f" % up(x) for x in v)))
check("seeds lie under 2^-251 up to h = 10; control, not at h = 11", 30 * mpf(2) ** -256 < mpf(2) ** -251 < 33 * mpf(2) ** -256)
check("256 random entries cover 87 positions, 4 conjugates and one more leaf; x^4 - 3 is irreducible, since 3 is no square and 4 divides P - 1", 87 + 4 + 1 <= 256 and pow(3, (P - 1) // 2, P) == P - 1 and P % 4 == 1)
check("with all terms of one call summed, Q_h 2^-192 still holds for soundness at the leading draw, and hiding adds under 2^-267.9 beside the seeds", top + comb(97, 2) * 11 * 2**18 / E < mpf(2) ** -192 and zk["z in the domain or zero"][0] + 2**19 / E < mpf(2) ** -267.9)

print("2. Ranges over the integers")
LIMB, LAST, ODD = 2**15 - 1, 188163, 524243


def weights(end, upward=True):
    count = max(2, -(-(end - 1).bit_length() // 15))
    left = end - 2 ** (15 * (count - 1))
    return [2 ** (15 * k) for k in range(count - 1)] + [-(-left // LIMB) if upward else left // LIMB]


most = lambda w: LIMB * sum(w)
gapless = lambda w: 1 <= w[-1] <= 2 ** (15 * (len(w) - 1))
least = lambda M: isqrt(81 * M * 2**29 // 100) + 1
sizes = lambda M: isqrt(25 * M * 2**29)
high = lambda M: -(-(2**29 + sizes(M) // 2 + 2**21) // 2**14)
low_cap, top_cap, spread = (lambda M: -(-3 * M * 2**16 // 100)), (lambda M: 54 * M * 2**16 // 10), (lambda M: 4 * M * M // 25)
at_root = lambda M: weights(top_cap(M) - low_cap(M) + 1, False)
cell = (P - 1) >> 16
kinds = (("point", cell // 2), ("step", cell // 16), ("guard", (P - 1) >> 7), ("fraction", ODD), ("exact test", ODD), ("coarse test", cell << 4))
fixed = (("kappa", 2**30), ("error", 2**26), ("Gamma", 2**18), ("slack", 2**30), ("mu", P)) + kinds
for name, end in fixed:
    w = weights(end)
    print("  %s: end 2^%.2f, %d limbs, last weight %d, passes end - 1 by %d, a share %.1e" % (name, lg(end), len(w), w[-1], most(w) - end + 1, (most(w) - end + 1) / end))
MEANS, ROWS = range(4096, 52001), (4096, 5570, 11421, 11842, 13428, 19732, 20347, 39974, 51464, 52000)
check("all limbs leave no gap, also the slack at a root for each mean, which ends under its cap", all(gapless(weights(e)) for _, e in fixed) and all(gapless(at_root(M)) and top_cap(M) - low_cap(M) - 2**15 < most(at_root(M)) <= top_cap(M) - low_cap(M) for M in MEANS))
check("control: a last weight one over 2^15 on two limbs leaves a gap", not gapless([1, 2**15 + 1]))
check("low inputs pass their ends by under 10^-4; control, Gamma's range does not", all(Fr(most(weights(e)) - e + 1, e) < Fr(1, 10**4) for _, e in kinds) and Fr(most(weights(2**18)) - 2**18 + 1, 2**18) > Fr(1, 10**4))
eps, gam = most(weights(2**26)) - 2**25, most(weights(2**18)) - 2**17
sides = lambda M, g: {"kappa g": (least(M) + 2**30 - 1 + 254 * 2**29) * LAST, "right side of R4": 2**41 + 2**14 * high(M), "kappa^2": (least(M) + 2**30 - 1) ** 2 + 254 * 2**58,
                      "right side of R5": 2**29 * max(g, M) + eps, "R6": 254 * g * g + 2**30, "R7": 2**16 * M + 127 * 2**17 * g, "right side of R7": top_cap(M), "counts": 9 * 2**18}
print("  largest sizes at mean 52,000: " + ", ".join("%s 2^%.1f" % (k, up(v)) for k, v in sides(52000, gam).items()))
check("each side of R4 to R7 lies under P / 2, and each count under P; control, a range of 2^33 for Gamma wraps", max(sides(52000, gam).values()) < P // 2 < max(sides(52000, 2**33).values()))
c, s, C, S0, cosines = 1 << 120, 0, 1329127907361475680826626763934244751, 16311672240725359659488398689095291, []
times = lambda a, b: (1 if (a < 0) == (b < 0) else -1) * ((abs(a) * abs(b) + (1 << 119)) >> 120)
for _ in range(512):
    cosines.append((c + (1 << 102)) >> 103)
    c, s = times(c, C) - times(s, S0), times(s, C) + times(c, S0)
off = max(abs(cosines[j] - 2**17 * cos(pi * j / 256)) for j in range(512))
rounded = off * sqrt(127 * mpf(2) / 25) / 2**16      # the sum of 127 sizes is at most sqrt(127 spread / 2)
print("  cosines err by %.5f, which moves Gamma at a root by %.2e of the mean" % (off, rounded))
check("the cosines are the nearest integers, and the move lies under 3 10^-5", off <= 0.5 and rounded < 3e-5)
delta = mpf(25987052716151763) * 64 * log(2) / P * 4096      # delta in steps of 2^-12
slack = lambda M: mpf(high(M)) / 2**16 - 5 * sqrt(M / mpf(8)) * delta / 4096 / 8
norm1 = lambda M: (least(M) + sqrt(254 * (2**29 * M + eps - least(M) ** 2))) / sqrt(mpf(2**29) * M)
worst = max(slack(M) for M in MEANS[::7])
print("  delta 2^12 - 1 = 2^%.1f; H / 2^16 less 5 sqrt(m) / 8 is at most %.6f; error of kappa^2 %.6f 2^-31; sum of sizes of kappa at most %.4f sqrt(m)" % (lg(abs(delta - 1)), worst, eps * delta**2 / 2**25, max(norm1(M) for M in ROWS)))
check("slack under 0.502 for each mean (by H <= x + 1); error under 1.001 2^-31; kappa_0 over 0.9 sqrt(m); sizes under 7.9 sqrt(m)",
      mpf(1) / 2 + mpf(2) ** -9 + mpf(2) ** -16 + mpf(2) ** -40 < 0.502 and worst < 0.502 and eps * delta**2 / 2**25 < 1.001 and all(100 * least(M) ** 2 > 81 * M * 2**29 for M in MEANS) and norm1(4096) < 7.9)
check("control: with kappa_0 over 0.8 sqrt(m) the sizes could pass 7.9 sqrt(m)", 0.8 + sqrt(254 * 0.36) > 7.9)
print("  mean: H, slack in steps; spectrum of kappa^2 over its mean, less 1: least, largest, root mean square; rows of the table")
for M in ROWS + (10640,):
    e, e0 = 255 * mpf(eps) / 2**29 / M, mpf(eps) / 2**29 / M
    g = ((0.03 - rounded - e) / (1 + e0) - 1, (5.4 + rounded + e) / (1 - e0) - 1, (0.4 + sqrt(254) * e0) / (1 - e0))
    print("  %d: %d, %.4f; %.5f, %.5f, %.5f; %d" % (M, high(M), high(M) / 2**16, *g, LAST + 1 + 2**15 + 2**12 + high(M)))
    if M in (10640, 5570):
        check("the caps -0.972, 4.402 and 0.4002 hold from 1,330 delta^2 on" if M > 6000 else "control: they do not hold at 5,570", (g[0] > -0.972 and g[1] < 4.402 and g[2] < 0.4002) == (M > 6000))
check("the table fits 260,096 places", LAST + 1 + 2**15 + 2**12 + high(52000) <= 8 * (2**15 - 256))
D = int(floor(3 * mpf(P) * 2**124 / 58966440806378323534486035691038621100) + 1) >> 1
step, unit = ((D + 2**44) >> 45) << 15, mpf(D) / 2**30
room = max((2**41 + abs(step - u) * LAST) / u for u in (unit, 1.5 * mpf(25987052716151763) / 2**14))
print("  dither: deviation 2^%.3f residues, step %d, room %.4f steps, from the shell %.4f; largest size 2^%.1f" % (lg(D) - 16, step, room, room + 0.5, up(step * LAST + 2**41)))
check("room under 0.93, and under 1.43 from the shell; control, a step of 2^41 leaves 1.5", room < 0.93 and room + 0.5 < 1.43 and 2**41 <= step and step // 2 + 2**32 < 2**41 and 2**41 / 2**41 + 0.5 > 1.43)
cut = findroot(lambda z: log(tail(z)) + 100 * log(2), 11.5)
lo = lambda a: int(floor(2**44 * tail((a + mpf(1) / 2) / 2**14)))
print("  cut at %.6f, times 2^14 %.3f; widest gaps 2^%.2f (a = 0), 2^%.2f (a = 1)" % (cut, cut * 2**14, lg(2**43 - 1 - lo(0)), lg(lo(0) - lo(1))))
check("the last row is the cell of the cut; control, neither neighbour is", LAST - 0.5 <= cut * 2**14 < LAST + 0.5)
check("gaps fit two limbs", max(2**43 - 1 - lo(0), lo(0) - lo(1)) + 1 < 2**30)
side = lambda n, lows: 128 * 2 + 128 * 2 + 127 * 2 + 2 + 128 * 3 + 4 * 5 + n + lows * 5
check("the side column holds ten low inputs of five limbs for each nonce", all(side(s.nonces, 10 * s.nonces) <= s.parts * (2**15 - 256) for s in built))

print("3. An honest proof")
length = sqrt(255) * (mpf(1) / 2 + mpf(2) ** -14 + mpf(2) ** -60)
box = (1 - mpf(2) ** -99) ** -256
miss4 = lambda M, extra: 512 * tail((2**14 * (high(M) - extra) - 1 - 2**29 - mpf(sizes(M)) / 2 - 2**8) / (length * 2**14)) * box
miss12 = lambda M: 512 * tail(mpf(2047) / sqrt(M / mpf(8))) * box
worst4 = 512 * tail((2**21 - 2 - 2**8) / (length * 2**14)) * box
print("  per nonce and party: rounding of kappa 2^%.1f at most (%s on the rows), latent past 12 bits 2^%.1f" % (up(worst4), ", ".join("%.1f" % up(miss4(M, 0)) for M in ROWS[1:-1]), up(miss12(52000))))
rest = unit / 2 + abs(step - unit) * (LAST + 1) + 2**14 + 1
check("a dither fits for certain", rest + 2**15 <= 2**41)
alone = 172 / E + (1 - mpf(2) ** -20) ** (2**32 - 16) + 2 * (1 - mpf(2) ** -18) ** (2**32 - 16)
print("  per proof: 171 divisions and the end point 2^%.1f, no counter 2^%.0f" % (up(172 / E), lg((1 - mpf(2) ** -20) ** (2**32 - 16))))
check("all lie under 2^-180 per nonce; control, with 16 less in H they do not", worst4 + miss12(52000) + alone < mpf(2) ** -180 < miss4(52000, 16))
print("  longest proofs: %s bytes" % [s.size() for s in built])
check("the longest proof lies under 2^19 bytes; control, with 189 positions it does not", max(s.size() for s in built) < 2**19 < System(18, 15, t=[189, 71, 59]).size())
w = mpf(2) ** 31 / D      # the width of a coset cell in deviations
ratio = max(sinh((cut + w) * w / 2) / ((cut + w) * w / 2) / exp(-(w / 2**15) ** 2 / 8) - 1, 1 - exp(-w**2 / 8) / (1 + ((cut + w) * w / 2**15) ** 2))
half = 2**14 * 64 * log(2) / P
print("  a dither on a coset: cell 2^%.2f deviations; mass within 1 + 2^%.1f of the rounded normal value up to the cut, so e^(2^%.1f) over 9 2^68 draws; mean of e^dither times 1 + 2^%.1f" % (lg(w), up(ratio), up(ratio * 9 * 2**68), up(sinh(half) / half - 1)))
check("the factor is under 1 + 2^-77; control, a coset of 2^30 passes 2^-50", ratio < mpf(2) ** -77 and (cut * w * 2**15) ** 2 / 24 > mpf(2) ** -50)

print("4. The time of the reduction")
unknowns = lambda D, B, M: sum(M - D * j for j in range(B + 1) if M > D * j)
conditions = lambda n, m: n * m * (m + 1) // 2


def serve(c, m):
    """The least degree B in Y that serves at multiplicity m and weighted degree under m A, or None."""
    M = m * c.A
    return next((B for B in range(1, (M - 1) // c.D + 1) if unknowns(c.D, B, M) > conditions(c.n, m)), None)


def products(c, m, B):
    """The count of Aggregate.Iop.Decoder.products: interpolation, search (2^13 for roots modulo P, an estimate), values and join."""
    M = m * c.A
    return 4 * (B + 1) * unknowns(c.D, B, M) * conditions(c.n, m) + (c.D + 1) * B * (B + 1) ** 2 * (M + 2**13) + B * c.n * (c.D + 1) + c.L * B * c.n


def decoder(c):
    m0 = next(m for m in range(1, 99) if serve(c, m))
    m, B = min(((m, serve(c, m)) for m in range(m0, m0 + 9) if serve(c, m)), key=lambda x: products(c, *x))
    C = conditions(c.n, m)
    return {"least": m0, "m": m, "B": B, "C": C, "plain": products(c, m, B), "gauss": C**3 // 3 + C * C, "fast": (B + 1) ** 1.81 * C, "logs": (B + 1) ** 1.81 * C * lg(C) ** 3}


c0 = built[2].codes[0]
d0 = decoder(c0)
print("  agreement %d: least multiplicity %d; cheapest %d, degree %d in Y, 2^%.2f conditions" % (c0.A, d0["least"], d0["m"], d0["B"], lg(d0["C"])))
print("  one column: Koetter 2^%.1f products, elimination 2^%.1f, fast interpolation 2^%.1f before and 2^%.1f with three logarithms (constant 1)" % tuple(up(d0[k]) for k in ("plain", "gauss", "fast", "logs")))
print("  tree 1 column by column, Koetter: %s; elimination at m = 18: 2^%.1f" % (", ".join("2^%.1f" % up(2 * s.parts * d0["plain"]) for s in built), up(16 * d0["gauss"])))
m32, X32, Y32 = c0.degrees()[:3]
C32 = conditions(c0.n, m32)
print("  at multiplicity 32 (Lemma 5.3 of ePrint 2020/654): 2^%.2f conditions, degree %d, elimination 2^%.1f, Koetter 2^%.1f, search 2^%.1f; 256 columns by elimination 2^%.1f, times 2^-68.85 2^%.1f" % (
    lg(C32), Y32, up(C32**3 // 3 + C32**2), up(products(c0, m32, Y32)), up((c0.D + 1) * Y32 * (Y32 + 1) ** 2 * (X32 + 2**13)), up(256 * (C32**3 // 3 + C32**2 + products(c0, m32, Y32))), up(256 * (C32**3 // 3 + C32**2 + products(c0, m32, Y32)) * mpf(2) ** -68.85)))
check("3 generates the group of F_P, whose order is 2^53 times the prime 524,243, so roots need no coin", pow(3, (P - 1) // 2, P) != 1 and pow(3, 2**53, P) != 1 and all(ODD % i for i in range(2, 725)))
check("the counts serve; control, no degree serves one multiplicity under the least", d0["m"] * c0.A >= 1 and unknowns(c0.D, d0["B"], d0["m"] * c0.A) > d0["C"] and serve(c0, d0["least"] - 1) is None)
check("control: 2^50 a tree on two trees of 16 cheaters gives an estimate of 2^113 to 2^123", round(lg(2**50 * 32 * 2**68 / 1012)) == 113 and lg(2**50 * 32 * 2**68) == 123)
print("  on the first trees of 16 cheaters in 2^64 pools of the least shape: Koetter 2^%.1f" % up(64 * d0["plain"] * 2**64))
full, least = built[2].nonces, 32 * built[0].parts
columns = lambda n: n // full * 32 * built[2].parts + next(32 * s.parts * bool(n % full) for s in built if n % full <= s.nonces)      # full parts in turn, then the least shape that holds the rest
mix, size = max((least + (columns(n) - least) * mpf(16) / n, n) for n in range(16, 16 * full))      # a linear program in the shares of the sizes: a best mix has two sizes, and the smaller one counts as empty
print("  on the worst mix of sizes within 2^64 pools and 2^68 nonces, pools of %d nonces beside pools of the least shape: %.2f columns a pool, Koetter 2^%.2f, under 2^%.1f" % (size, mix, lg(mix * d0["plain"] * 2**64), up(mix * d0["plain"] * 2**64)))
print("  on every first tree of 16 cheaters in 2^68 / 1,012 pools: Koetter 2^%.1f, fast 2^%.1f to 2^%.1f" % (up(256 * d0["plain"] * 2**68 / 1012), up(16 * d0["fast"] * 2**68 / 1012), up(16 * d0["logs"] * 2**68 / 1012)))
Qa = mpf(2) ** 68
print("  mixture, at Z - 1 a half tenth over the printed value: row, c; log2(Z~ - 1), added loss in bits, heavy draws in the mean, cut; log2 of tries, mean steps, steps at the cut, decoding at the cut, calls in the mean and at the cut")
lack = (("65; 7 of 10", 7, 16, -70.9), ("65; 17 of 17", 17, 32, -69.9), ("65; 13 of 19", 13, 64, -68.9), ("87; 17 of 25", 17, 32, -70.3), ("87; fours", 17, 32, -69.7), ("87; triples", 17, 32, -69.7), ("87; two blocks", 17, 64, -70.5))
seen = []
for c in (7, 3):
    for name, T, K, z in lack:
        z1 = mpf(2) ** (z + 0.05)
        zt = z1 / (1 - exp(-c))
        mu, N = Qa * zt / (1 + zt), ceil(c * 2**10 / z1)
        j = next(j for j in range(999) if (j + 1) * log(mu) - loggamma(j + 2) < -200 * log(2))
        row = (lg(zt), float(Qa * (zt - z1) / log(2)), float(mu), j, up(N), up(mu * N * 2**24), up(j * N * 2**24), up(j * (T - 1) * 16 * d0["plain"]), up(8 * K * (Qa + mu * N)), up(8 * K * (Qa + j * N)))
        seen.append(row)
        if c == 7 or z == -68.9:
            print("  %s, %d; %.2f, %.4f, %.3f, %d; %.1f, %.1f, %.1f, %.1f, %.1f, %.1f" % (name, c, *row))
low = [(41 * ceil(7 * 2**10 / mpf(2) ** (z - 0.05)), K) for _, _, K, z in lack]
print("  with one cut at 41 and Z - 1 a half tenth under the printed value: 2^%.1f steps, 2^%.1f calls; calls in the mean 2^%.1f Q_a; the cut adds %.4f bit at an advantage of 2^-192" % (up(max(x * 2**24 for x, _ in low)), up(max(8 * K * (Qa + x) for x, K in low)), up(8 * 64 * (1 + 7 * 2**10 / (1 - exp(-7)))), lg(1 + mpf(2) ** -8)))
print("  largest N 2^%.1f, largest 8 K N 2^%.1f" % (up(max(x / 41 for x, _ in low)), up(max(8 * K * x / 41 for x, K in low))))
print("  unique decoding by Berlekamp and Massey: 2^%.1f products; erasure correction after a proof, by schoolbook interpolation: 2^%.1f for 116 columns" % (up((2**19 - 2**15) ** 2 // 2), up(116 * 2**30)))
check("at c = 7: under 0.001 bit, 0.56 heavy draws, a cut at 41, 2^36.9 Q_a steps in the mean, 2^113 at the cut, and decoding under 2^80", all(r[1] < 0.001 and r[2] < 0.56 and r[3] <= 41 and r[5] <= 104.9 and r[6] <= 113 and r[7] < 80 for r in seen[:7]))


def model(rng, tries=1, normal=True):
    """Views, choices of the cheaters and outcomes (the last is high). True if the mixture is a game and has at least the mass of the game with an abort."""
    b, views = 2**4, []
    for _ in range(5):
        ideal = []
        for _ in range(3):
            x = [Fr(rng.randrange(0, 50), 100) for _ in range(3)]
            ideal.append(x + [1 - sum(x)])
        need = max(0, -min(i[3] for i in ideal))
        added = [Fr(rng.randrange(0, 30), 10) * rng.randrange(2) for _ in range(3)] + [need + Fr(rng.randrange(0, 20), 10) * rng.randrange(2)]
        views.append((rng.randrange(1, 20), ideal, added))
    views.append((100, [[Fr(1, 4)] * 4] * 3, [0] * 4))
    total = sum(v[0] for v in views)
    mean = sum(Fr(v[0], total) * sum(v[2]) for v in views)
    if mean < Fr(1, 20):
        return model(rng, tries, normal)
    z1 = mean * Fr(rng.randrange(10, 40), 10)
    N = int(3 * b / z1) + 1
    zt = 1 + z1 / (1 - (1 - z1 / b) ** N)
    a, good = mean / b, True
    kept = (1 - (1 - a) ** int(N * tries)) / a / b
    for weight, ideal, added in views:
        p, lhat = Fr(weight, total), sum(added)
        heavy = (zt - 1) / zt * p * lhat * kept
        good &= lhat < b and p / zt + heavy >= p * (1 + lhat) / zt
        for i in ideal:
            w = [x + y for x, y in zip(i, added)]
            w[3] = min(w[3], 1)
            plus = [max(x, 0) for x in i]
            w1 = [x / sum(plus) for x in plus] if normal else plus
            good &= sum(w1) <= 1 and all(x >= y for x, y in zip(w, w1)) and sum(w) - sum(w1) <= lhat
            good &= all(p * y / zt + (heavy * (x - y) / lhat if lhat else 0) >= p * x / zt for x, y in zip(w, w1))
    return good


runs = lambda **k: sum(model(random.Random(i), **k) for i in range(60))
a, b, c = runs(), runs(tries=Fr(1, 4)), runs(normal=False)
print("  finite models in exact fractions: the mixture holds in %d of 60; with a quarter of the tries in %d; with no division by the sum in %d" % (a, b, c))
check("it holds in all; both controls fail in some", a == 60 and b < 60 and c < 60)

print("5. The table of the relation")
with mp.workprec(120):
    gap = min(abs(v - nint(v)) for v in (2**43 * erfc((a + mpf(1) / 2) / 2**14 / sqrt(2)) for a in range(LAST + 1)) if v > 0.5)
check("no value 2^44 Q over one half lies within 2^-24 of an integer, and the nearest lies at 2^%.1f; control, one lies within 2^-17" % log(gap, 2), mpf(2) ** -24 < gap < mpf(2) ** -17)
print("%d of %d checks hold" % (sum(checks), len(checks)))
