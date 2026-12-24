"""The doubles that propose values of Twist and Matrix: the section on doubles of proofs/pingo-code-forms.md.

Run: python3 pingo_doubles.py   (under a minute)

Parts A to C bound each error in exact fractions, for all inputs. A rounded operation errs by at most 2^-53 of its exact result.
Parts D and E repeat the float steps of code/glaze/shared/src/latent/rotation.rs one by one and compare them with the integer programs.
"""
from fractions import Fraction as F
from math import factorial, isqrt, log2, pi

import numpy as np
from numba import njit, objmode

from _shared_fixed import expand, matrix, obj, pair

U, EPS = F(1, 2**53), F(1, 2**48)
lg = lambda x: f"2^{log2(x):.2f}"
root_up = lambda x: F(isqrt(int(x * 4**80) + 1) + 1, 2**80)
root_down = lambda x: F(isqrt(int(x * 4**80)), 2**80)
atanh = lambda x, n: sum(x**(2 * k + 1) / (2 * k + 1) for k in range(n))
atan = lambda x, n: sum((-1)**k * x**(2 * k + 1) / (2 * k + 1) for k in range(n))  # an even n gives a lower, an odd n an upper bound
LN2 = (2 * atanh(F(1, 3), 80), 2 * atanh(F(1, 3), 80) + F(1, 3)**160)
PI = (16 * atan(F(1, 5), 60) - 4 * atan(F(1, 239), 21), 16 * atan(F(1, 5), 61) - 4 * atan(F(1, 239), 20))
off = lambda c, ends: max(abs(c - e) for e in ends)  # the distance of c from a real that lies between the ends
LN2_F, TAU_F, HALF_F = 0.6931471805599453, 6.283185307179586, 0.7071067811865476  # LN_2, TAU and FRAC_1_SQRT_2 of the language
assert TAU_F == 2 * pi and np.float64(HALF_F).view(np.uint64) == 0x3FE6A09E667F3BCD and np.float64(LN2_F).view(np.uint64) == 0x3FE62E42FEFA39EF

print("A. The integer program pair, in units of 2^-48")
L, TWO_PI = 195103586505167, 1768559438007110
a, series = F(0), F(0)
for i in range(1, 16):  # a bounds the error of the power t^(2i+1); the quotient by 2i + 1 loses up to 2i / (2i + 1)
    a = F(1, 2) + a * (F(1, 9) + EPS) + F(1, 3)**(2 * i - 1) / 2
    series += (a + 2 * i) / (2 * i + 1)
cut = F(1, 3)**33 / 33 * F(9, 8) / EPS
log_p = 1 / (1 - EPS) + F(9, 4) + 2 * (series + cut) + 36 * off(L, [x / EPS for x in LN2])
angle = F(1, 2) + off(TWO_PI, [2 * x / EPS for x in PI]) / 8
top = PI[1] / 4 + angle * EPS
trig_p = 0
for first in (0, 1):  # cosine, sine
    b, total = F(0), F(0)
    for j in range(1, 9):
        d = (2 * j - 1 + first) * (2 * j + first)
        b = (F(1, 2) + b * (top**2 + EPS / 2) + top**(2 * j - 2 + first) / factorial(2 * j - 2 + first) / 2 + d - 1) / d
        total += b
    trig_p = max(trig_p, angle + total + top**(18 + first) / factorial(18 + first) / EPS)
m48 = lambda x, y: x * y + 2**47 >> 48


def twice_atanh(w):
    t = ((w - 2**48) << 48) // (w + 2**48)
    s, p, t2 = 0, t, m48(t, t)
    for i in range(16):
        s, p = s + p // (2 * i + 1), m48(p, t2)
    return 2 * s


assert 2 * log_p + 2 < 4096 and max(twice_atanh(2**49 - d) for d in range(1, 4097)) <= L
print(f"   parts: the cut of the word 1, of t 2.25, the series {float(2 * (series + cut)):.2f}, 36 times the constant for ln 2 {float(36 * off(L, [x / EPS for x in LN2])):.2f}; the angle {float(angle):.2f}")
log_p, trig_p = log_p * EPS, trig_p * EPS
ENTRY = int(root_up(72 * LN2[1] + 2 * log_p) * (1 + trig_p) * 2**28 + F(1, 2**21) + F(1, 2))
print(f"   logarithm within {float(log_p / EPS):.2f} ({lg(log_p)}), never positive; cosine and sine within {float(trig_p / EPS):.2f} ({lg(trig_p)}); an entry is at most {ENTRY / 2**28:.4f} 2^28")
assert ENTRY < F(707, 100) * 2**28


class V:
    """A real in [lo, hi] and a bound on the distance of the computed double from it."""

    def __init__(self, lo, hi, err=F(0), rounded=False):
        self.lo, self.hi, self.size = lo, hi, max(abs(lo), abs(hi))
        self.err = err + U * (self.size + err) if rounded else err

    def __mul__(self, o):
        ends = [x * y for x in (self.lo, self.hi) for y in (o.lo, o.hi)]
        return V(min(ends), max(ends), self.size * o.err + o.size * self.err + self.err * o.err, True)

    def __add__(self, o):
        return V(self.lo + o.lo, self.hi + o.hi, self.err + o.err, True)

    def __neg__(self):
        return V(-self.hi, -self.lo, self.err)

    def square(self):
        return V(0, self.size**2, 2 * self.size * self.err + self.err**2, True)


const = lambda x: V(x, x, abs(F(float(x)) - x))  # the double nearest to a fraction


def doubles():
    """Bounds on the error of the squared radius, and of a value over its radius."""
    c0 = F(HALF_F)
    t0 = max((1 - c0) / (1 + c0), (2 * c0 - 1) / (2 * c0 + 1))
    t = V(-t0, t0, t0 * ((1 + U) / (1 - U) - 1))
    t2, s = t.square(), const(F(1, 17))
    for k in range(7, -1, -1):
        s = s * t2 + const(F(1, 2 * k + 1))
    p = V(2 * t.lo, 2 * t.hi, 2 * t.err) * s
    q = V(-36, 0) * V(*LN2, off(F(LN2_F), LN2))
    parts = {"word": U / (1 - U), "cut": 2 * t0**19 / 19 / (1 - t0**2), "series": p.err, "multiple of ln 2": q.err, "sum": (p + q).err - p.err - q.err}
    turn = [2 * x / 2**48 for x in PI]
    a = V(0, 2**45) * V(*turn, off(F(TAU_F) / 2**48, turn))
    a2, one = a.square(), V(1, 1)
    c = s = one
    for k in range(7, 0, -1):
        c = one + -(c * a2 * const(F(1, (2 * k - 1) * 2 * k)))
        s = one + -(s * a2 * const(F(1, 2 * k * (2 * k + 1))))
    cosine = (one * c).err + a.size**16 / factorial(16)
    sine = (one * a * s).err + a.size**17 / factorial(17)
    return t0, parts, 2 * sum(parts.values()), a.err, cosine, sine


print("B. The doubles of estimate and rounded, in units of 2^-53")
t0, parts, square, angle_f, cosine, sine = doubles()
trig_f = max(cosine, sine)
print(f"   |t| is at most {float(t0):.6f}; half the error of the squared radius: " + ", ".join(f"{k} {float(v / U):.2f}" for k, v in parts.items()))
print(f"   squared radius within {float(square / U):.1f} ({lg(square)}); angle {float(angle_f / U):.2f}; cosine {float(cosine / U):.2f}, sine {float(sine / U):.2f} ({lg(trig_f)}), last products included")
radius = (1 + U) * root_up(72 * LN2[1] + square)
by_r = (1 + trig_p) * (2 * log_p + square) * (1 + U)
flat = radius * (trig_f + trig_p + (1 + trig_p) * U / (1 - U)) + (1 + trig_p) * EPS + EPS / 2
guard = F(1, 2**40) * (1 - U) / (1 + U)**2
print(f"   double and program lie within {lg(by_r)} / r + {lg(flat)}, for r up to {float(radius):.4f}; the guard leaves 2^-40 (1 + 1 / r), less three roundings")
assert by_r < guard and flat < guard and radius * 2**28 * (1 + trig_f) < 2**31
assert log_p < 50 * EPS and trig_p < F(86, 10) * EPS and square < 127 * U and trig_f < F(133, 10) * U and max(radius, F(ENTRY, 2**28)) < F(7065, 1000)  # the figures of the text

print("C. The factors of the matrix")
lengths = range(1, 258)
longest = lambda m: (2 * ENTRY * root_up(m) + F(1, 2)) / 8 + root_up(m) / 2  # the norm of w_t
head = lambda m: (2**27 * root_down(m) - F(1, 2)) / 8 - F(1, 2)  # the least first entry of w_t
NORM = 2**40 + sum(longest(m) / 2**20 + root_up(m) / 2 for m in lengths)
gamma = lambda k, u=U: k * u / (1 - k * u)
factor = lambda u: max(max(gamma(m + 2, u) * 2**20 * NORM, gamma(3, u) * 2**61) / head(m) for m in lengths)
most = 2**21 * NORM / head(1)
print(f"   a column has norm under 2^40 (1 + {lg(NORM / 2**40 - 1)}) on every rotation; w_t has norm under {lg(longest(257))}; a factor is under {lg(most)}")
print(f"   a factor in doubles errs by under {lg(factor(U))}, against the guard 2^-11; control, 44 bits in place of 53: {lg(factor(F(1, 2**44)))}")
assert factor(U) < F(1, 2**11) < factor(F(1, 2**44)) and most < 2**38 and 2**21 * NORM + 2**19 < 2**62 and F(ENTRY, 8) + F(1, 2) < 2**28
assert factor(U)**10 < F(1, 2**129) and (NORM / 2**40 - 1)**10 < F(1, 2**197) and by_r**10 < F(1, 2**412) and flat**10 < F(1, 2**419)
assert 257 * 2**40 + NORM < 2**51 and longest(257) * NORM * 2**21 < 2**126 and NORM / 2**16 + 1 < 2**31

print("D. Pairs: the steps of estimate, rounded and propose against pair")
LARGE, LARGE_BITS, w64 = 6755399441055744.0, 0x4338 << 48, np.uint64
as_float = lambda k: (k | w64(LARGE_BITS)).view(np.float64) - LARGE


def estimate(x, y):
    u = (as_float(x >> w64(32)) * 2.0**32 + as_float((x & w64(0xffffffff)) + w64(1))).view(w64)
    e = (u - np.float64(HALF_F).view(w64)) >> w64(52)
    m = (u - (e << w64(52))).view(np.float64)
    t = (m - 1.0) / (m + 1.0)
    s = np.full(len(x), 1.0 / 17.0)
    for k in range(7, -1, -1):
        s = s * (t * t) + 1.0 / (2 * k + 1)
    r = np.sqrt(np.maximum(-2.0 * (2.0 * t * s + (as_float(e) - 64.0) * LN2_F), 0.0))
    o, w = y >> w64(61), (y >> w64(16)) & w64(2**45 - 1)
    odd = w64(0) - (o & w64(1))
    a = as_float((w ^ odd) + (odd & w64(2**45 + 1))) * (TAU_F / 2.0**48)
    c, s = np.ones(len(x)), np.ones(len(x))
    for k in range(7, 0, -1):
        c = 1.0 - c * (a * a) * (1.0 / ((2 * k - 1) * (2 * k)))
        s = 1.0 - s * (a * a) * (1.0 / ((2 * k) * (2 * k + 1)))
    c, s = (r * c).view(w64), (r * a * s).view(w64)
    swap = (w64(0) - ((o ^ (o >> w64(1))) & w64(1))) & (c ^ s)
    first, second = (o + w64(2)) >> w64(2) << w64(63), o >> w64(2) << w64(63)
    return r, (c ^ swap ^ first).view(np.float64), (s ^ swap ^ second).view(np.float64)


def rounded(g, r):
    g = g * 2.0**28
    near = g + LARGE
    room = 0.5 - np.abs(g - (near - LARGE))
    return near.view(np.int64) - LARGE_BITS, room * r <= (r + 1.0) * (1.0 / 4096.0)


def fused(x, y):
    """estimate with each product and the sum that follows it rounded once."""
    fma = lambda a, b, c: float(F(a) * F(b) + F(c))
    u = int(np.float64(fma(float(x >> 32), 2.0**32, float((x & 0xffffffff) + 1))).view(w64))
    e = (u - int(np.float64(HALF_F).view(w64))) >> 52
    m = float(w64(u - (e << 52)).view(np.float64))
    t, s = (m - 1.0) / (m + 1.0), 1.0 / 17.0
    for k in range(7, -1, -1):
        s = fma(s, t * t, 1.0 / (2 * k + 1))
    r = float(np.sqrt(max(-2.0 * fma(2.0 * t, s, (e - 64.0) * LN2_F), 0.0)))
    o, w = y >> 61, (y >> 16) & (2**45 - 1)
    a, c, s = (2**45 - w if o & 1 else w) * (TAU_F / 2.0**48), 1.0, 1.0
    for k in range(7, 0, -1):
        c, s = fma(-c * (a * a), 1.0 / ((2 * k - 1) * (2 * k)), 1.0), fma(-s * (a * a), 1.0 / ((2 * k) * (2 * k + 1)), 1.0)
    c, s = r * c, r * a * s
    c, s = (s, c) if o in (1, 2, 5, 6) else (c, s)
    return r, -c if o in (2, 3, 4, 5) else c, -s if o >= 4 else s


def wide(g, r):
    """rounded, with the sum beside 1.5 2^52 kept at 64 bits in a register and stored at 53."""
    near = F(round((F(g) * 2**28 + int(LARGE)) * 2**11), 2**11)
    return round(near) - int(LARGE), (F(1, 2) - abs(F(g) * 2**28 - near + int(LARGE))) * F(r) <= (F(r) + 1) / 4096


class Words:
    def __init__(self, *words):
        self.words = list(words)

    def getrandbits(self, n):
        return self.words.pop(0)


rng = np.random.default_rng(1)
bits = lambda n: int.from_bytes(rng.bytes(8), "little") >> (64 - n)
xs, ys = [2**64 - 1 - d for d in range(40)], []
for e in range(28, 64):  # ends of each binade, the turn of the range, rounded words and short radii
    turn = isqrt(2 << 2 * e)
    xs += [2**e, 2**e + 1, 2**(e + 1) - 2, 2**(e + 1) - 1, turn - 2, turn - 1, turn, turn + 1, turn + 2**max(e - 52, 0), 2**64 - 1 - 2**(e - 28)]
    xs += [2**e + bits(e) for _ in range(20)] + [2**64 - 1 - bits(64 - e + 27) for _ in range(20)]
for o in range(8):
    ys += [o << 61, (o << 61) + 2**16, (o << 61) + 2**61 - 1, (o << 61) + 2**60, (o << 61) + bits(61)]
cases = [(x, y) for x in xs for y in ys] + [(bits(64) | 2**28, bits(64)) for _ in range(80000)]
r, g1, g2 = estimate(*(np.array(z, dtype=w64) for z in zip(*cases)))
exact = [pair(Words(x, y)) for x, y in cases]
worst, left, off_bare, off_guard, close = 0.0, 0, 0, 0, []
for g, i in ((g1, 0), (g2, 1)):
    value, unsure = rounded(g, r)
    want = np.array([p[i] + 2**19 >> 20 for p in exact])
    gap = np.abs(g - np.array([p[i] for p in exact]) / 2.0**48)
    worst = max(worst, np.max(gap * r / (float(by_r) + float(flat) * r)))
    left, off_bare, off_guard = left + unsure.sum(), off_bare + (value != want).sum(), off_guard + ((value != want) & ~unsure).sum()
    close += [(k, i) for k in np.flatnonzero(value != want)] + [(k, i) for k in np.flatnonzero(unsure)[::40]] + [(k, i) for k in range(0, len(cases), 400)]
print(f"   {2 * len(cases)} values: the largest gap is {worst:.2f} of the bound; {left} go to the program; {off_guard} others are not the program's; control, no guard: {off_bare}")
assert worst < 1 and off_guard == 0 < off_bare and max(abs(v + 2**19 >> 20) for p in exact for v in p) <= ENTRY
count = {"fused": 0, "wide": 0}
for k, i in close:
    want, f = exact[k][i] + 2**19 >> 20, fused(*cases[k])
    value, unsure = rounded(np.array([f[1 + i]]), np.array([f[0]]))
    count["fused"] += value[0] != want and not unsure[0]
    value, unsure = wide(float((g1, g2)[i][k]), float(r[k]))
    count["wide"] += value != want and not unsure
print(f"   {len(close)} values, most of them near a half: decided and not the program's with fused steps {count['fused']}; control, a register of 64 bits in rounded: {count['wide']}")
assert count["fused"] == 0 < count["wide"]

print("E. Matrices: the steps of computed against matrix")
start = lambda t: t * (2 * 257 + 1 - t) // 2
SQUARES = []


def quotient(t, high, low):
    dot = ((high << 20) + low) << 21
    return abs(dot) // SQUARES[t] * (1 if dot >= 0 else -1)


@njit
def computed(w, inverses, guard, log):
    """The function of this name. It notes each factor in doubles with the two parts of its exact inner product."""
    floats, out, n, large = w.astype(np.float64), np.zeros((257, 257), np.int64), 0, np.int64(0x4338 << 48)
    narrow = lambda a, b: np.int64(np.int32(a)) * np.int64(np.int32(b))
    for first in range(0, 257, 8):
        last, zero, sums = min(257, first + 8) - 1, large, np.zeros(8)
        rows = np.full((257, 8), large)
        seen = rows.view(np.float64)
        for t in range(last, -1, -1):
            at = t * (515 - t) // 2
            top, alpha, short = np.zeros(8, np.int64), np.zeros(8, np.int64), True
            if t >= first:
                top[t - first] = -(1 << 40) if w[at] >= 0 else 1 << 40
            for c in range(8):
                q = (sums[c] + np.float64(top[c]) * floats[at]) * inverses[t]
                alpha[c] = np.int64(q)
                part = abs(q - np.float64(alpha[c]))
                high, low = w[at] * (top[c] >> 20), 0
                for i in range(t + 1, 257):
                    y = rows[i, c] - zero
                    high, low = high + w[at + i - t] * (y >> 20), low + w[at + i - t] * (y & 0xfffff)
                if (part < guard and alpha[c] != 0) or part > 1.0 - guard:
                    with objmode(a="int64"):
                        a = quotient(t, high, low)
                    alpha[c] = a
                if t <= first + c <= last:
                    log[n, 0], log[n, 1], log[n, 2], log[n, 3], log[n, 4] = t, high, low, alpha[c], np.array([q]).view(np.int64)[0]
                    n += 1
                top[c] -= (alpha[c] * w[at] + (1 << 19)) >> 20
                short = short and alpha[c] == np.int64(np.int32(alpha[c]))
            if not short:
                for c in range(8):
                    big = alpha[c] >> 20
                    alpha[c] &= 0xfffff
                    for i in range(t + 1, 257):
                        rows[i, c] -= narrow(big, w[at + i - t])
            after = (t - 1) * (516 - t) // 2 + 1 if t > 0 else 0
            zero -= 1 << 40
            base = np.array([zero]).view(np.float64)[0]
            sums = np.zeros(8)
            for i in range(t + 1, 257):
                for c in range(8):
                    rows[i, c] -= np.int64(np.uint64(narrow(alpha[c], w[at + i - t]) + (1 << 60) + (1 << 19)) >> np.uint64(20))
                    sums[c] += (seen[i, c] - base) * floats[after + i - t]
            for c in range(8):
                sums[c] += np.float64(top[c]) * floats[after]
                rows[t, c] = top[c] + zero
        for i in range(257):
            for j in range(first, last + 1):
                out[i, j] = rows[i, j - first] - zero
    return out


def mirrors(make):
    """Reflections and signs from vectors that make gives for each length, by line 4 of Expand."""
    vs, signs = [], []
    for m in range(257, 0, -1):
        x = make(m)
        n = sum(v * v for v in x)
        assert 4 * n >= m << 56 and max(map(abs, x)) <= ENTRY
        signs.append(1 if x[0] >= 0 else -1)
        x[0] += signs[-1] * ((isqrt(4 * n) + 1) // 2)
        vs.append(obj(x))
    return vs, signs


def play(rot, whole):
    w = [[int(v) + 4 >> 3 for v in vec] for vec in rot[0]]
    SQUARES[:] = [sum(v * v for v in vec) for vec in w]
    log = np.zeros((257 * 258 // 2, 5), np.int64)
    out = computed(np.array(sum(w, []), np.int64), np.array([2.0**21 / float(q) for q in SQUARES]), 1 / 2048, log)
    gap, bad, bare = 0, 0, 0
    for (t, high, low, alpha, _), q in zip(log.tolist(), log[:, 4].copy().view(np.float64).tolist()):
        gap = max(gap, abs(F(q) - F(((high << 20) + low) << 21, SQUARES[t])))
        bad, bare = bad + (alpha != quotient(t, high, low)), bare + (int(q) != quotient(t, high, low))
    same = not whole or (matrix(rot) == (out + 2**15 >> 16)).all()
    return gap, bad + (not same), bare, max(sum(int(v)**2 for v in col) for col in out.T)


class Stream:
    getrandbits = staticmethod(lambda n: int.from_bytes(rng.bytes(n // 8), "little"))


sign = lambda: 1 - 2 * bits(1)
level = lambda m: isqrt((m << 54) // max(m - 1, 1)) + 1
beside = next(w for w in range(2**25, 2**26) if int(2.0**40 * w * (2.0**21 / float(w * w))) != 2**61 // w)  # a last vector 4 w whose factor doubles cut to another integer
kinds = {"from streams": [lambda: expand(Stream)[:2]] * 2,
         "shortest, first entry 0": [lambda: mirrors(lambda m: ([0] if m > 1 else []) + [sign() * (level(m) + bits(8)) for _ in range(max(m - 1, 1))])] * 4,
         "shortest, one sign": [lambda: mirrors(lambda m: ([0] if m > 1 else []) + [level(m) + bits(8) for _ in range(max(m - 1, 1))])] * 2,
         "longest, void": [lambda: mirrors(lambda m: [sign() * (ENTRY - bits(20)) for _ in range(m)])] * 2,
         "powers of two, and a factor beside an integer": [lambda: mirrors(lambda m: [sign() * 2**28 for _ in range(m)] if m > 1 else [4 * beside])]}
seen = 0
for name, makers in kinds.items():
    runs = [play(make(), k < 1) for k, make in enumerate(makers)]
    gap, norm = max(x[0] for x in runs), max(x[3] for x in runs)
    print(f"   {name}: {len(runs)} run; the largest gap of a factor is {lg(gap)}; {sum(x[1] for x in runs)} factors or matrices are not the program's; control, no guard: {sum(x[2] for x in runs)} factors")
    assert gap < factor(U) and not any(x[1] for x in runs) and norm <= NORM**2
    seen += sum(x[2] for x in runs)
assert seen > 0
