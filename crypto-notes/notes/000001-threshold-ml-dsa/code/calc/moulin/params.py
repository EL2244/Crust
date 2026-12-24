#!/usr/bin/env python3
"""The conditions that the proof puts on the parameter sets of specs/moulin-signing.md.

Run: python3 params.py
Each condition is tested in exact numbers, in intervals or, where the margin is far above the rounding, in floating point.
Then one constant at a time is changed and must fail a condition. The last part recomputes the specification's constants.
"""
import copy
import math
from fractions import Fraction as Fr

from mpmath import iv, mp, mpf

from _moulin import *

iv.dps = mp.dps = 60
interval = lambda x: iv.mpf(Fr(x).numerator) / iv.mpf(Fr(x).denominator)
up, down = (lambda x: mpf(x.b)), (lambda x: mpf(x.a))
log2 = lambda x: float(mp.log(x, 2))
SCALE = Fr(P - 1, P)
BASE = dict(eta=4, cap0=CAPS[0], cap1=CAPS[1], filter=FILTER, mask=20, wide=13, sets={
    n: dict(g=list(s["g"]), lift=list(s["lift"]), bound=s["bound"], lo=s["window"][0], hi=s["window"][1],
            dither=[list(d) for d in s["dither"]], certified=c)
    for n, c in (("small", (9182, 1193)), ("large", (9716, 1050))) for s in [SETS[n]]})


def ideal_sums(width):
    """For each ideal that contains 256 - d of the ring's primes, bounds on the Gaussian sum over the ideal
    at the dual width, with and without its zero term (Poisson summation and Banaszczyk's tail bound)."""
    t = iv.mpf(Q) / (2 * iv.pi * width)
    slack = 1 + iv.mpf(2) ** -1000
    whole, rest = [None] * 257, [None] * 257
    for j in range(256, -1, -1):
        b = up((t * iv.sqrt(2 * iv.pi) * slack) ** (256 - j) * slack)
        m = b - 1 if j < 256 else mpf(2) ** -1000
        c = iv.mpf(Q) ** (iv.mpf(j) / 256) / (16 * t * iv.sqrt(2 * iv.pi)) * (1 - iv.mpf(10) ** -40)
        if j < 256 and down(c) > 1 / mp.sqrt(2 * mp.pi):
            tail = up((c * iv.sqrt(2 * iv.pi * iv.e) * iv.exp(-iv.pi * c * c)) ** 256)
            if tail < 1:
                x = tail / (1 - tail) * (1 + mpf(10) ** -40)
                b, m = min(b, 1 + x), min(m, x)
        if j < 256:
            b = min(b, Q * whole[j + 1])
        whole[j], rest[j] = b, min(m, b)
    return whole, rest


def dual_sum(first, second):
    """log2 of a bound on the mean, over a uniform A, of the Gaussian sum on the nonzero dual lattice."""
    t1, _ = ideal_sums(first)
    t2, m2 = ideal_sums(second)
    return log2(sum(math.comb(256, d) * min(t2[256 - d] ** 6, 6 * m2[256 - d] * t2[256 - d] ** 5)
                    * (t1[256 - d] / mpf(Q) ** d) ** 5 for d in range(1, 257)) * (1 + mpf(10) ** -30))


RATE = interval(Fr(1, UNIT))
C_E = ((1 - iv.exp(-STEP * RATE)) / (1 - iv.exp(-STEP * RATE) ** 6144)
       * ((iv.exp(RATE * STEP) - 1) / (STEP * (iv.exp(RATE) - 1))) ** 4 / STEP)


def exact_thresholds():
    w = mp.exp(-mpf(2) ** 42 / UNIT)
    return [mpf(2) ** 46 / (1 + mp.exp(mpf(2) ** i * STEP / UNIT)) for i in range(11)] + \
           [mpf(2) ** 46 * x / (1 + w + w * w) for x in (w + w * w, w * w)]


def digit_error():
    """The largest relative change of a mass of E that the rounding of its thresholds makes."""
    exact, full, worst = exact_thresholds(), mpf(2) ** 46, 1
    for t, x in zip(THRESHOLDS[:11], exact):
        worst *= 1 + max(abs(t / x - 1), abs((full - t) / (full - x) - 1))
    (a, b), (x, y) = THRESHOLDS[11:], exact[11:]
    return worst * (1 + max(abs((full - a) / (full - x) - 1), abs((a - b) / (x - y) - 1), abs(b / y - 1))) - 1


RIPPLE = (mp.expm1(mpf(STEP) / UNIT) / 2) ** 4


def conditions(s):
    out = []
    need = lambda name, ok, value: out.append((name, bool(ok), value))
    eta, cap0, cap1 = s["eta"], s["cap0"], s["cap1"]
    need("3 divides P - 1 and 9 does not", (P - 1) % 3 == 0 and (P - 1) % 9, f"e = {pow(3, -1, (P - 1) // 3)}")
    for n, r in s["sets"].items():
        (g1, g2), bound, lo, hi = r["g"], r["bound"], r["lo"], r["hi"]
        need(f"{n}: 2 g q Lambda + 1 = P", all(2 * a * b * Q == P - 1 for a, b in zip(r["g"], r["lift"])), r["lift"])
        need(f"{n}: g_2 = 4 g_1", g2 == 4 * g1, r["g"])
        shift = 4 * g1 * g1 * (49 * cap0 + 2 * iv.sqrt(iv.mpf(s["filter"] * cap1)))
        need(f"{n}: the caps bound the shift", up(shift) <= down(interval(SCALE**2 * bound**2 * VAR)),
             f"{float(up(iv.sqrt(shift / VAR))):.8f} against B = {float(bound):.8f}")
        need(f"{n}: 161 B^2 / 160 <= 0.00396", bound**2 * 161 / 160 <= Fr(396, 10**5), f"{float(bound**2 * 161 / 160):.7f}")
        most, cap = Fr(lo - 4 * STEP, UNIT), Fr(TOP - hi, UNIT)
        need(f"{n}: theta_max >= 8.999995 B", most >= Fr(8999995, 10**6) * bound, f"{float(most):.7f}")
        need(f"{n}: theta_cap >= 16.7996 B", cap >= Fr(167996, 10**4) * bound, f"{float(cap):.7f}")
        need(f"{n}: the window always admits a cell", hi - lo >= 2 * CELL,
             f"{(hi - lo) / CELL:.1f} cells, [{lo / UNIT:.2f}, {hi / UNIT:.2f}) in units")
        p0 = C_E * (iv.exp(-lo * RATE) - iv.exp(-hi * RATE)) / (1 - iv.exp(-RATE))
        tail = C_E * iv.exp(-lo * RATE) / (1 - iv.exp(-RATE))
        need(f"{n}: p_0 <= 0.738", up(p0) <= mpf("0.738"), f"{float(up(p0)):.4f}")
        peak = up(p0 * iv.exp(interval(most)))
        need(f"{n}: p_0 exp(theta_max) <= 0.989", peak <= mpf("0.989"), f"{float(peak):.4f}")
        need(f"{n}: the tail constant + 2^-41 <= 0.738", up(tail) + mpf(2) ** -41 <= mpf("0.738"), f"{float(up(tail)):.4f}")
        need(f"{n}: nothing wraps modulo P", TOP < P and lo - (TOP - hi) + P > TOP + 4 * STEP,
             f"room {(lo - (TOP - hi) + P - TOP - 4 * STEP) / UNIT:.3f} units")
        scale = up(interval(cap) / P + shift / (2 * VAR * (P - 1)))
        error = digit_error() + RIPPLE + scale
        need(f"{n}: relative error of acceptance <= 2^-41", error * (1 + mpf(10) ** -9) <= mpf(2) ** -41,
             f"scale {float(scale):.1e}, sum 2^{log2(error):.2f}")
        rests = []
        for part, (draws, last) in enumerate(r["dither"]):
            total = chain_variance(draws, last)
            rests.append(total / P**2 - SCALE**2 * Fr(VAR, 640 * r["g"][part] ** 2))
            inner = Fr(66, 5) ** 2 * chain_variance(draws) / total
            need(f"{n}: dither {part + 1} is a smooth chain of at most 21 draws",
                 last <= CHAIN[draws] and inner > Fr(19258, 10**4) ** 2 and draws < 21, f"width {math.sqrt(total) / P:.1f}")
            top = 155 * (sum(CHAIN[:draws]) + last)
            need(f"{n}: dither {part + 1} stays under 2^18 P", top < 2**18 * P and P + top + P // 2 + 2**18 * P < 2**63,
                 f"2^{math.log2(top):.2f}")
        positive = all(x > 0 for x in rests)
        need(f"{n}: sigma_r reaches a pair that Lean certifies", positive and all(x >= c * c for x, c in zip(rests, r["certified"])),
             "({:.1f}, {:.1f}) against {}".format(*[math.sqrt(max(x, 0)) for x in rests], r["certified"]))
        d = dual_sum(*[iv.sqrt(interval(x)).a for x in rests]) if positive else 0
        need(f"{n}: the mean dual sum <= 2^-440", d <= -440, f"2^{d:.1f}")
    largest = 1280 * eta**2 + 16 * 1536 * eta**2
    need("the key test does not wrap", largest < P and 127 * cap0**2 < 2 * P,
         f"63.5 cap_0^2 = {63.5 * cap0**2 / P:.3f} P; {63.5 * largest**2 / P:.2f} P for any key in range")
    k = -(-(1280 * eta * (Q - 1) // 2 + eta) // Q)
    need("the masked public vector does not wrap", P > (2 ** s["mask"] + k) * Q and P - k * Q >= 2 ** s["mask"] * Q, f"|A s| < {k} q")
    norm, wide, weight, worst = min(cap0, 1280 * eta**2), chain_variance(s["wide"]), Fr(256**2 - 1, 12), 0
    for order in (2, 4, 2**8, 2**12, 2**16):
        phi = interval(Fr(order * (order - 1), 2) / wide)
        u = 2 * phi * interval(weight) * norm
        each = phi * norm * (interval(weight) + 320) / (1 - u)
        worst = max(worst, up((phi * norm + iv.log(iv.exp(21 * each) + iv.mpf(2) ** -100)) / order / (order - 1)))
    need("conversion: the moment bound applies at order 2^16", up(u) < mpf(2) ** mpf("-11.3"), f"2^{log2(up(u)):.2f}")
    need("conversion: ln F <= 2^-43.5 a run and unit of order", worst <= mpf(2) ** mpf("-43.5"), f"2^{log2(worst):.3f}")
    most = phi * 21 * (128 * 1280 * eta) ** 2
    exponent = 2 * mpf(2) ** -200 * mpf(P) ** 12 / mp.exp(2 * up(most))
    need("conversion: all but exp(-2^284) of oracles give good weights",
         up(most) <= mpf("15.1") and exponent - 512 * mp.log(2) - 1280 * mp.log(2 * eta + 1) > mpf(2) ** 284, f"exponent 2^{log2(exponent):.1f}")
    width = mp.sqrt(mpf(wide.numerator) / wide.denominator)
    wraps = lambda n: 1 - ((1 - mp.erfc(((P - 1) / 2 - eta) / (width * mp.sqrt(2 * n)))) ** 1280
                           * (1 - mp.erfc(((P - 1) / 2 - 128 * 1280 * eta) / (width * mp.sqrt(2 * n)))) ** 21)
    need("conversion: 128 honest masks wrap with chance under 10^-5", wraps(128) < 1e-5,
         f"width 2^{log2(width):.3f}; {float(wraps(128)):.1e} at 128, {float(wraps(100)):.1e} at 100")
    preimage = 2816 * math.log2(2 * eta + 1) - 1536 * math.log2(Q)
    need("a uniform t has no preimage in the key's range", preimage < -24672, f"2^{preimage:.0f}")
    need("the SelfTargetMSIS bound is the standard's", 2 * GAMMA2 + 1 + TAU * 2**12 == 724481, 724481)
    need("packed sums do not carry", 128 * (2**14 - 1) < 2**21 and 128 * (2**14 - 1) * (1 + 2**21) < P, "128 parties")
    return out


def plant(path, change):
    s = copy.deepcopy(BASE)
    at = s
    for key in path[:-1]:
        at = at[key]
    at[path[-1]] = change(at[path[-1]])
    return s


PLANTS = {
    "cap_0 + 400": (["cap0"], lambda x: x + 400), "cap_1 + 10^7": (["cap1"], lambda x: x + 10**7),
    "filter 1260": (["filter"], lambda x: 1260), "B = 0.06274": (["sets", "large", "bound"], lambda x: Fr(6274, 10**5)),
    "W_lo - 10^7": (["sets", "small", "lo"], lambda x: x - 10**7), "W_hi + 10^8": (["sets", "large", "hi"], lambda x: x + 10**8),
    "another lift": (["sets", "small", "lift", 0], lambda x: 245760), "g_1 = 4": (["sets", "small", "g", 0], lambda x: 4),
    "dither 3% narrower": (["sets", "large", "dither", 1, 1], lambda x: x * 97 // 100),
    "last weight too large": (["sets", "large", "dither", 0, 1], lambda x: 2 * CHAIN[20]),
    "cap_0 = 520000": (["cap0"], lambda x: 520000), "mask of 21 bits": (["mask"], lambda x: 21),
    "Chain(11) for conversion": (["wide"], lambda x: 11), "W_lo = 0.3 units": (["sets", "small", "lo"], lambda x: int(0.3 * UNIT)),
}

if __name__ == "__main__":
    base = conditions(BASE)
    for name, ok, value in base:
        print("pass" if ok else "FAIL", "|", name, "|", value)
    assert all(ok for _, ok, _ in base)
    print(len(base), "conditions hold")
    for name, (path, change) in PLANTS.items():
        failed = [c for c, ok, _ in conditions(plant(path, change)) if not ok]
        assert failed, name
        print(f"plant {name}: fails {failed[-1] if '520000' in name else failed[0]}")
    assert dual_sum(iv.mpf(9716).a, iv.mpf(1035).a) > -440, "control: a narrower pair must not smooth"
    print("control: widths (9716, 1035) give only 2^%.1f" % dual_sum(iv.mpf(9716).a, iv.mpf(1035).a))
    assert tuple(int(mp.nint(x)) for x in exact_thresholds()) == THRESHOLDS
    print(f"the 13 thresholds of E are the rounded exact values; digits {float(digit_error()):.2e}, ripple {float(RIPPLE):.1e}")
    print(f"P = {P}, {P.bit_length()} bits; in units P {P / UNIT:.2f}, range of E {TOP / UNIT:.2f}, cell {CELL / UNIT:.3f}; "
          f"density constant {density_constant():.4f}; log2 P^-3 = {-3 * math.log2(P):.1f}")
    root = pow(7, (P - 1) // 3, P)
    inverse = pow(root - root * root, -1, P)
    print(f"cube root of unity {root}; trits at 1, root, root^2:",
          [((u - u * u) * inverse + 1) % P - 1 for u in (1, root, root * root % P)])
    square = {x * x % 43 for x in range(1, 43)}
    h = [[1 if a == b or a == 0 else -1 if b == 0 else 1 if (b - a) % 43 in square else -1 for b in range(44)] for a in range(44)]
    assert all(sum(x * y for x, y in zip(h[a], h[b])) == (44 if a == b else 0) for a in range(44) for b in range(44))
    print(f"H_44 is a Hadamard matrix; a void attempt has chance {100 * VOID:.3f}%; rho is within 2^{256 - 10 * math.log2(P):.1f} of uniform")
    for name in SETS:
        print(f"{name}: lifts {SETS[name]['lift']}, dither widths {dither_width(name)[0]:.0f} and {dither_width(name)[1]:.0f}, "
              f"the test alone accepts {test_rate(name):.4f}")
