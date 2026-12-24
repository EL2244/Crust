"""Attempts that local Gaussian nonces cost at exactly T signers: the lower bound, and tests that come near it.

Run: python3 reject-gauss.py             prints the tables and asserts each figure of proofs/lower-bounds/reject-gauss.md
     python3 reject-gauss.py --controls  changes one constant at a time; each change must make a check fail
"""
import cmath
import math
import random
import sys
from fractions import Fraction

N, TAU, EPS = 256, 49, 2.0 ** -64
POLYS, WIDTH = (5, 6), (124000.0, 24500.0)                      # block 1 masks c s1, block 2 masks c s2
CURVE = [(1, 11.2), (1.41, 6.3), (2, 3.7), (2.58, 2.57), (4, 1.63), (8, 0.83), (16, 0.455)]   # (rho2, rho1)
RHO = (6.3, 1.41)                                                # the hard pair with the shortest shift
WEIGHT = (11 / 28, 17 / 28)                                      # weights of the two blocks


def level(k): return k + k / (k * k + 2)
def rarity(k): return (k + 1 / k) * math.sqrt(2 * math.pi) * math.exp(k * k / 2)
def gain(k, eps=EPS): return math.sqrt(eps) * (1 + math.sqrt(rarity(k)))
def tail(x): return math.erfc(x / math.sqrt(2)) / 2
def shift2(r2, r1): return TAU * N * (POLYS[0] * r1 ** 2 / WIDTH[0] ** 2 + POLYS[1] * r2 ** 2 / WIDTH[1] ** 2)
def theta(t, m): return t * RHO[m] ** 2 / WIDTH[m] ** 2          # squared shift per coefficient, equal split


def height(x):
    """ln rho1 on the curve at ln rho2 = x, straight in logarithms, with both ends extended."""
    i = 0
    while i < 5 and x > math.log(CURVE[i + 1][0]):
        i += 1
    (a, b), (c, d) = CURVE[i], CURVE[i + 1]
    return math.log(b) + math.log(d / b) / math.log(c / a) * (x - math.log(a))


def primal(r2, b=624):
    """rho1 at which the primal estimate of Alkim, Ducas, Poeppelmann and Schwabe (2016, section 6.3) asks for block size
    b, which is 624 for a stock key. The blocks are scaled to one deviation, and coordinates may be dropped (see leak.py)."""
    n1, n2, lnq = N * POLYS[0], N * POLYS[1], math.log(8380417)
    slope = math.log((math.pi * b) ** (1 / b) * b / (2 * math.pi * math.e)) / (2 * (b - 1))
    kept = [(n1, m) for m in range(200, n2 + 1)] + [(m, n2) for m in range(n1)]
    def room(r1):
        return max((2 * b - x - y - 2) * slope + ((x + y - n1) * lnq - x * math.log(r1) - y * math.log(r2)
                   - math.log(min(r1, r2))) / (x + y + 1) for x, y in kept) - math.log(b) / 2
    lo, hi = 0.02, 400.0
    for _ in range(30):
        mid = math.sqrt(lo * hi)
        lo, hi = (mid, hi) if room(mid) >= 0 else (lo, mid)
    return lo


def lower(t, k, b0, disc, eps=EPS):
    """ln of the lower bound on attempts."""
    return t * (min(2.0, level(k) * math.sqrt(disc * t) * b0) + 2 * math.log(1 - gain(k, eps)))


def cut(log_moment):
    """The least ln(1/g) at which a cut at g errs by at most EPS for each response, with its exponent s.
    The error is at most d / (e s)^2 / (1 - d), where d = g^s times the moment."""
    best = None
    for s in range(2, 400):
        m = log_moment(s)
        if m is None:
            break
        need = (m - math.log(EPS) - 2 - 2 * math.log(s) + 1e-9) / s
        if best is None or need < best[0]:
            best = (need, s)
    return best


def moment_every(t, s):
    """ln of the bound on the mean of (density ratio)^(-s) that holds for every challenge."""
    a = [(s * s + s) * theta(t, m) * TAU ** 2 for m in (0, 1)]
    return None if max(a) >= 1 else -sum(POLYS[m] * N / (2 * TAU) * math.log(1 - a[m]) for m in (0, 1))


def spectrum(rng):
    c = [0] * N
    for i in rng.sample(range(N), TAU):
        c[i] = rng.choice((-1, 1))
    support = [i for i in range(N) if c[i]]
    return [abs(sum(c[i] * cmath.exp(1j * math.pi * (2 * j + 1) * i / N) for i in support)) ** 2 for j in range(N)]


def moment_given(spec, t, s):
    a = [(s * s + s) * theta(t, m) for m in (0, 1)]
    return None if max(a) * max(spec) >= 1 else -sum(POLYS[m] / 2 * math.log(1 - a[m] * x) for m in (0, 1) for x in spec)


def limit(t, b0):
    """Attempts of the local cut test when the shift's length is the same from every response, by exact formulas."""
    b = b0 * math.sqrt(t)
    def error(k): return tail(k) - 2 * math.exp(b * k / 2 + b * b / 8) * tail(k + b / 2) + math.exp(b * k + b * b / 2) * tail(k + b)
    lo, hi = 6.0, 10.0
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if error(mid) > EPS else (lo, mid)
    return hi, math.exp(t * (hi * b + b * b / 2))


def bound_early(t, b0, eps=EPS):
    """A rough count, for a sketch: ln of the attempts when inputs are bound before a uniform challenge. The coalition
    guesses r signed positions; the weight is a Gaussian bump of mean mu and width s; q is Hoelder's exponent."""
    best = 0.0
    for r in range(5, 11):
        guess = sum(math.log(2 * (N - i) / (TAU - i)) for i in range(r))
        b = b0 * math.sqrt(t * r / TAU)
        spread2 = b * b * (TAU - r) / (11 * N * r)
        for s in (0.3, 0.4, 0.5):
            for mu in (m / 20 for m in range(80, 130)):
                x = math.sqrt(eps * math.exp(guess + mu * mu * (1 + s * s) / (2 + s * s)) * (1 + s * s) / (s * math.sqrt(2 + s * s)))
                for q in (4 * t, 8 * t, 16 * t):
                    if x < 1 and q * spread2 <= 0.2 * s * s:
                        one = mu * b * math.sqrt(1 - 0.2024 * r / N) - q * spread2 * (mu * mu + 1 / s ** 2) / 2 + 2 * math.log(1 - x)
                        best = max(best, one * q * (1 - (1 - 1 / q) ** t))
    return best


def run(constant=7.37, counts=(66, 1500, 60000), b0_lean=Fraction(20277, 10 ** 6), slope=(11, 17), lift=0.0, eps_early=EPS, crossing=27,
        weaker=(22000, 11000, 2600), say=print):
    failed = []
    def check(name, ok, shown=""):
        say(("ok   " if ok else "FAIL ") + name + (": " + shown if shown else ""))
        if not ok:
            failed.append(name)

    say("The shortest hard shift")
    slopes = [math.log(CURVE[i + 1][1] / CURVE[i][1]) / math.log(CURVE[i + 1][0] / CURVE[i][0]) for i in range(6)]
    check("the slopes rise", all(slopes[i] < slopes[i + 1] for i in range(5)), " ".join(f"{s:.3f}" for s in slopes))
    gaps = [math.log(primal(2 ** (i / 8))) - height(i / 8 * math.log(2)) + lift for i in range(-8, 45)]
    check("the broken line lies under the curve of the primal estimate, within 2% for 1 <= rho2 <= 16",
          min(gaps) > 0 and max(gaps[8:41]) < 0.02, f"gaps in ln rho1 from {min(gaps):.3f} to {max(gaps[8:41]):.3f}")
    b0 = math.sqrt(shift2(RHO[1], RHO[0]))
    scan = min(shift2(math.exp(i / 500), math.exp(height(i / 500))) for i in range(-2000, 2500))
    check("(1.41, 6.3) is the least point of the curve", scan >= b0 * b0 and f"{b0:.5f}" == "0.02028", f"b0 = {b0:.7f}")
    check("the line of slope -17/11 supports the curve there", slopes[0] <= -slope[1] / slope[0] <= slopes[1])
    check("supporting lines weigh no polynomial above 0.11",
          1 / (1 - slopes[5]) / 5 <= 0.11 and -slopes[0] / (1 - slopes[0]) / 6 <= 0.11,
          f"{1 / (1 - slopes[5]) / 5:.4f} and {-slopes[0] / (1 - slopes[0]) / 6:.4f}")
    q1 = Fraction(N * TAU) * Fraction(63, 10) ** 2 / 124000 ** 2 / Fraction(11, 140)
    q2 = Fraction(N * TAU) * Fraction(141, 100) ** 2 / 24500 ** 2 / Fraction(17, 168)
    check("b0 = 0.020277 at the weights 11/28 and 17/28, exactly", b0_lean ** 56 <= q1 ** 11 * q2 ** 17)
    disc = math.prod((1 - 2 * TAU * WEIGHT[m] / POLYS[m] / N) ** WEIGHT[m] for m in (0, 1))
    check("discount at least 0.96465", disc >= 0.96465, f"{disc:.6f}, root {math.sqrt(disc):.5f}")

    say("The weight on the tail")
    for k in (7.65, 8.0):
        mills = tail(k) * math.sqrt(2 * math.pi) * math.exp(k * k / 2)
        check(f"K = {k}: Mills's ratio is at most 1/level", mills <= 1 / level(k),
              f"level {level(k):.4f}, 1/ratio {1 / mills:.4f}, rarity {rarity(k):.4g}, gain {gain(k):.6f}")
    check("gain at most 0.00233 and 0.009338", gain(7.65) <= 0.00233 and gain(8.0) <= 0.009338)

    say("One constant for 0.02 <= b0 sqrt(T) <= 0.26, at K = 7.65")
    worst = math.sqrt(1 - 2 * TAU * 0.11 / N)
    low_end = level(7.65) * worst + 2 * math.log(1 - gain(7.65)) / 0.02
    check(f"the constant {constant} holds at the lower end", low_end >= constant, f"{low_end:.4f}")
    check("kappa stays under 2 at the upper end", 7.61 * 0.26 <= 2 and 7.61 <= level(7.65) * worst)
    in_range = [t for t in range(1, 400) if 0.02 <= b0 * math.sqrt(t) <= 0.26]
    check("the range holds T = 1 to 164", (in_range[0], in_range[-1]) == (1, 164))

    say("Attempts for one accepted attempt")
    say("   T   best K   lower bound   exponent / (T^1.5 b0)")
    table = {2: 1.5, 3: 2.2, 5: 5.6, 7: 17, 9: 66, 13: 1500, 17: 60000, 25: 3.8e8}
    for t in table:
        v, k = max((lower(t, k / 100, float(b0_lean), disc), k / 100) for k in range(700, 860))
        say(f"{t:4d}   {k:6.2f}   {math.exp(v):11.3g}   {v / (t ** 1.5 * b0):.2f}")
        assert math.exp(v) >= table[t]
    for t, c in zip((9, 13, 17), counts):
        v = math.exp(lower(t, 8.0, float(b0_lean), disc))
        check(f"T = {t}, K = 8: at least {c}", v >= c, f"{v:.1f}")
    half = [math.exp(max(lower(t, k / 100, float(b0_lean), disc, 2 * EPS) for k in range(700, 860))) for t in (9, 13, 17)]
    check("at an error of 2^-63: at least 63, 1,400 and 54,000", all(v >= c for v, c in zip(half, (63, 1400, 54000))),
          " ".join(f"{v:.4g}" for v in half))
    less = [math.exp(max(lower(t, k / 100, 0.9 * float(b0_lean), disc) for k in range(700, 860))) for t in (9, 13, 17)]
    check("at nine tenths of b0: at least 43, 720 and 19,000", all(c <= v < 1.1 * c for v, c in zip(less, (43, 720, 19000))),
          " ".join(f"{v:.4g}" for v in less))
    shortest = {b: min(shift2(r / 50, primal(r / 50, b)) for r in range(45, 80)) for b in (624, 614, 607, 590)}
    down = [math.exp(max(lower(17, k / 100, float(b0_lean) * math.sqrt(shortest[b] / shortest[624]), disc) for k in range(700, 860)))
            for b in (614, 607, 590)]
    check("T = 17 at block sizes 614, 607 and 590 (3, 5 and 10 bits under 624, at 0.292 a block): about 22,000, 11,000 and 2,600",
          all(c <= v < 1.1 * c for v, c in zip(down, weaker)), " ".join(f"{v:.4g}" for v in down))
    norm = (1 - 2 * tail((2 ** 19 - 196) / WIDTH[0])) ** (N * POLYS[0])
    check("a nonce of deviation 124,000 passes the norm check 97% of the time", round(norm, 2) == 0.97, f"{norm:.4f}")

    say("Tests that come near: attempts of the local cut test, and of the joint cut test under checked inputs")
    rng = random.Random(1)
    spectra = [spectrum(rng) for _ in range(100)]
    printed = {9: (244, 92, 75.5, 5), 13: (15100, 2700, 1900, 10.2), 17: (1940000, 142000, 84000, 21)}
    for t in (9, 13, 17):
        every, s = cut(lambda s: moment_every(t, s))
        given = sorted(cut(lambda s: moment_given(x, t, s))[0] for x in spectra)
        k, ideal = limit(t, b0)
        joint, sj = cut(lambda s: None if moment_every(t, s) is None else t * moment_every(t, s))
        a, b, c, d = printed[t]
        check(f"T = {t}", math.exp(t * every) <= a and math.exp(t * given[-1]) <= b and ideal <= c and math.exp(joint) <= d,
              f"every challenge {math.exp(t * every):.4g} (s = {s}); 100 random challenges {math.exp(t * given[50]):.3g} "
              f"(median), {math.exp(t * given[-1]):.3g} (worst); limit {ideal:.3g} (cut at {k:.2f}); "
              f"joint {math.exp(joint):.3g} (s = {sj})")

    say("Examples that drop one condition")
    ball = math.log(math.comb(N, TAU)) + TAU * math.log(2)
    first = min(t for t in in_range if 7.37 * t ** 1.5 * b0 > ball)
    room = all(TAU ** 2 * RHO[m] ** 2 < WIDTH[m] ** 2 / 128 for m in (0, 1))
    check("piece tied to key part: ln of the number of challenges, passed from T = 103", first == 103 and room, f"{ball:.1f}")
    best = {t: max(lower(t, k / 100, float(b0_lean), disc) for k in range(700, 860)) for t in range(90, 129)}
    first = min(t for t in best if best[t] > ball)
    check("the same at the best cut-off, passed from T = 98", first == 98, f"{best[97]:.1f} at T = 97, {best[98]:.1f} at 98")
    def flat(s, t=128):
        a = [(s * s + s) * theta(t, m) for m in (0, 1)]
        return None if max(a) >= 1 else -sum(POLYS[m] * N / 2 * math.log(1 - a[m]) for m in (0, 1))
    need, s = cut(flat)
    total = ball - math.log(512) + 128 * need
    check("correlated coefficients at T = 128: under 185 against 216", total < 185 and 216 < 7.37 * 128 ** 1.5 * b0
          and math.gcd(TAU, 512) == 1, f"{total:.1f} (s = {s}) against {7.37 * 128 ** 1.5 * b0:.1f}")
    under = [t for t in best if ball - math.log(512) + t * cut(lambda s: flat(s, t))[0] < best[t]]
    check("this cut lies under the bound at the best cut-off from about 100 parties on", 100 <= under[0] <= 110 and under == list(range(under[0], 129)), f"from T = {under[0]}")
    top, r = b0 * b0 / 26, 4.6 / b0
    miss = 2 * math.exp(-r * 0.43) * (1 - r * r * top) ** -13 + math.exp(-0.4 / top * 0.02) * (1 - 0.8) ** -13
    check("a tilt at T = 1: under 0.0981 against 0.149", miss < 1e-32 and math.log(math.cosh(0.45)) < 0.0981
          and 0.149 < 7.37 * b0, f"miss {miss:.2g}, ln cosh 0.45 = {math.log(math.cosh(0.45)):.5f}")
    check("a shift of 2^-31 needs no test", (2.0 ** -31) ** 2 / 4 == EPS)

    say("Inputs bound before the challenge (a rough count)")
    check("a guess of 7 signed positions is right once in e^16.8",
          round(sum(math.log(2 * (N - i) / (TAU - i)) for i in range(7)), 1) == 16.8)
    early = {t: bound_early(t, b0, eps_early) for t in (9, 17, 20, 21, 25, 33, 50)}
    check("the exponent is about 1.7 T^1.5 b0, and passes 7.9 T b0 from about T = 21",
          all(1.6 < v / (t ** 1.5 * b0) < 1.85 for t, v in early.items()) and early[17] < 7.9 * 17 * b0 and early[21] > 7.9 * 21 * b0,
          " ".join(f"{t}: {v / (t ** 1.5 * b0):.2f}" for t, v in early.items()))
    pairs = {t: (bound_early(t, b0, eps_early), cut(lambda s: None if moment_every(t, s) is None else t * moment_every(t, s))[0])
             for t in range(24, 30)}
    check(f"it passes the joint test from T = {crossing}", all((v > j) == (t >= crossing) for t, (v, j) in pairs.items()),
          " ".join(f"{t}: {math.exp(v):.0f} against {math.exp(j):.0f}" for t, (v, j) in pairs.items()))
    return failed


if __name__ == "__main__":
    if "--controls" in sys.argv:
        quiet = lambda *_: None
        for name, change in (("7.38 for 7.37", dict(constant=7.38)), ("61,000 for 60,000", dict(counts=(66, 1500, 61000))),
                             ("0.020278 for 0.020277", dict(b0_lean=Fraction(20278, 10 ** 6))),
                             ("slope -3/2 for -17/11", dict(slope=(2, 3))), ("the line raised by 1%", dict(lift=-0.01)),
                             ("an error of 2^-56 for inputs bound early", dict(eps_early=2.0 ** -56)),
                             ("26 for 27", dict(crossing=26)), ("60,000 at three bits less", dict(weaker=(60000, 11000, 2600)))):
            failed = run(say=quiet, **change)
            print(f"{name}: " + (f"fails, as it must ({failed[0]})" if failed else "PASSES, which is wrong"))
            assert failed
    else:
        assert not run()
