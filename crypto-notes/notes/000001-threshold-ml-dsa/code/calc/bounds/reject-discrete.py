"""Numbers for proofs/lower-bounds/reject-discrete.md: attempts with integer key parts and discrete Gaussian pieces.

Run:  python3 reject-discrete.py              prints the tables and checks each printed figure
      python3 reject-discrete.py --controls   changes the error, a width, sigma, the key's range and one tilt; each check must then fail
"""
import random
import sys
from cmath import exp as cexp
from math import e, exp, log, pi, sqrt

CONTROLS = "--controls" in sys.argv
N, TAU, COEFFS = 256, 49, 11 * 256
EPS = 2.0 ** (-56 if CONTROLS else -64)
WIDTH = (124000, 27000 if CONTROLS else 24500)
SIGMA = 0.75 if CONTROLS else 0.7
POLYS, SHARE, VERTEX, LOW = (5, 6), (11 / 28, 17 / 28), (6.3, 1.41), 1.41
failed, count = [], 0


def check(name, x, printed, digits):
    """x, rounded to the given number of significant digits, is the printed figure."""
    global count
    count += 1
    holds = float(f"{x:.{digits - 1}e}") == float(f"{printed:.{digits - 1}e}")
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def bound(name, x, printed, below, slack=1.05):
    """The printed figure lies on the safe side of x (below it for a lower bound), and within the factor slack."""
    global count
    count += 1
    holds = printed <= x < slack * printed if below else printed / slack < x <= printed
    print(("ok   " if holds else "FAIL ") + f"{name} ({x:.5g})")
    if not holds:
        failed.append(name)


def shift(spread, sigma, share):
    """b0 for key parts of the given widths on the two blocks, with the variance lowered by sigma^2."""
    return exp(sum(w / 2 * log(N * TAU * (r * r - sigma * sigma) / (s * s) * k / w)
                   for w, r, s, k in zip(share, spread, WIDTH, POLYS)))


def hard_shift(sigma):
    """b0 over all hard pairs of widths at least LOW, by the three cases of the proof."""
    cases = ((5, LOW), (2.5, 1.63), (LOW, 2.56))
    return shift(VERTEX, 0, SHARE) * min(exp(sum(w / 2 * log(1 - sigma * sigma / (a * a)) for w, a in zip(SHARE, c)))
                                         for c in cases)


def ripple(sigma):
    return exp(-2 * pi * pi * sigma * sigma)


def log_lower(t, k, sigma, b0, share, low, free=False):
    """The logarithm of the lower bound on attempts; sigma = 0 gives the continuous bound. free: kappa with no cap."""
    q = ripple(sigma) if sigma else 0
    drift = 13 * q * sigma ** 2 * sqrt(COEFFS / (low * low - sigma * sigma))
    gain = sqrt(EPS) * (1 + sqrt((k + 1 / k) * sqrt(2 * pi) * exp(k * k / 2) * exp(2.1 * COEFFS * q)))
    discount = exp(sum(w * log(1 - 2 * TAU * (w / p) / N) for w, p in zip(share, POLYS)))
    kappa = (k + k / (k * k + 2)) * (1 - drift / k) * sqrt(discount * t) * b0
    if free:
        return kappa
    extra = t * (1.7 * N * TAU * sigma ** 2 + 7) * sum(p / (s * s) for p, s in zip(POLYS, WIDTH)) if sigma else 0
    return t * (min(kappa, 1.5) - extra + 2 * log(1 - gain)) if gain < 1 else -1e9


ETA = 5 if CONTROLS else 4
VAR, BEND = ETA * (ETA + 1) / 3, ((ETA + 0.5) ** 4 - 0.5 ** 4) / 45 / (ETA * (ETA + 1) / 3) ** 2


def log_tilt(t, tilt, first, width):
    """The bound for key parts uniform on [-ETA, ETA], with the weight 'first' on the first block; also its parts.
    With first = 0 the first block is dropped."""
    share, POLYS = ((first, 1 - first), (5, 6)) if first else ((1,), (6,))
    width = width[-len(share):]
    w = [x / p for x, p in zip(share, POLYS)]
    sq = [N * TAU * VAR / (s * s) for s in width]
    b0 = exp(sum(x / 2 * log(b / y) for x, b, y in zip(share, sq, w)))
    discount = exp(sum(x * log(1 - 2 * TAU * y / N) for x, y in zip(share, w)))
    gain = sqrt(EPS) * (1 + exp(tilt * tilt / 2))
    kappa = min(2 / 3, tilt * discount * sqrt(t) * b0)
    main = exp(-kappa + 9 / 32 * kappa * (1 / discount - 1) + 3 * t * sum(p / (s * s) for p, s in zip(POLYS, width)))
    tails = 4.67 * BEND * tilt ** 3 / N * sum(p * y * y * sqrt(27 / 8 * t * b / y) for p, b, y in zip(POLYS, sq, w))
    square = exp(0.87 * t * sum(p * b for p, b in zip(POLYS, sq))) - 1
    value = t * (2 * log(1 - gain) - log(main + tails + square)) if gain < 1 else -1e9
    return value, b0, discount, gain, main, tails, square


def best_tilt(t, width):
    return max(log_tilt(t, x / 100, w / 1000, width)[0] for x in range(500, 620, 5) for w in range(1, 100, 2))


def log_cut(t, var, width, joint=False):
    """Attempts of the local or joint cut at an equal split, for every challenge, with light-tailed key parts."""
    best = None
    for s in range(2, 200):
        a = [(s * s + s) * t * v / (w * w) * TAU * TAU for v, w in zip(var, width)]
        if max(a) < 1:
            log_mu = -sum(p * N / (2 * TAU) * log(1 - x) for p, x in zip(POLYS, a))
            delta = EPS * (e * s) ** 2 / (1 + EPS * (e * s) ** 2)
            v = (t * log_mu - log(delta)) / s - log(1 - delta) if joint else t * ((log_mu - log(delta)) / s - log(1 - delta))
            best = v if best is None else min(best, v)
    return best


def spectrum(rng):
    """The squared moduli of a random challenge at the roots of X^256 + 1, one for each conjugate pair."""
    c = [(i, rng.choice((-1, 1))) for i in rng.sample(range(N), TAU)]
    return [abs(sum(x * cexp(1j * pi * (2 * j + 1) * i / N) for i, x in c)) ** 2 for j in range(N // 2)]


def log_cut_given(t, var, width, spec):
    """Attempts of the local cut at one challenge."""
    best = None
    for s in range(10, 200):
        a = [(s * s + s) * t * v / (w * w) for v, w in zip(var, width)]
        if max(a) * max(spec) >= 1:
            break
        log_mu = -sum(p * log(1 - x * y) for p, x in zip(POLYS, a) for y in spec)
        delta = EPS * (e * s) ** 2 / (1 + EPS * (e * s) ** 2)
        v = t * ((log_mu - log(delta)) / s - log(1 - delta))
        best = v if best is None else min(best, v)
    return best


q = ripple(SIGMA)
b_cont, b_disc = shift(VERTEX, 0, SHARE), hard_shift(SIGMA)
stock = (sqrt(20 / 3), sqrt(20 / 3))  # the deviation of a uniform value on [-4, 4]
terms = [p * (r * r - SIGMA ** 2) / (s * s) for p, r, s in zip(POLYS, stock, WIDTH)]
stock_share = tuple(x / sum(terms) for x in terms)
print(f"sigma = {SIGMA}: ripple {q:.3e}, blur {exp(2.1 * COEFFS * q):.3f}, "
      f"drift {13 * q * SIGMA ** 2 * sqrt(COEFFS / (LOW ** 2 - SIGMA ** 2)):.4f}")
print(f"b0: continuous {b_cont:.5f}, discrete {b_disc:.5f}, discrete at width 2.58 {shift(stock, SIGMA, stock_share):.5f}")
print("   T | discrete, K = 7.9 | continuous, K = 8 | width 2.58: discrete, continuous")
rows = {}
for t in (2, 3, 5, 9, 13, 17, 25):
    rows[t] = (exp(log_lower(t, 7.9, SIGMA, b_disc, SHARE, LOW)), exp(log_lower(t, 8, 0, b_cont, SHARE, LOW)),
               exp(log_lower(t, 8, SIGMA, shift(stock, SIGMA, stock_share), stock_share, stock[0])),
               exp(log_lower(t, 8, 0, shift(stock, 0, stock_share), stock_share, stock[0])))
    print(f"{t:4d} | " + " ".join(f"{x:10.4g}" for x in rows[t]))
best = max((log_lower(17, k / 100, s / 100, hard_shift(s / 100), SHARE, LOW), s / 100, k / 100)
           for s in range(55, 90) for k in range(760, 820, 5))
print(f"best sigma and K at T = 17: {best[1]}, {best[2]}, attempts {exp(best[0]):.4g}")
WIDE = (2 ** 19, WIDTH[1])
print(f"uniform on [-{ETA}, {ETA}]: variance {VAR:.4f}, c = {BEND:.4f}")
print("   T | tilt 5.8, s1 width 2^19: attempts, exponent over T^1.5 b0, main, tails, square | best at 124,000 |"
      " s2 width 27,000, 30,000 | local cut")
tilt = {}
for t in (2, 3, 5, 9, 13, 17):
    v, b0, disc, gain, main, tails, square = log_tilt(t, 5.8, 0.005, WIDE)
    tilt[t] = (exp(v), v / (t ** 1.5 * b0), exp(best_tilt(t, WIDTH)), exp(best_tilt(t, (2 ** 19, 27000))),
               exp(best_tilt(t, (2 ** 19, 30000))), exp(log_cut(t, (VAR, VAR), WIDE)))
    print(f"{t:4d} | {tilt[t][0]:9.4g} {tilt[t][1]:5.2f} {main:.4f} {tails:.4f} {square:.4f} | {tilt[t][2]:9.4g} |"
          f" {tilt[t][3]:9.4g} {tilt[t][4]:9.4g} | {tilt[t][5]:9.4g}")
print(f"tilt 5.8: b0 {b0:.5f}, discount {disc:.4f}, x {gain:.5f}")
check("c 0.205", BEND, 0.205, 3)
check("b0 stock 0.02891", b0, 0.02891, 4)
check("x at tilt 5.8: 0.0047", gain, 0.0047, 2)
check("the factor K Gamma of the main term: 5.4", (6.2 if CONTROLS else 5.8) * disc, 5.4, 2)
print("Lower bounds on attempts, as printed")
for t, printed in ((9, (66, 44, 40, 328)), (13, (1500, 740, 580, 24600)), (17, (60000, 20000, 12000, 3890000))):
    for name, x, p in zip(("real Gaussian", "discrete Gaussian", "stock", "width 2.58"),
                          (rows[t][1], rows[t][0], tilt[t][0], rows[t][2]), printed):
        bound(f"T = {t}, {name}: at least {p:,}", x, p, True)
for t, p in ((9, 40), (13, 580), (17, 12000)):
    bound(f"T = {t}, the s1 block dropped: at least {p:,}", exp(log_tilt(t, 5.8, 0, WIDE)[0]), p, True)
for t, printed in ((9, (4.76, 45, 30, 21)), (13, (4.71, 706, 340, 200)), (17, (4.66, 16400, 5700, 2500))):
    for name, x, p, digits in zip(("exponent", "s1 124,000", "s2 27,000", "s2 30,000"), tilt[t][1:], printed,
                                  (3, 2 if t == 9 else 3, 2, 2)):
        check(f"T = {t}, {name}: about {p:g}", x, p, digits)
bound("b0 discrete: at least 0.01853", b_disc, 0.01853, True, 1.001)
print("Tests that come near, at equal pieces")
for t, printed in ((9, (250, 7400, 5, 11)), (13, (15200, 6e6, 11, 31)), (17, (1950000, 1.6e10, 22, 90))):
    hard = tuple(r * r for r in VERTEX)
    for name, x, p in zip(("local cut, hard pair", "local cut, stock", "joint cut, hard pair", "joint cut, stock"),
                          (log_cut(t, hard, WIDTH), log_cut(t, (VAR, VAR), WIDE), log_cut(t, hard, WIDTH, True),
                           log_cut(t, (VAR, VAR), WIDE, True)), printed):
        bound(f"T = {t}, {name}: once in {p:g}", exp(x), p, False, 1.1 if p == 11 else 1.05)
rng = random.Random(1)
worst = max(log_cut_given(9, (VAR, VAR), WIDE, spectrum(rng)) for _ in range(100))
bound("T = 9, local cut, stock, worst of 100 random challenges: once in 760", exp(worst), 760, False)
print("Ranges")
last1 = max(t for t in range(2, 400) if log_lower(t, 7.9, SIGMA, b_disc // 1e-5 * 1e-5, SHARE, LOW, True) <= 1.5)
last2 = max(t for t in range(2, 400) if 5.8 * disc * sqrt(t) * b0 <= 2 / 3)
check("at b0 = 0.01853, kappa reaches 3/2 after T = 106", last1, 106, 3)
check("kappa reaches 2/3 after T = 18", last2, 18, 2)
late = {t: max(log_tilt(t, x / 100, 0.005, WIDE)[0] for x in range(40, 640, 2)) / t for t in (19, 25, 35, 50, 100, 300, 600)}
print("ln attempts over T, at the best K: " + ", ".join(f"{t}: {v:.3f}" for t, v in late.items()))
for t, p in ((25, 0.583), (50, 0.568), (300, 0.267)):
    check(f"beyond the cap, e^({p} T) at T = {t}", late[t], p, 3)
print("Side conditions")
check("14 T sigma^2 tau^2 stays under the narrower width squared up to T = 36,443",
      WIDTH[1] ** 2 // (14 * SIGMA ** 2 * TAU ** 2), 36443, 5)
check("57 T rho^2 tau^2 stays under it up to T = 657", WIDTH[1] ** 2 // (57 * VAR * TAU ** 2), 657, 3)
check("2 sigma^2 is 0.49 of 1.41^2", 2 * SIGMA ** 2 / LOW ** 2, 0.49, 2)
assert SIGMA >= 0.5 and all(2 * TAU * w / p < N for w, p in zip(SHARE + (0.005, 0.995, 1), POLYS + POLYS + (6,)))
check("ripple 6.3e-5", q, 6.3e-5, 2)
check("blur 1.45", exp(2.1 * COEFFS * q), 1.45, 3)
check("drift 0.017", 13 * q * SIGMA ** 2 * sqrt(COEFFS / (LOW ** 2 - SIGMA ** 2)), 0.017, 2)
check("b0 continuous 0.02028", b_cont, 0.02028, 4)
if CONTROLS:
    print(f"controls: {len(failed)} of {count} checks failed, as they must" if len(failed) == count else "CONTROLS DID NOT ALL FAIL")
    sys.exit(0 if len(failed) == count else 1)
print("failed: " + (", ".join(failed) or "none"))
sys.exit(1 if failed else 0)
