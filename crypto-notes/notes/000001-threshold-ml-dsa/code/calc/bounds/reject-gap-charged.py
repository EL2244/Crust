"""Figures for proofs/lower-bounds/reject-gap.md: Theorem 16, rows (k), (l) and (n), and the other counts of section 4.

Run: python3 reject-gap-charged.py
"""
import math
from statistics import NormalDist

B0, D, TAU, WIDTH2, Q = 0.020277, 2816, 49, 24500, 2.0 ** 64
SIZES = (3, 5, 7, 9, 13, 17)
FAIL = 0.01                                              # allowed for the errors of counts and moduli, beside the 1/4
phi = lambda x: math.exp(-x * x / 2) / math.sqrt(2 * math.pi)
upper = lambda x: math.erfc(x / math.sqrt(2)) / 2
isf = lambda x: -NormalDist().inv_cdf(x)
over = lambda x: phi(x) - x * upper(x)                   # E (Z - x)+


def largest_mean(r, tail, rate):
    """Lemma 15: the mean of the distribution with the stated tails. 'tail' is the normal tail above the cap, 0 for no cap."""
    if r * tail >= 1:
        return phi(isf(rate)) / rate
    base = r * phi(isf(1 / r)) if r > 1 else 0.0
    if tail == 0:
        return base
    cap, turn = isf(tail), isf(r * rate * tail)
    return base - r * over(cap) + r * tail * (turn - cap) + over(turn) / rate


def lift(shift, tail, rate):
    """The logarithm of the least r of Lemma 15, from below, and infinity if there is none."""
    lo, hi = 0.0, -math.log(rate)
    if phi(isf(rate)) / rate < shift:
        return math.inf
    if largest_mean(1.0, tail, rate) >= shift:
        return 0.0
    for _ in range(45):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if largest_mean(math.exp(mid), tail, rate) < shift else (lo, mid)
    return lo


def plain_lift(shift):
    """Lambda of the first file."""
    lo, hi = -30.0, 12.0
    for _ in range(80):
        x = (lo + hi) / 2
        lo, hi = (x, hi) if phi(x) / upper(-x) > shift else (lo, x)
    return -math.log1p(-upper(hi))


def slack(events, scale):
    """A relative error rel at which events(rel) exp(-rel^2 scale) is at most FAIL."""
    rel = 0.1
    for _ in range(30):
        rel = math.sqrt(math.log(events(rel) / FAIL) / scale)
    rel *= 1.001
    assert rel <= 0.1 and events(rel) * math.exp(-rel * rel * scale) <= FAIL
    return rel


def forced(t, length, passes, tails, rel, top):
    """The largest ln(1/p) up to 'top' at which some l_h is positive. length(loss) is b_E at p = exp(-loss)."""
    def falls(loss):
        shift, level = (1 - rel) * length(loss) * math.sqrt(t) - math.sqrt(8 * t * D / passes), -loss
        if shift <= 0:
            return False
        for tail in tails:
            level += max(0.0, lift(shift, tail, math.exp(level)) + math.log1p(-rel))
            if level > 0:
                return True
        return level + plain_lift(shift) > 0
    lo, hi = 0.0, top
    for _ in range(30):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if falls(mid) else (lo, mid)
    return lo


def watching(t, length, top, bits, q=Q):
    """The best of a small family of caps: the first parties to be cut share the room, in a geometric ratio."""
    best = 0.0
    for passes in (2.0 ** b for b in bits):
        room = math.log(q / (2 * t * passes))
        if room <= 0:
            continue
        rel = slack(lambda e: 132 * t + 20 * math.log(q) / e, passes / 160)
        for cut in sorted({t - 1, 3 * t // 4}):
            for slant in (0, 1, 2):
                weights = [math.exp(-slant * h / cut) for h in range(cut)]
                tails = [math.exp(-room * w / sum(weights)) for w in weights] + [1.0] * (t - 1 - cut)
                assert math.prod(tails) >= 2 * t * passes / q * (1 - 1e-9)
                best = max(best, forced(t, length, passes, tails, rel, top))
    return best


def free_inputs(t, length, top, plays=24):
    passes = Q / (2 * t)
    rel = slack(lambda e: 30 * plays * t / e, passes / (320 * plays))
    return forced(t, length, passes, [2.0 ** -plays] * (t - 1), rel, top)


def local_tests(t, length):
    passes = Q / 2
    rel = slack(lambda e: 129, passes / 160)
    return t * plain_lift((1 - rel) * length * math.sqrt(t) - math.sqrt(8 * t * D / passes))


def corrections(room, places=1280):
    """Integer vectors on five polynomials whose nonzero places have sum (2|x| - 1)^2 at most 'room'."""
    total, ways = 0, [1] + [0] * room
    for weight in range(room + 1):
        total += math.comb(places, weight) * sum(ways)
        ways = [sum(2 * ways[s - (2 * j - 1) ** 2] for j in range(1, room + 1) if (2 * j - 1) ** 2 <= s) for s in range(room + 1)]
    return total


show = lambda name, values, digits: print(f"{name}:", " ".join(f"{math.exp(v):.{digits}f}" for v in values), f"| slope at 17: {values[-1] / (17 ** 1.5 * B0):.4f}")
heuristic = lambda k: lambda loss: B0 * math.sqrt(2 / math.e * math.exp(-(loss + math.log(k)) / 128))
print("T =", *SIZES)
for k, name in ((2 ** 21, "a choice among 2^21 challenges"), (1, "no choice")):
    free = []
    for t in SIZES:
        loss = 0.0
        for _ in range(40):
            loss = t * plain_lift(heuristic(k)(loss) * math.sqrt(t))
        free.append(loss)
    show(f"heuristic set, {name}, free reading", free, 4)
    show(f"heuristic set, {name}, 2^64 attempts watched", [watching(t, heuristic(k), -math.log(0.6), range(32, 46, 2)) for t in SIZES], 4)
show("control, 2^24 attempts watched", [watching(t, heuristic(1), -math.log(0.6), range(20, 24), 2.0 ** 24) for t in SIZES], 4)

print("least mean modulus at p >= 0.6:", round((math.sqrt(0.5) - math.sqrt(0.4)) * math.sqrt(TAU) / 0.6, 4), "; Chernoff needs", round(2 * TAU / 160, 4))
print("log2 of 6 times the corrections with room 5, 6, 7:", *(round(math.log2(6 * corrections(r)), 1) for r in (5, 6, 7)))
modulus = (math.sqrt(0.5) - math.sqrt(0.02)) * math.sqrt(TAU)
solved = modulus * math.sqrt(2.1) / WIDTH2
print(f"rounding and linear algebra: modulus {modulus:.4f}, b_E {solved:.7f}, b0 / b_E {B0 / solved:.1f}")
top = math.log(1.02)
show("   local tests", [local_tests(t, solved) for t in SIZES], 6)
show("   free inputs", [free_inputs(t, lambda loss: solved, top) for t in SIZES], 6)
show("   2^64 attempts watched", [watching(t, lambda loss: solved, top, range(44, 58, 2)) for t in SIZES], 6)
