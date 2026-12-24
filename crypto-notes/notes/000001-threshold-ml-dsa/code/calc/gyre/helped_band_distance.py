"""Band opening on helped Gyre's circuit: upper bounds on the mean, over a uniform A, of the distance between the view of one
attempt and its simulation with no key, for offsets in [-511, 512] (proofs/gyre-helped-variants.md, section 4).

Run: python3 helped_band_distance.py

Each number of slots s is a class of its own and takes the smaller of two bounds, by moduli or by squares. Sums over the ideal
are bounded by runs of equal powers and by subrings. Counts, radii and tails are exact integers. Sums over Z_q are doubles:
each value of g is raised by 2^-40 of itself, values under 1/64 are raised to the largest value of their bin, each sum is
raised by 2^-30 of itself, and each logarithm by 2^-20.
"""
import math
from fractions import Fraction
from functools import cache
import numpy as np

q, n, beta, gamma2 = 8380417, 256, 196, 261888
NZ, NR = 1280, 1536
B, v0 = gamma2 - beta - 1, gamma2 - 8
LQ = math.log2(q) - 2.0**-30  # a lower bound, since q^(-5s) is bounded from above
up = lambda x: math.log2(x) + 2.0**-20


def edges(o, w1):
    return max(o + 16 * beta, 16 * (v0 - B) - w1), min(o + q - 16 * beta, 16 * (v0 + B + 1) - w1)


def constants(offsets):
    """The most values outside [lo, hi), the fewest, and whether the order of lo, hi and the cuts is as Lemma 2 uses it."""
    e = 49 * 2**12
    most, fewest, order = 0, q, True
    for o in offsets:
        for w1 in range(16):
            lo, hi = edges(o, w1)
            most, fewest = max(most, lo + q - hi), min(fewest, lo + q - hi)
            order &= 0 < lo < 16 * (gamma2 - e + 1 + v0) - w1 and 16 * (-gamma2 + e + 1 + v0) - w1 < hi <= q
    return most, fewest, order


def high_bits(r):
    """HighBits of FIPS 204 (Algorithms 36 and 37)."""
    r %= q
    low = (r + gamma2 - 1) % (2 * gamma2) - gamma2 + 1
    return 0 if r - low == q - 1 else (r - low) // (2 * gamma2)


def edge_cases(offsets, shift=0):
    """How many accepted values next to lo, hi or a cut leave the lift, change the high bits or get another hint than
    MakeHint gives. A shift moves the cut, as a control."""
    wrong = 0
    for o in offsets:
        for w1 in range(16):
            lo, hi = edges(o, w1)
            for e in (1, 196, 197, 5000, 49 * 2**12, -1, -196, -197, -5000, -49 * 2**12):
                cut = 16 * ((gamma2 if e > 0 else -gamma2 - (w1 == 0)) - e + 1 + v0) - w1 + shift
                for p in {lo, hi - 1, cut - 1, cut}:
                    if lo <= p < hi:
                        r = 2 * gamma2 * w1 + (p + w1) // 16 - v0
                        hint = lo < cut < hi and (p >= cut if e > 0 else p < cut)
                        wrong += not (o <= p - 16 * beta and p + 16 * beta < o + q and high_bits(r - beta) == high_bits(r + beta) == w1
                                      and hint == (high_bits(r + e) != w1))
    return wrong


class Kernel:
    """Upper values of g(x) = |sin(pi W x/q)/(W sin(pi x/q))| for x = 1 .. (q - 1)/2."""

    def __init__(self, W):
        x = np.arange(1, (q - 1) // 2 + 1, dtype=np.int64)
        r = W * x % q
        r = np.minimum(r, q - r)
        g = np.minimum(1.0, np.sin(np.pi * r / q) / (W * np.sin(np.pi * x / q)) * (1 + 2.0**-40))
        self.W, self.beyond = W, np.maximum.accumulate(g[::-1])[::-1]
        low = np.sort(g[g < 1 / 64])
        cuts = np.flatnonzero(np.diff(np.floor(np.log(low) * 1024), append=np.inf))
        self.v = np.concatenate([g[g >= 1 / 64], low[cuts]])
        self.c = np.concatenate([np.ones(int((g >= 1 / 64).sum())), np.diff(cuts, prepend=-1).astype(float)])

    def Z(self, power, floor, k):
        """The sum over Z_q of ((1 - floor) g^power + floor)^k."""
        return (1 + 2 * float(self.c @ ((1 - floor) * self.v**power + floor) ** k)) * (1 + 2.0**-30)


def less_one(x):
    """log2(2^x - 1), from above."""
    return x if x > 40 else up(math.expm1(x * math.log(2)) * (1 + 2.0**-30))


def plus(a, b):
    a, b = max(a, b), min(a, b)
    return a + up(1 + 2.0 ** (b - a))


def radius(s, D):
    """The least r with (D r^2)^D >= q^(2(D - s))."""
    lo, hi = 1, q
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if (D * mid * mid) ** D >= q ** (2 * (D - s)) else (mid + 1, hi)
    return min(lo, (q - 1) // 2)


RADII = {(s, D): radius(s, D) for D in (2, 4, 8, 16, 32, 64) for s in range(1, min(D, 17))}
SPLITS = [j / 20 for j in range(1, 20)]
ETAS = [2.0 ** (-j / 2) for j in range(8, 49)]


def theta_less_one(K, chi, s):
    """log2 of a bound on Theta - 1 for the envelope (1 - chi) g + chi."""
    best = less_one(s * up(K.Z(1, chi, n / s)))
    for (t, D), r in RADII.items():
        if t == s:
            blocks, top = -(-(n // D) // s), up((1 - chi) * K.beyond[r - 1] + chi)
            best = min([best] + [lam * blocks * top + less_one(s * up(K.Z(1, chi, n * (1 - lam) / s))) for lam in SPLITS])
    return best


def moduli(G, chi, H, chi2):
    out = {}
    for s in range(1, 129):
        five, six = 5 * plus(0, theta_less_one(G, chi, s)), theta_less_one(H, chi2, s)
        six = less_one(6 * plus(0, six)) if six > -10 else six + up(6.02)  # (1 + x)^6 - 1 <= 6.02 x for x <= 2^-10
        out[s] = up(math.comb(n, s)) - 5 * s * LQ + five + six
    return out


def squares(G, H, chi1=None):
    """For each s and eta the bound on the mean of G_U^2, without the factor for patterns. chi1 selects stopped attempts."""
    out = {}
    for s in range(32, n + 1):
        k, head = n / s, up(math.comb(n, s)) - 5 * s * LQ
        if chi1 is not None:
            stopped = up((1 - chi1) * G.Z(2, 0, k) + chi1 * q / G.W)
        for a in ETAS:
            f, scale = a / (1 + a), up(1 + a)
            left = NZ * scale + 5 * s * up(G.Z(2, f, k)) if chi1 is None else 5 * s * stopped
            out[s, a] = head + left + NR * scale + 6 * s * up(H.Z(2, f, k))
    return out


def join(few, many, factor):
    """The sum over all classes, the class that leads, the first class that takes squares, and the range of eta."""
    total, per, used = -math.inf, {}, {}
    for s in range(1, n + 1):
        sq, a = min(((many[s, a] + factor[a]) / 2, a) for a in ETAS) if s >= 32 else (math.inf, None)
        per[s] = min(few.get(s, math.inf), sq)
        if per[s] == sq:
            used[s] = a
        total = per[s] if s == 1 else plus(total, per[s])
    return total, max(per, key=per.get), min(used), math.log2(max(used.values())), math.log2(min(used.values()))


def patterns(a):
    """For j with distribution Binomial(1536, a/q): log2 Pr[j > K], and log2 of the mean of eta^(-j) on j <= K."""
    term = [math.comb(NR, j) * a**j * (q - a) ** (NR - j) for j in range(NR + 1)]
    logs = [up(t) - NR * LQ for t in term]
    tail = lambda K: up(sum(term[K + 1:])) - NR * LQ

    def factor(K):
        out = {}
        for al in ETAS:
            w = [logs[j] - j * math.log2(al) for j in range(K + 1)]
            out[al] = max(w) + up(sum(2.0 ** (x - max(w)) for x in w))
        return out
    return tail, factor


kernel = cache(lambda e: Kernel(2**e))


def row(a, b, K0, K1, outside):
    G, H = kernel(a), kernel(b)
    raise_ = 1 + 2.0**-40
    chi, chi2 = (8 * (G.W - 1) + 16 * beta) / q * raise_, (32 * (H.W - 1) + outside) / q * raise_
    chi1, chi0 = 8 * (G.W - 1) / q * raise_, 16 * (H.W - 1) / q * raise_
    opened = join(moduli(G, chi, H, chi2), squares(G, H), {al: -K0 * math.log2(al) for al in ETAS})
    few, many, (tail, factor) = moduli(G, chi1, H, chi0), squares(G, H, chi1), patterns(16 * (H.W - 1))
    stopped = join(few, many, factor(K1))
    e0 = plus(stopped[0], tail(K1))
    e = plus(opened[0] - 1, e0)
    show = lambda x: f"{math.ceil(x * 10) / 10:.1f}" if x < 0 else "empty"
    print(f"{a} {b} | {K0} {K1} | {show(e)} | {show(e0)} | opened {show(opened[0])}, led by s = {opened[1]}, squares from s = {opened[2]},"
          f" eta 2^{opened[3]:g} to 2^{opened[4]:g} | stopped {show(stopped[0])}, led by s = {stopped[1]}, squares from s = {stopped[2]},"
          f" eta 2^{stopped[3]:g} to 2^{stopped[4]:g}, tail {show(tail(K1))}", flush=True)
    return e, e0


wide, narrow = constants(range(-511, 513)), constants(range(-255, 1))
print("values outside [lo, hi): at most", wide[0], "and at least", wide[1], "for offsets -511 to 512; order of lo, hi and cuts holds:", wide[2])
print("edge cases that disagree with FIPS 204:", edge_cases(range(-511, 513)), "(control, with the cut moved by 16:", edge_cases((0,), 16), "of one offset)")
accept = Fraction(q - 16 * beta, q) ** NZ * Fraction(q - wide[1], q) ** NR
print(f"a uniform view is accepted with chance at most {math.ceil(accept * 10**4) / 10**4}; 128 in a row under 2^-300:", accept**128 * 2**300 < 1)
print("7 is no square and no cube modulo q, and 12 divides q - 1, so Z^12 - 7 and Z^18 - 7 are irreducible:",
      pow(7, (q - 1) // 2, q) != 1 and pow(7, (q - 1) // 3, q) != 1 and (q - 1) % 12 == 0)
print("log2 W, log2 W' | K0, K1 | log2 mean eps_b | log2 mean eps_b^0 | parts")
for r in ((15, 13, 120, 170), (15, 12, 90, 120), (14, 13, 105, 132)):
    e, e0 = row(*r, wide[0])
    print(f"  2^64 attempts at eps_b + 2 eps_b^0 + (7/4) 2^-395 each: under 2^{math.ceil(64 + plus(plus(e, e0 + 1), -394))}")
print("controls: offsets -255 to 0 give the constant", narrow[0], "and the first row lies under 2^-200; two rows have no bound")
assert row(15, 13, 120, 145, narrow[0])[0] < -200 and row(13, 13, 80, 100, wide[0])[0] > 0 and row(15, 12, 130, 120, wide[0])[0] > 0
for e in (12, 13, 14, 15):
    K = kernel(e)
    W = K.W
    two, four = K.Z(2, 0, 1) / (q / W), K.Z(2, 0, 2) / (q * (2 * W * W + 1) / (3 * W**3))
    assert 1 <= two < 1.0001 and 1 <= four < 1.0001
print("controls: the sums of g^2 and g^4 lie above their exact values, within 0.01%")
