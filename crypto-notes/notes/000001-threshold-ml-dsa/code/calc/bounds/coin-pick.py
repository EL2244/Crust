"""Numbers for proofs/lower-bounds/coin-pick.md: one coin in two sets, for Glaze's own draw, test and pick, on row 142.

Run:  python3 coin-pick.py      prints the figures and checks each one as a bound, beside controls that must fail
"""
from math import ceil, comb, erfc, exp, log, log2, pi, sqrt

import numpy as np
from scipy.stats import chi2

P, Q_MOD, P_SHORT = 240 * 2**13 * 8380417 + 1, 8380417, 2**20 - 3
UNIT = log(2) / (3 * 2**37)
T, N, M, TAU, SPREAD = 17, 25, 9, 60, 54.9
B, M1, LEVEL, WINDOW, CHAIN, BLOCK = 0.05981, 125, 2.320, 3.5, 13, 10
DEV1, DEV2, DEV0, RHO1, RHO2, ALPHA1, REST = 105000, 25500, 60000, 0.7, 0.45, 84.2, 3.035
R1, SHARE, RIPPLE = 2.0**-14, 0.185, 2.0**-40.5
failed = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        failed.append(name)


def moment(s, b, w):
    """The logarithm of E exp(s times a dithered uncut score)."""
    c_w = 257 / 2 * log(1 + w) - b * b / (2 * (1 + w))
    return s * c_w - 257 / 2 * log(1 + s * w) + s * s * b * b / (2 * (1 + s * w)) + s * (s - 1) * R1**2 / 2


print("1. The score")
t = 2**21 * UNIT * M1
tp = t / (1 + t)
v_1 = B * B / (1 + t) ** 3 + 257 * tp * tp / 2 + R1**2
v_2 = B * B + 257 * t * t / 2 + R1**2
V = v_1 + v_2
mean = B * B * (2 + t) / (2 * (1 + t) ** 2) + 257 * t * tp / 2 + R1**2
h = 0.01
first = lambda s: (moment(s + h, B, t) - moment(s - h, B, t)) / (2 * h)
second = lambda s: (moment(s + h, B, t) - 2 * moment(s, B, t) + moment(s - h, B, t)) / h**2
print("   t %.4e; variance on a release %.4e, in world 2 %.4e; V over 2 B^2 %.4f; the mean of o %.5e" % (t, v_1, v_2, V / (2 * B * B), mean))
check("E e^score is 1", abs(moment(1, B, t)) < 1e-12)
check("the mean and V are those of the moments, under the tilt and without it", abs((first(1) - first(0)) / mean - 1) < 1e-6 and abs((second(1) + second(0)) / V - 1) < 1e-6)
check("the mean and V of the plain score miss them (control)", abs((B * B + R1**2) / mean - 1) > 1e-3 and abs(2 * (B * B + R1**2) / V - 1) > 1e-3)
check("V is under 1.007 times 2 B^2", V < 1.007 * 2 * B * B)

print("2. The distance of a release from the tilted draw")
ends = [sqrt(chi2.ppf(2.0**-78, 257)), sqrt(chi2.isf(2.0**-78, 257))]


def gaps(n, b, w, level, chain):
    """Chernoff bounds for n signers, base 2; the chance of the window; the sum of all gaps over it."""
    best = lambda f, top: min(n * f(s)[0] - s * f(s)[1] for s in range(1, top)) / log(2)
    below = best(lambda s: (moment(1 + s, b, w), level), 200)
    above = best(lambda s: (moment(-s, b, w), chain * log(2) - level - WINDOW), 200) - chain
    tail = max(best(lambda s: (moment(s, b, w), 11), 400), best(lambda s: (moment(-s, b, w), 11), 400)) + 1
    cut = chi2.cdf((ends[0] * sqrt(1 + w) + b) ** 2, 257) + chi2.sf((ends[1] * sqrt(1 + w) - b) ** 2, 257)
    rate = 0.999997 * (exp(-level) - exp(-level - WINDOW))
    factors = (n + 1) * (2.0**-67.8 + 4 * 2.0**-109 + 16 * 2.0**-95 + 2.0**-172) + 2.0**-279
    gap = (1.0041 * exp(-level) * (2.0**below + n * cut) + 2.0**above + 2.0**tail) / rate + factors
    return below, log2(cut), above, tail, rate, gap


below, cut, above, tail, rate, gap = gaps(T, B, t, LEVEL, CHAIN)
distance = lambda g: RIPPLE / (1 - RIPPLE) + 2 * g + 2.0**-46 + 2.0**-85 + 2.0**-94
per = distance(gap)
wrap = log2(2 * 1792) - (P_SHORT / 2 - TAU * 130) ** 2 / (2 * DEV1**2 / T) / log(2)
wrap_q = log2(2 * 2048) - (Q_MOD / 2 - TAU * 130 - 2046) ** 2 / (2 * DEV0**2 / T) / log(2)
print("   ends %.2f, %.2f; under the tilt a total over the level 2^%.2f, a radius beyond the ends 2^%.2f; the terms past the chain 2^%.1f; a total past 11 nats 2^%.0f" % (*ends, below, cut, above, tail))
print("   in the window %.5f; an entry of z past p'/2 2^%.1f, of Z past q/2 2^%.0f; all gaps 2^%.1f; distance 2^%.3f" % (rate, wrap, wrap_q, log2(gap), log2(per)))
check("2^-62, 2^-75, 2^-127 and 2^-1300", below < -62 and cut < -75 and above < -127 and tail < -1300)
check("the window takes over 0.0953", rate * (1 - 2.0**-40) > 0.0953)
check("an entry of z or Z wraps with chance under 2^-280, at entries of s - x up to 130", wrap < -281 and wrap_q < -281)
check("at entries up to 6,000 it does not (control)", log2(2 * 1792) - (P_SHORT / 2 - TAU * 6000) ** 2 / (2 * DEV1**2 / T) / log(2) > -60)
check("the gaps sum to under 2^-60", gap < 2.0**-60)
check("the distance is under 2^-40.4, with the cut, the fresh values and failed proofs", per < 2.0**-40.4)
check("a proof fails with chance under 2^-164, and some proof with chance under 2^-94", 2.0**-165 + 2.0**-169.9 + 2.0**-185 + (1 - 1 / 7.4) ** 4096 + 2 * exp(-1024) < 2.0**-164 and 34 * 2.0 ** (64 - 164) < 2.0**-94)
check("a cut score stays under 4 nats, and two with their dithers under P/2", B * ends[1] + t * ends[1] ** 2 / 2 + 257 / 2 * t + B * B < 4 and 2 * 4.4 < P * UNIT / 2)
check("the window is 11.4 nats from the far term, and 11 from a second copy", P * UNIT / 2 - WINDOW / 2 - log(2) > 11.4 and P * UNIT + LEVEL - CHAIN * log(2) > 11 and P * UNIT - LEVEL - WINDOW > 11)
check("fresh values cost under 2^-85 at 2^100 queries", 105 * 2.0 ** (64 + 100 - 256) + 2.0**-311 + 2.0 ** (75 + 100 - 512) + 2.0 ** (71 + 100 - 384) < 2.0**-85)

print("3. Challenges")
rng = np.random.default_rng(1)
twist = np.exp(1j * pi * np.arange(256) / 256)
fwd = lambda a: np.fft.fft(a * twist, axis=-1)
back = lambda a: (np.fft.ifft(a, axis=-1) / twist).real


def draw(n, tau=TAU):
    c = np.zeros((n, 256))
    np.put_along_axis(c, np.argsort(rng.random((n, 256)), axis=1)[:, :tau], rng.choice([-1.0, 1.0], (n, tau)), axis=1)
    return c


def admit(cs, tau=TAU, spread=SPREAD):
    return np.mean((np.abs(cs) ** 2 - tau) ** 2, axis=-1) <= spread**2


def off(tau, spread, q=2**17):
    """The chance that the divisor leaves 3% of tau q at some root."""
    return 128 * (exp(-(0.03 * tau) ** 2 * q / (2 * (tau**2 + spread**2))) + exp(-(0.03 * tau) ** 2 * q / (2 * spread**2 + 2 * tau**2 * 0.03 * tau / 3)))


for tau, spread in ((60, 54.9),):
    autos = []
    for _ in range(20):
        cs = fwd(draw(10000, tau))
        autos.append(back(np.abs(cs[admit(cs, tau, spread)]) ** 2))
    autos = np.concatenate(autos)
    share = len(autos) / 200000
    low = share - sqrt(40 * log(2) / 400000)
    print("   weight %d: admissible share %.4f of 200000, at least %.4f but with chance 2^-40; mean of c c* off place 0 at most %.3f; a divisor off by 3%% 2^%.1f" % (tau, share, low, np.abs(autos.mean(0)[1:]).max(), log2(off(tau, spread))))
    check("the share is over 0.185, and the mean of c c* is the weight within the noise of the sample", low > SHARE and np.abs(autos.mean(0)[1:]).max() < 0.1 and abs(autos[:, 0] - tau).max() < 1e-6)
    check("the divisor leaves its range with chance under 2^-39, and costs under 1/Q", off(tau, spread) < 2.0**-39 and spread**2 / tau**2 / 0.97 < 1)
side = sqrt(2 * TAU * (TAU - 1) / 255 / SHARE) + 0.031 * sqrt(TAU**2 + SPREAD**2)
print("   the factor on a length %.2f" % side)
check("14.8, and a map of norm under 0.031", side < 14.8 and 0.03 / 0.97 < 0.031)

print("4. Counts on row 142")
var = DEV2**2 / T
key = [sqrt(N * (8 + ALPHA1 * r**2 / M**2 + 1 / 12)) for r in (RHO1, RHO2)]
rest = [sqrt(REST) * r for r in (RHO1, RHO2)]
wide = [sqrt(k * k + x * x) for k, x in zip(key, rest)]
past = lambda places, entry, dev: places * erfc(entry / dev / sqrt(2))
far = lambda entry, length, dev: past(1792, entry, dev) + 7 * chi2.sf((length / dev) ** 2, 256)
miss = far(80, 270, wide[1]) + far(4, 15, rest[1]) + past(1792, 130, wide[0]) + past(2048, 130, wide[1])
print("   deviations of the key %.2f, %.2f, of the rest %.3f, %.3f; a key misses the five sizes with chance %.4f (normal entries)" % (*key, *rest, miss))
check("under 1%", miss < 0.01)
a, b = TAU * 80 + 14.8 * 270, TAU * 4 + 14.8 * 15
on_rest = (1 + t) ** 2 * (var * (V + 2 * tp * tp) + a * a * V / TAU) + b * b / TAU + 4 * t * a * b / TAU
on_key = var * (1 + 2 * t + (1 + t) ** 2 * (V + 2 * tp * tp)) + (b * b + (1 + t) ** 2 * a * a * V + 2 * (1 + 2 * t) * a * b) / TAU
plain = (var * 2 * B * B, var * (1 + 2 * B * B))
group = [ceil(32.1 * x / TAU) for x in (on_rest, on_key)]
print("   variance times 60 Q: rest %.4e (%.4f of the normal model), key %.4e (%.4f)" % (on_rest, on_rest / plain[0], on_key, on_key / plain[1]))
print("   releases in 21 groups: rest %d = 2^%.3f, key 2^%.3f" % (21 * group[0], log2(21 * group[0]), log2(21 * group[1])))
check("factors under 1.057 and 1.005", on_rest / plain[0] < 1.057 and on_key / plain[1] < 1.005)
check("2^21.7 and 2^28.7 releases hold the groups, each of over 2^17", 21 * group[0] < 2**21.7 and 21 * group[1] < 2**28.7 and min(group) > 2**17)
bias = 2.0**-53 * (2 + t) * DEV0 / sqrt(T) / sqrt(0.97 * TAU)
relative = 2.0**-50 + 2.0**-53 * max(1 / V + 1 / sqrt(V), ((2 + t) ** 2 + 2 * (2 + t)) / sqrt(V))
print("   the means lie under 2^%.1f; the errors of Lemma 2 move a variance by a relative 2^%.1f" % (log2(bias), log2(relative)))
check("2^-41 and 2^-44", bias < 2.0**-41 and relative < 2.0**-44)
medians = lambda p, places: places * sum(comb(21, i) * p**i * (1 - p) ** (21 - i) for i in range(11, 22))
one = 4 / 32.1 * (1 + 2 / 2**17) + 4 * 2.0**-80 + 2.0**-39
singular = 256 * 1.001 / Q_MOD
lost = medians(0.1247, 1792) + 2.0 ** (28.7 - 40.4) + 2.0**-14.9
print("   a group errs with chance %.5f; at 0.1247 some median errs with chance %.6f, and the attack fails with chance %.5f" % (one, medians(0.1247, 1792), lost))
check("0.1247, 0.02141, 2^-14.9 and 0.0218", one < 0.1247 and medians(0.1247, 1792) < 0.02141 and singular < 2.0**-14.9 and 0.02141 + 2.0**-11.7 + 2.0**-14.9 < 0.0218)
check("a chance of 1/8 for a group, or 2^21.6 releases, gives no such bound (control)", medians(1 / 8, 1792) + 2.0**-11.7 > 0.022 and medians(4 * on_rest / TAU / (2**21.6 / 21), 1792) > 0.022)
void = (1 - SHARE) ** 1024
blocks = lambda p, size: 1 / (1 - (1 - p) ** size)
each = blocks(0.0953 * (1 - void) / 256, BLOCK) / (1 - void)
print("   a void pick 2^%.0f; blocks for a release %.2f on a plain pick, %.2f on any; coins 2^%.3f and 2^%.3f; pools 2^%.2f" % (log2(void), each, blocks(0.0953, BLOCK), log2(2**21.7 * 2700), log2(2**28.7 * 2700), 40.1 - log2(49150)))
check("270 and 1.6 blocks, 2^33.1 and 2^40.1 coins, 2^24.5 pools", each < 270 and blocks(0.0953, BLOCK) < 1.6 and 2**21.7 * 2700 < 2**33.1 and 2**28.7 * 2700 < 2**40.1 and round(40.1 - log2(49150), 1) == 24.5)
check("a release takes under 2^17 attempts of each world, and a partner is void with chance under 2^-300", 2700 + 2**16 < 2**17 and void < 2.0**-300)
check("eight more worlds keep the distance under 2^-40.4", RIPPLE / (1 - RIPPLE) + 2 * (gap + 8 * 2.0**-67) + (2701 + 8 * 2**16 / (1 - void)) / 2.0**64 + 2.0**-94 + 2.0**-147 < 2.0**-40.4)
price = 0.021 * 34 * 2.0**64 / (9 * 2.0**72)
programs = exp(2.0**-11) * 0.0218 ** (1 - 2.0**-14) + 2.0**-139
print("   programs cost 2^%.1f nat, and the attack then fails with chance %.5f" % (log2(price), programs))
check("2^-11 nat, 2^-139 and 0.022", price < 2.0**-11 and 34 * 2.0 ** (64 - 209) + exp(-2**11 / 5) + 2.0**-900 < 2.0**-139 and programs < 0.022)

print("5. All picks, on a model of the low bits")
G6, RAD = 4092, (DEV2 * 24 // 10) >> 6


def picks(n, offsets):
    """Steps 5 to 7 of the rule on 1,024 fresh challenges. The low bits are uniform, or the best of some draws by the nearness to edges, and row 0 is centred."""
    t0 = fwd(rng.integers(-64, 65, (8, 256)).astype(float))
    acc = np.zeros(256)
    for _ in range(n):
        lo = rng.integers(-G6, G6, (offsets, 8, 256)).astype(float)
        lo[:, 0] /= 4
        lo = lo[np.argmin((np.maximum(RAD - (G6 - np.abs(lo)), 0) ** 2).sum((1, 2)))]
        flat = lo.ravel()
        near = np.argsort(-np.abs(flat))[:10]
        cs = fwd(draw(1024))
        idx = np.flatnonzero(admit(cs))
        y = flat + back(cs[idx, None, :] * t0).reshape(len(idx), -1)
        bits = (idx[:, None] >> np.arange(10)) & 1
        y[:, near] -= 2 * G6 * bits * np.where(flat[near] >= 0, 1, -1)
        g = G6 - np.abs(y)
        cost = np.maximum(RAD - np.abs(g), 0) ** 2
        acc += np.abs(cs[idx[np.argmin(np.where(g >= 0, cost, 2 * RAD**2 - cost).sum(1))]]) ** 2
    return np.mean(TAU * n / acc), acc.min() / (TAU * n)


found = [picks(800, j) for j in (1, 64)]
print("   mean over roots of 60 over the mean of |c|^2, and the least mean over 60: %.3f, %.2f with no steering; %.3f, %.2f on the best of 64" % (*found[0], *found[1]))
check("the factor is under 1.01 on both", max(f[0] for f in found) < 1.01)
print("%s" % ("all checks pass" if not failed else "some checks do not pass"))
raise SystemExit(1 if failed else 0)
