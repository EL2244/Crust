#!/usr/bin/env python3
# python3 calc/security/ladder-moulin-tracked-stock.py   (from code/)
# The figures of proofs/moulin-tracked-stock-key.md: the key test, edges of the key mask, several honest dithers, losses and costs.
# The last part bounds and samples the exact key test on the lopsided key (proofs/moulin-tracked.md, section 1), at the caps of Table 1 of specs/moulin-tracked.md.
import itertools
from math import comb, log2, exp, sqrt, factorial, gcd, pi
import numpy as np

q = 8380417
P = 240 * q * 2**13 + 1
cap0, cap1 = 181888, 3184000000

def second_moment(n, s2, m4, flip=False):
    """Exact E[T^2] for T = sum of squares of coefficients 1 .. n/2 - 1 of s s*, for independent symmetric coefficients."""
    M = comb(n, 2) - n // 2
    share = n * (n - 2) * (n - 3)
    total = M * m4**2 + share * m4 * s2**2 + (M * M - M - share) * s2**4
    b = np.arange(n)
    k4, g4, k2, g2 = [], [], [], []
    for j in range(1, n // 2):
        a = (b + j) % n
        sg = np.where(b + j < n, 1, 1 if flip else -1)
        i1, i2 = np.meshgrid(b, b, indexing="ij")
        v = np.sort(np.stack([b[i1], a[i1], b[i2], a[i2]]), axis=0)
        s = sg[i1] * sg[i2]
        rep = (v[0] == v[1]) | (v[1] == v[2]) | (v[2] == v[3])
        far = ~rep
        k4.append(((v[0] * n + v[1]) * n + v[2])[far] * n + v[3][far]); g4.append(s[far])
        for k in range(n):                                   # the two edges that meet at k, in both orders
            lo, hi = sorted(((k - j) % n, (k + j) % n))
            k2.append((lo * n + hi, k)); g2.append(2 * int(sg[(k - j) % n]) * int(sg[k]))
    _, inv = np.unique(np.concatenate(k4), return_inverse=True)
    c4 = np.bincount(inv, weights=np.concatenate(g4))
    total += s2**4 * float((c4**2).sum())
    ends, mids = {}, {}
    for (e, k), g in zip(k2, g2):
        ends[e] = ends.get(e, 0) + g; mids[e, k] = mids.get((e, k), 0) + g
    return total + s2**4 * sum(x * x for x in ends.values()) + (m4 * s2**2 - s2**4) * sum(x * x for x in mids.values())

def brute(n):
    t = 0
    for s in itertools.product((-1, 0, 1), repeat=n):
        T = sum(sum(s[k] * s[(k + j) % n] * (1 if k + j < n else -1) for k in range(n))**2 for j in range(1, n // 2))
        t += T * T
    return t / 3**n

print("control, E[T^2] on 8 trits: formula %.4f, enumeration %.4f, formula with a wrong sign %.4f" % (second_moment(8, 2 / 3, 2 / 3), brute(8), second_moment(8, 2 / 3, 2 / 3, True)))

s2, m4 = 60 / 9, 708 / 9
v = 256 * s2**2
W2, W4 = 5 + 6 * 16**2, 5 + 6 * 16**4
varT = second_moment(256, s2, m4) - (127 * v)**2
mean, var = 127 * W2 * v, W4 * varT + 2 * 127 * (W2**2 - W4) * v**2
cantelli = var / (var + (cap1 - mean)**2)

def tail0(bound):
    n = 1 << 19
    one = np.zeros(n); six = np.zeros(n)
    for a in range(-4, 5): one[a * a] += 1 / 9; six[16 * a * a] += 1 / 9
    d = np.fft.irfft(np.fft.rfft(one)**1280 * np.fft.rfft(six)**1536, n)
    return float(d[bound + 1:].sum())

rng = np.random.default_rng(1); tw = np.exp(1j * pi * np.arange(256) / 256); S = []; ok = 0; n = 1000000
for _ in range(n // 2000):
    s = rng.integers(-4, 5, (2000, 11, 256))
    f = np.abs(np.fft.fft(s * tw, axis=2))**2
    g = np.rint((np.fft.ifft(f[:, :5].sum(1) + 16 * f[:, 5:].sum(1), axis=1) * tw.conj()).real)
    x = (g[:, 1:128]**2).sum(1); S.append(x); ok += int(((g[:, 0] <= cap0) & (x <= cap1)).sum())
S = np.concatenate(S)
print("second statistic: mean %.4g (sampled %.4g), deviation %.4g (sampled %.4g)" % (mean, S.mean(), sqrt(var), S.std()))
fail_proved, fail_sampled = tail0(cap0) + cantelli, 1 - ok / n
print("a key fails the test: first bit %.5f, second at most %.4f, both at most %.4f; sampled %.4f" % (tail0(cap0), cantelli, fail_proved, fail_sampled))

J = 13
markov = (127 * (W2 * v + 256 * s2 * 64 * J) + 256 * 256 * comb(J, 2) * J) / cap1
c0 = 1 - markov - tail0(cap0 - 256 * J)
print("with up to 13 coefficients fixed: second bit fails with at most %.3f, first %.3f, so a key passes with at least %.3f" % (markov, tail0(cap0 - 256 * J), c0))
c0 = 0.17
print("2,000 tries fail: 2^%.1f; an edge in a run: 2^%.2f; 14 or more mask values near an end: 2^%.1f" % (2000 * log2(1 - c0), log2(2816 * 8 / 2**34), 14 * log2(2816 * 16 / 2**34) - log2(factorial(14))))

both = lambda w: 2 * sum(w(m) for m in range(1, 9))          # 16 mask values near an end admit at least 1 .. 8 values each
x = 2816 * both(lambda m: 9 / m) / 2**34
many = (exp(x) - 1 - x) / c0
print("weights: sum of 9/m over the values near an end %.1f; two or more such values 2^%.1f; one edge at most %.1f" % (both(lambda m: 9 / m), log2(many), 9 / c0))
def edge(delta):
    return 2816 * both(lambda m: 1 / max(m / 9 - delta, c0 * m / 9)) / 2**34 + many
kap = {}
for name, d in (("proved", 0.104), ("sampled", 0.0095)):
    assert d >= (fail_proved if name == "proved" else fail_sampled)
    kap[name] = 1 / (1 - d) + edge(d)
    print("%s: failure at most %.4f, F %.4f, edge term 2^%.1f, kappa %.4f (%.3f bit)" % (name, d, 1 / (1 - d), log2(edge(d)), kap[name], log2(kap[name])))

# toy for the lemma on the mask: two trits, masks on 6 values, a test that refuses s = (1, 1) and (-1, -1)
Wd, keys = 6, list(itertools.product((-1, 0, 1), repeat=2)); K = [s for s in keys if abs(sum(s)) < 2]
box = lambda w: [s for s in keys if all(0 <= w[i] - s[i] < Wd for i in range(2))]
def toy(more):
    masks = list(itertools.product(range(Wd), repeat=2))
    boxes = {(k, so): box((so[0] + k[0], so[1] + k[1])) for k in masks for so in K}
    u = {x: 9 / len([s for s in b if s in K]) for x, b in boxes.items()}
    F, d, c = 9 / len(K), 1 - len(K) / 9, min(9 / u[x] / len(b) for x, b in boxes.items())
    def weight(k):                                           # the lemma's three cases, from the mask alone
        iota = [] if more is None else [min(x, Wd - 1 - x) + 1 + more for x in k if min(x, Wd - 1 - x) < 2]
        return F if not iota else 1 / max(iota[0] / 3 - d, c * iota[0] / 3) if len(iota) == 1 else 9 / (c * iota[0] * iota[1])
    Z = sum(map(weight, masks)) / Wd**2
    return max(u[k, so] * Z / weight(k) for k in masks for so in K), Z      # the key may depend on the mask in any way
print("toy mask: largest ratio %.3f against the normalizer %.3f; controls, iota + 1 %.3f against %.3f, no weights %.3f against %.3f" % (*toy(0), *toy(1), *toy(None)))
assert toy(0)[0] <= toy(0)[1] + 1e-9 and toy(1)[0] > toy(1)[1] and toy(None)[0] > toy(None)[1]

# toy for the lemma on several dithers: q = 17, P = 103, g = 1, widths 1.5 P
def dithers(sj):
    qq, PP, L, sh, x = 17, 103, 3, 1.5, 29
    def table(sig):
        e = np.arange(-int(12 * sig * PP), int(12 * sig * PP) + 1); w = np.exp(-e**2 / (2 * (sig * PP)**2)) if sig else np.ones(1)
        T = np.zeros((PP, PP, qq))
        for p in range(PP):
            rs = (-qq * p - e + PP // 2) % PP - PP // 2
            np.add.at(T[p], (rs + PP // 2, ((qq * p + e + rs) // PP) % qq), w / w.sum())
        return T
    A, B = table(sj), table(sh)
    B = B[(L * x - np.arange(PP)) % PP]
    Jt = np.einsum("pay,pbz->aybz", A, B, optimize=True) / PP
    r = np.arange(PP) - PP // 2; sig = sqrt(sj**2 + sh**2); worst = 0
    for y in range(qq):
        for Y in range(qq):
            c = qq * L * x / PP + (r[:, None] + r[None, :]) / PP
            ideal = sum(np.exp(-(Y + qq * k - c)**2 / (2 * sig**2)) for k in range(-6, 8)) / (sig * sqrt(2 * pi) * PP * PP * qq)
            worst = max(worst, float(np.abs(Jt[:, y, :, (Y - y) % qq] / ideal - 1).max()))
    return worst
print("toy dithers: largest relative gap under 1e-9: %s; control with no dither at the second party %.0f" % (dithers(1.5) < 1e-9, dithers(0)))
print("real sizes: width over spacing at least 2^%.2f; factor exponent 2^%.1f at T = 128" % (log2(1544 * P / q / sqrt(2)), log2(128 * 97 * 2**58 * 38 / 30) - 87.4))

def chain(bits, steps):
    for factor, order, inside in steps:
        bits = (bits - log2(factor)) * (1 - 1 / order) if inside else bits * (1 - 1 / order) - log2(factor)
    return bits
old = lambda b, F, G: chain(b - log2(F * G), [(1.06, 512, 0), (exp(0.014), 8192, 1), (exp(0.09), 512, 1)]) - G * log2(1 + 2**-18.4) * 511 / 512
new = lambda b, k, G: chain(b - log2(k * G), [(1.0581, 512, 0), (exp(0.09), 512, 1)])
print("control, tracked Moulin's loss at 2^-207 with the factor 1.03 on the key: %.2f" % (207 - old(207, 1.03, 1)))
for b in (128, 192):
    print("loss at 2^-%d, one key generation: lopsided %.2f; stock %.2f (sampled), %.2f (proved); at the release %.2f more" % (b, b - old(b, 1.064, 1), b - new(b, kap["sampled"], 1), b - new(b, kap["proved"], 1), -log2(1 - 0.607)))
for lg in (10, 20, 23, 28):
    print("  loss at 2^-128 beyond log2 G, G = 2^%d: lopsided %.1f (first form), %.2f (second form), stock %.1f" % (lg, 128 - old(128, 1.064, 2**lg) - lg, 128 - old(128, 1.064, 1), 128 - new(128, kap["proved"], 2**lg) - lg))
Qs, N, Qh = 97 * 2**58, 128, 2.0**128; Qr = Qs / 30 + 2**40
one = None
for lg in (0, 20, 28, 32, 40):
    G = 2**lg
    out = Qr * 2**-125.6 + G * 2**-126 + N * G * 2**-100.3 + 2 * Qh * 2**-224 + (6 * N + 12) * Qh * 2**-256 + 2**-80
    inn = 3 * Qs / P**3 + Qr * (2**-127 + 1 / P**3) + 2 * N * G * 2**-127 + 2**-80 + 2**-132.9 + G * 2**-200 + G * G * 2.0**-255
    f = lambda extra: min(0, log2(out + 2**(min(0, (log2(inn) + 0.09 / np.log(2) + extra) * 511 / 512))))
    one = f(0) if one is None else one
    print("residual term at G = 2^%d, on the lopsided key's counts: first form 2^%.1f, second form 2^%.1f, the stock key's proof 2^%.1f" % (lg, f(G * log2(1 + 2**-18.4)), min(0, one + lg), f(0)))

print("group key: factor on the core after U started key generations, three forms")
for lg in (0, 15, 20, 25, 32, 40):
    U = 2**lg
    for name, d in (("proved", 0.104), ("sampled", 0.0095)):
        a, b = log2(1 / (1 - d)) + U * 2816 * log2(1 + 8 / 2**34), log2(1 / (1 - d) + U * edge(d))
        print("  U = 2^%d, %s: %.2f, %.2f and %.2f bits" % (lg, name, a, b, log2(53 + U * many)))
g = lambda b, k, C, outer: b - chain(b - log2(k), [(C, 1680, 0), (1, outer, 1)])
print("group key, loss at 2^-128 and 2^60 attempts: lopsided %.2f; stock %.2f (sampled), %.2f (proved)" % (g(128, 1.064, 1.06, 2**12.9), g(128, kap["sampled"], 1.041, 2**20), g(128, kap["proved"], 1.041, 2**20)))

def pmax(var, lo, hi):
    U = 6 * var
    return exp(1.5 * 2**31 / U) / (1 - exp(-3 * 2**42 / U)) * (exp(-lo / U) - exp(-hi / U))
print("largest chance of a pass, at most: small set %.4f (control, 0.607 printed), large set %.4f (0.546), 18 directions %.4f" % (
    pmax(472433829120, 1341888974713, 10705314658420), pmax(472433829120, 1608560234020, 10207528307714), pmax(477308375200, 1348691429588, 10692616742653)))
print("attempts per signature: T, stock key, lopsided key in the same steps")
for T, st, lop in ((3, 1.73, 1.57), (17, 1.76, 1.60), (67, 1.99, 1.86), (128, 2.83, 2.32)):  # the listed values of calc/moulin/rates.out
    print("  %d: %.2f, %.2f; ratio %.2f" % (T, st, lop, st / lop))

# The lopsided key: a coefficient is half a sum of signed weights (specs/moulin-signing.md, appendix).
laws = [np.array(list(itertools.product((1, -1), repeat=len(w)))) @ w // 2 for w in ((1, 2, 4, 8, 15), (1, 1, 2, 2))]
v = [256 * float((x**2).mean())**2 for x in laws]
varT = [second_moment(256, float((x**2).mean()), float((x**4).mean())) - (127 * y)**2 for x, y in zip(laws, v)]
rng, keys = np.random.default_rng(2), 200000
drawn = []
for _ in range(keys // 2000):
    f = [(np.abs(np.fft.fft(rng.choice(x, (2000, k, 256)) * tw, axis=2))**2).sum(1) for x, k in zip(laws, (5, 6))]
    drawn.append([np.rint((np.fft.ifft(y, axis=1) * tw.conj()).real[:, :128]).astype(np.int32) for y in f])
parts = [np.concatenate([d[i] for d in drawn]).astype(float) for i in (0, 1)]
print("lopsided key, exact test: g1, g2 | second statistic: mean, deviation (sampled) | first bit fails, second at most, F at most | refused among %d keys, error, F" % keys)
for g1, g2, c0, c1 in ((3, 20, 2.560e6, 3.88e11), (4, 20, 3.281e6, 6.25e11), (4, 24, 4.001e6, 9.22e11), (5, 30, 6.251e6, 2.25e12)):
    S1, S2 = 5 * g1**4 * v[0] + 6 * g2**4 * v[1], 5 * (g1**4 * v[0])**2 + 6 * (g2**4 * v[1])**2
    mean, var = 127 * S1, 5 * g1**8 * varT[0] + 6 * g2**8 * varT[1] + 2 * 127 * (S1 * S1 - S2)
    d, n = gcd(g1, g2), 1 << 23
    mass = [np.fft.rfft(np.bincount((g // d * x)**2, minlength=n) / len(x)) for g, x in zip((g1, g2), laws)]
    first, second = float(np.fft.irfft(mass[0]**1280 * mass[1]**1536, n)[int(c0 / d**2) + 1:].sum()), var / (var + (c1 - mean)**2)
    G = g1**2 * parts[0] + g2**2 * parts[1]; x = (G[:, 1:]**2).sum(1); out = 1 - float(((G[:, 0] <= c0) & (x <= c1)).mean())
    print("  %d, %d | %.4g, %.4g (%.4g, %.4g) | %.4f, %.4f, %.4f | %.4f, %.4f, %.4f" % (g1, g2, mean, sqrt(var), x.mean(), x.std(), first, second, 1 / (1 - first - second), out, sqrt(out * (1 - out) / keys), 1 / (1 - out)))
    assert abs(x.mean() / mean - 1) < 0.002 and abs(x.std() / sqrt(var) - 1) < 0.01 and out < first + second
    assert abs(x.std() / sqrt(var - 2 * 127 * (S1 * S1 - S2)) - 1) > 0.01   # control: the deviation with no cross terms misses the draws
