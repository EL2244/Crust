#!/usr/bin/env python3
"""Figures of proofs/adaptive-graupel.md, sections 6 and 7: key generation, the way back, and whole key files.

Run: python3 adaptive-graupel-keys.py
Each line that ends in PASS checks a printed constant. Lines marked control must end in FAIL.
"""
from math import log2, exp, pi, sqrt, comb, erfc, log, prod
import numpy as np

lg = log2
ok = lambda b: 'PASS' if b else 'FAIL'
sm = lambda s: 2 * sum(exp(-2 * pi * pi * s * s * j * j) for j in range(1, 6))
lgtail = lambda x: (-x * x / 2) / log(2) - lg(x * sqrt(2 * pi)) + 1        # log2 of an upper bound on 2 Q(x)
q, PM, L = 8380417, 16476570255361, 2 ** 35.877
QP = [232798721, 234572801, 232207361, 231024641, 236346881, 236938241]
lgQ = sum(lg(p) for p in QP)

print('== Lemma 4: searches for hidden keys, per query, in units of 2^-256 (Q_run = Q_b = 2^64)')
small = 8 * 2.0 ** (64 - 512 + 256) + 2 * 2.0 ** (64 - 640 + 256) + 2.0 ** (-512 + 256)
print('one label a query: 2 + 2^%.1f < 4' % lg(small), ok(2 + small < 4))
print('control, the four labels added (1 + 2 + 1 + 1): 5 + 2^%.1f < 4' % lg(small), ok(5 + small < 4))
print('ln F_tab per run: 2^%.3f < 2^-76.4' % lg(2 ** -76.51 + 2 ** -81.2), ok(2 ** -76.51 + 2 ** -81.2 < 2 ** -76.4))
print('ln F_eng: 2^%.3f < 2^-77.1' % lg(2 ** -77.15 + 2 ** -83.5), ok(2 ** -77.15 + 2 ** -83.5 < 2 ** -77.1))
t = lg(184320) + lgtail(5735 / 319.2654)
print('a seed error above 5735 on exact draws: 2^%.1f < 2^-219' % t, ok(t < -219))

print('== The way back')
shift_o = 1536 * (q / 2 + 4) ** 2 / 2.0 ** 73
rows = [(270, 5.266e7), (270, 5.035e7), (180, 3.791e6), (2474, 3.795e6)]          # moves of digit sums in the static proof
w2 = 2 * 15 * 2.0 ** 68
more = sum(c * ((m + 1) ** 2 - m * m) for c, m in rows) / w2 + 90 * (11265 ** 2 - 11264 ** 2) / 2.0 ** 73
total = 2 ** -12.44 + shift_o + more
print('move of o_0: 2^%.2f; the digits add 2^%.1f; sum 2^%.3f < 2^-12.41' % (lg(shift_o), lg(more), lg(total)), ok(shift_o < 2 ** -18.4 and total < 2 ** -12.41))
l1 = 1536 * q / 2
bad = 2 ** -12.44 + shift_o + 720 * l1 * l1 / w2 + 90 * l1 * l1 / 2.0 ** 73
print('control, digit sums moved by the whole long vector: 2^%.2f < 2^-12.41' % lg(bad), ok(bad < 2 ** -12.41))
print('ln F_sp + ln F_eng: 2^%.3f < 2^-17.8' % lg(2 ** -17.89 + 2 ** -77.1), ok(2 ** -17.89 + 2 ** -77.1 < 2 ** -17.8))
drift = 11900 + 48 * sqrt(128)
print('drift %.1f < 12444; theta_Gamma 2^%.2f < 2^-17.1' % (drift, lg(sqrt(1251) * 12444 / L)), ok(drift < 12444 and sqrt(1251) * 12444 / L < 2 ** -17.1))

print('== Lemma 7: a normal rounding, back to a coset')
s = 2.00172
t = lg(128) + lgtail(30 / s)
print('outside [-30, 30]: 2^%.2f < 2^-159' % t, ok(t < -159))
c2 = 2 ** 60 * 144 / L ** 2 * 0.6253 / (1 - 0.6253) ** 2
print('second derivative of the verdicts %.4f < 0.19; curvature in [%.4f, %.4f]' % (c2, 1 / s ** 2, 1 / s ** 2 + 0.19), ok(c2 < 0.19 and 1 / s ** 2 > 0.2495 and 1 / s ** 2 + 0.19 < 0.44))
rest = lgtail(17 * sqrt(0.2495)) + lg(2.002 / 1.507)
per = 2 * 17 ** 3 * 1.6e-10 / 6 + 2 * 2 ** rest + 2 * sm(1.507) + 2 * sm(s)
print('mass beyond 17: 2^%.1f; factor over 128 coordinates 2^%.6f < 2^0.0001' % (rest, 128 * per / log(2)), ok(rest < -54 and 128 * per / log(2) < 0.0001))


def worst(inner, outer):
    """Largest ratio of the integral over [-inner, inner] to the sum over a coset in [-outer, outer], for parabolas with any peak."""
    best = 0
    for curv in (0.2496, 0.33, 0.4396):
        for peak in np.arange(-60, 60.01, 0.25):
            x = np.linspace(-inner, inner, 24001)
            for c in (0.0, 0.25, 0.5, 0.75):
                pts = np.arange(-outer, outer + 1) + c
                pts = pts[np.abs(pts) <= outer]
                top = min(max(peak, -outer), outer)
                f = lambda y: np.exp(-curv * ((y - peak) ** 2 - (top - peak) ** 2) / 2)
                fx = f(x)
                integral = (fx.sum() - (fx[0] + fx[-1]) / 2) * (x[1] - x[0])
                best = max(best, integral / f(pts).sum())
    return best


each = 2 ** (0.0001 / 128)                                                        # the share of F_4 for one coordinate
r = worst(30, 48)
print('parabolas, [-30, 30] against [-48, 48]: largest ratio %.7f' % r, ok(r < each))
r = worst(30, 28)
print('control, against the cut at 28: largest ratio 2^%.0f' % lg(r), ok(r < each))

print('tails and the abort on the rounding: 2^%.3f < 2^-132.3' % lg(2 ** -132.32 + 2 ** -142), ok(2 ** -132.32 + 2 ** -142 < 2 ** -132.3))
print('== The two bits')
rng = np.random.default_rng(1)
tw = np.exp(1j * pi * np.arange(256) / 256)
om = lambda r: np.exp(2j * pi * np.outer(np.arange(1, r), np.arange(1, r)) / r)      # embeddings of the nontrivial powers of a root of unity
fwd = [om(r) for r in (5, 7, 11)]
bwd = [np.linalg.inv(m) for m in fwd]


def along(ms, z):
    for ax, m in enumerate(ms):
        z = np.moveaxis(np.tensordot(m, z, axes=(1, ax + 1)), 0, ax + 1)
    return z


def norms_of_squares(n):
    u = rng.integers(0, 32, size=(n, 4, 6, 10, 256), dtype=np.uint8)
    z = np.fft.ifft(((u == 0).astype(float) - (u == 1)) * tw, axis=-1)[..., :128] * 256      # one root of X^256 + 1 of each conjugate pair
    z = along(bwd, along(fwd, z) ** 2)
    return np.sqrt((np.abs(z) ** 2).sum(axis=(1, 2, 3, 4)) / 128)


v = np.concatenate([norms_of_squares(20) for _ in range(2000)])
print('norm of the square of the sparse key, 40,000 draws: mean %.0f, deviation %.0f, largest %.0f, against 15000' % (v.mean(), v.std(), v.max()), ok(v.max() < 15000))
lv = np.log(v)
print('no draw fails, so p_nrm < 2^%.1f at 95%%; fits give 2^%.0f (normal) and 2^%.0f (log-normal)' % (lg(3 / 40000), lgtail((15000 - v.mean()) / v.std()) - 1, lgtail((log(15000) - lv.mean()) / lv.std()) - 1))
print('control, against 14000:', ok(v.max() < 14000))
pbit = 1 - 816 / 100000
print('with 816 of 100,000 keys failing the key bit (graupel/keygen.py): p_bit about %.4f' % pbit)

print('== bits lost on one advantage of 2^-128, one key generation')
pkey, F1, F3, F4, F5 = 0.9924, exp(2 ** -5.42), 2 ** 0.115, 2 ** 0.0001, 2 ** 1.21
Fsp, Fsh, Fbk = exp(2 ** -17.9), exp(640 * 2 ** -12.44 + 2 ** -74), exp(640 * 2 ** -12.41 + 2 ** -17.8)
x = 2.0 ** -128
sign = lambda z=0, core=0: (F1 * (z + F3 * (F4 * core) ** (449 / 450))) ** (1 - 1 / 4096)
there = lambda w: Fsp * (Fsh * w) ** (639 / 640)
back = lambda T, table=0, core=0: 2 ** 0.0002 / pbit * (table + (2 ** -13 + 2 ** -20) * core + (Fbk * core / T) ** (639 / 640))
loss = lambda y: 128 + lg(y)
tab = exp(2 ** 64 * 2 ** -76.4)
print('static: MLWE %.2f, SelfTargetMSIS %.2f, table %.2f, lock %.2f, generator %.2f' % tuple(loss(there(w)) for w in (sign(core=x / pkey), sign(core=F5 * x / pkey), sign(z=x), sign(z=5 * x), sign(z=60 * x))))
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100), (128, 128)]:
    a = [loss(tab * T * there(w)) for w in (sign(core=x / pkey), sign(core=F5 * x / pkey), sign(z=x), sign(z=5 * x), sign(z=60 * x))]
    b = [loss(tab * T * there(w)) for w in (sign(core=back(T, core=x / pkey)), sign(core=back(T, core=F5 * x / pkey)), sign(z=x, core=back(T, table=x)))]
    print('%d of %d: (a) MLWE %.2f, SelfTargetMSIS %.2f, table %.2f; (b) %.2f, %.2f, %.2f; both: lock %.2f, generator %.2f' % (T, N, a[0], a[1], a[2], b[0], b[1], b[2], a[3], a[4]))
e = (639 / 640) ** 2 * (449 / 450) * (4095 / 4096)
print('power left on T in (b): %.4f < 0.006' % (1 - e), ok(1 - e < 0.006))
proved = lambda T, core: back(T, core=core) + 2 ** 0.0002 / pbit * (1 / 39 - 2 ** -13) * core      # p_nrm at the rate 1/39
for name, core in [('MLWE', x / pkey), ('SelfTargetMSIS', F5 * x / pkey)]:
    print('(b) over static at p_nrm = 1/39, %s: ' % name + ', '.join('%.2f' % (loss(tab * T * there(sign(core=proved(T, core)))) - loss(there(sign(core=core)))) for T in (2, 17, 67, 128)) + ' at T = 2, 17, 67, 128')
for name, first, second in [('RLWE', 3, 3), ('MLWE_38', 1, 1), ('MLWE_6', 32, 32)]:
    print('factor on %s in (b), over T, at 2^-128: %.1f' % (name, first + there(sign(core=back(1, core=second * x))) / x))
print('factor on the table in (b), over its factor in (a): %.2f' % (there(sign(z=x, core=back(1, table=x))) / there(sign(z=x))))


def floor(T, Qh, part, mlwe=0.0):
    core = mlwe / pkey + 2.0 ** -199
    if part == 'b':
        core = 2.0 ** -199 + Qh * 2.0 ** -256 + 2 ** -158.9 + 2 ** 0.0002 / pbit * (2 ** -132.3 + 2 ** -13 * mlwe / pkey + (Fbk * (2 ** -161.7 + mlwe / pkey / T)) ** (639 / 640))
    e0 = 2 ** -130.9 + Qh * Qh * 2.0 ** -511 + 2 ** -250.9 + Qh * (2.0 ** -256 + 2.0 ** -315) + 2.0 ** -183
    e1 = Qh * (2.0 ** -256 + 2.0 ** -316) + Qh * Qh * 2.0 ** -513 + 2 ** -256.9 + 2 ** -136.7
    chan = 2 ** (38 - 174.8) + Qh * 2.0 ** -254 + Qh * Qh * 2.0 ** -513 + 2.0 ** -146
    return lg(chan + tab * T * (2 ** -130.7 + 2 ** -161.7 + 2 ** -130.16 + there(2 ** -135.4 + e0 + sign(z=e1, core=core))))


for Qh, name in ((1.0, 'few queries'), (2.0 ** 128, 'Q_h = 2^128')):
    for part in 'ab':
        print('all advantages zero, %s, part (%s): ' % (name, part) + ', '.join('2^%.1f' % floor(T, Qh, part) for T in (2, 17, 67)) + ' at T = 2, 17, 67')
print('Q_h = 2^128 and MLWE at 2^-128, T = 17: (a) 2^%.1f, (b) 2^%.1f' % (floor(17, 2.0 ** 128, 'a', x), floor(17, 2.0 ** 128, 'b', x)))
print('Proposition E: uniform samples have a short key with chance 2^%.0f' % ((95 - 3 * lgQ) * 15360), ok((95 - 3 * lgQ) * 15360 < -6e6))

print('== Lemma 9: one vector of weights')


def peak(dens):
    """Largest chance that the sum of wt_k / nu_k takes one value modulo 1, for uniform bytes wt_k."""
    m = int(np.lcm.reduce(dens))
    d = np.zeros(m)
    d[0] = 1
    for nu in dens:
        one = np.zeros(m)
        np.add.at(one, (np.arange(-128, 128) * (m // nu)) % m, 1 / 256)
        d = np.fft.irfft(np.fft.rfft(d) * np.fft.rfft(one), m)
    return m, d.max()


for dens in [(255, 253, 7), (129, 130, 131), (2, 3, 5, 7, 11, 13, 17), (16, 27, 25, 7), (128, 243, 5), (253, 255, 128)]:
    m, p = peak(dens)
    print('denominators %s, common multiple %d: chance 2^%.2f < 2^-9' % (dens, m, lg(p)), ok(m > 2 ** 16 and p < 2 ** -9))
m, p = peak((14, 35))
print('control, denominators (14, 35), common multiple %d, which the premise bars: 2^%.2f <= 2^-8' % (m, lg(p)), ok(p <= 2 ** -8))
print('six primes multiply to %d, seven to %d, against 65536' % (prod([2, 3, 5, 7, 11, 13]), prod([2, 3, 5, 7, 11, 13, 17])), ok(30030 <= 65536 < 510510))
halves = lambda b: lg(27) + 1.5 * lg(19712) + 3 * b - 2 * lgQ
print('2^102 + 2^16 * 42200 < 2^102.01; bad halves 2^%.3f a coordinate, 2^%.0f in all' % (halves(102.01), 15360 * halves(102.01)), ok(2 ** 102 + 2 ** 16 * 42200 < 2 ** 102.01 and halves(102.01) < -1.435 and 15360 * 1.435 > 22000))
print('control, B = 2^103: 2^%.2f a coordinate < 1' % halves(103), ok(halves(103) < 0))

print('== Table 4: g = min(N - T, T - 1); log2 of the sets, of the test K5, of the resharing term over Q_h; five claims; the static lemma')
p = lg(min(QP))
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100), (65, 128)]:
    g = min(N - T, T - 1)
    k = lg(comb(N, g))
    print('%d of %d: g %d, %.2f, %.2f, %.2f; %.1f; %.1f; times T: %.1f, %.1f' % (T, N, g, k, k - 277.8, k - 320, k - 5 * p, k - 237.7, k - 277.8 + lg(T), k - 320 + lg(T)))
print('ten claims: 2^%.2f < 2^-277.8' % (-10 * p), ok(-10 * p < -277.8))
