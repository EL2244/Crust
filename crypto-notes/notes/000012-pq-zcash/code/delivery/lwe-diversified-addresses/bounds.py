#!/usr/bin/env python3
"""The constants in the page's lemmas, its evaluated bounds, and the estimates of Appendices K and M. Powers of two are printed as exponents."""

from math import comb, erfc, exp, floor, lgamma, log, log2, pi, sqrt
from mpmath import mp, mpf

mp.prec = 200
two = mpf(2)


def lg(x):
    return float(mp.log(x, 2))


print('Assumptions (Section C)')
for name, n, sigma in ('L34, L35', 768, 23), ('L24, L25', 512, 29), ('L24a', 512, 19):
    w = sigma * sqrt(2 * pi)
    print(
        f'  {name}: alpha q {w / 16:.2f}, width {w:.1f}, over 2 sqrt(n) {w / 2 / sqrt(n):.2f}, least deviation for the guide {floor(2 * sqrt(n / 2 / pi)) + 1}'
    )

print('Gaussian sets (Lemmas 2, 6 to 9, Theorem D)')
print(f'  exp(-2 pi^2 sigma^2): {-2 * pi ** 2 * 529 / log(2):.0f} at sigma 23, {-2 * pi ** 2 * 841 / log(2):.0f} at 29')
q = 65537
for name, ks, kr, eta in ('L34', 3, 4, 2), ('L35', 3, 5, 3), ('L24', 2, 4, 2):
    zeros = floor(256 * log(32 * eta) / log(q))
    per = kr * log2(4 * eta + 1) + ks * log2(9 + 4 * eta) - 16 * ks
    mass = [comb(2 * eta, i) / 4**eta for i in range(2 * eta + 1)]
    cut = two**64 * (kr * (mpf(256 * ks) / q) ** 50 + (mpf(256) / (q - 1)) ** 50)
    print(
        f'  {name}: zero slots {zeros}, exponent per slot {per:.2f}, not spread {per * (256 - zeros) + 256:.1f}, '
        f'p* {256 * kr * log2(max(mass)):.1f}, p_col {256 * kr * log2(sum(m * m for m in mass)):.1f}'
    )
    print(
        f'    samples per row {1 / (1 - 256 * ks / q):.4f} and per wallet {ks / (1 - 256 / (q - 1)):.3f}, loops cut off {lg(cut):.1f}, '
        f'loss in Lemma 8 {(1 - 1 / q) ** (-256 * kr * (ks + 1)):.4f}, density of the dither {(q / (q - 1)) ** (256 * kr):.4f}'
    )
print(f'  patterns {16 * comb(256, 4)}; (59!!)^(1/30) = {exp((lgamma(61) - lgamma(31) - 30 * log(2)) / 30):.1f}')
print(f'  scalar samples on one secret at 2^64 wallets and addresses: {log2((1.012 * 5 + 3.02) * 256) + 64:.1f}')

print('D87 (Lemmas 11 to 14, Theorem 3)')
q, v1, v2 = 8380417, 196, 196 * 37 * 226
print(
    f'  N xi at w = 12.6: {lg(4096 * mpf(2.1) * mp.exp(-2 * mp.pi ** 2 * mpf("12.6"))):.2f}; at w = 7252/226, for 1792 values: {lg(1792 * mpf(2.1) * mp.exp(-2 * mp.pi ** 2 * 7252 / 226)):.1f}'
)
print(f'  W / 2^512: {17 * log2(q) - 512:.2f} for q^17, {168 * log2(5) - 512:.2f} for 5^168')
big, small = sqrt(867) * two ** ((64 - 245) / 2), sqrt(23) * two ** ((64 - 245) / 2)
print(
    f'  tilting: {lg(big):.2f} and {lg(small):.2f}, together {lg(2 * big + 2 * small):.2f}; the 3584 sums x + 6x\': {log2(3584) - 151.506:.3f}'
)
pi0 = 1 / v1
pi1 = pi0 + 512 * 140 / v2
print(
    f'  bad keys {lg(128 * mpf(10) ** 14 * mp.exp(-126)):.3f}; 1 - 14 pi_1 = {1 - 14 * pi1:.4f}; least variance given the hint {1 / pi1:.1f}; '
    f'least variance along a coordinate {1 / (1 / 182 + 1024 / (v2 * (1 - 14 * pi1) * (1 - 14 * pi0))):.2f}'
)
print(
    f'  zero slots {floor(256 * log(64) / log(q))}; window {log2(16377 / q):.4f}, at 7 x 190 coefficients {1330 * log2(16377 / q):.0f}; 9^1792 {1792 * log2(9):.1f}; 5^-1792 {-1792 * log2(5):.1f}'
)
print(
    f'  Theorem 3: factor {7 * (3.3 + 1.01):.2f}, error {lg(7 * (two ** -138.55 + two ** -190 + two ** -344)):.2f}; deviation of the address error {sqrt(3584 * 2 * v1 + v2):.0f}'
)

print(
    'Bounds at 2^64 wallets, addresses and payments, 2^128 calls to Dec and one payment per label (Sections D, G, Appendices J, K)'
)
n = two**64
SETS = (
    ('L34', -278.6, None),
    ('L35', -204.3, None),
    ('L24', -205.8, None),
    ('D87', -227, -128.2),
    ('D87s', -181, -128.2),
    ('D87q', -336, -128.2),
)


def privacy(Q, delta, beta, drawn, field=0):
    eps = (
        2 * n * two**-193 + two**-254
        if beta is None
        else 2 * n * two**beta + n * (two**-135.7 + two**-139.6) + two**-84
    )
    return 2 * (
        eps
        + (Q + n) * drawn * two**delta
        + ((Q + n) * n + n * n + (Q + n) * n) / two**256
        + (Q + n) * two**-247
        + field
    )


def reach(f):
    lo, hi = 0.0, 200.0
    for _ in range(60):
        lo, hi = ((lo + hi) / 2, hi) if f(two ** ((lo + hi) / 2)) < 1 else (lo, (lo + hi) / 2)
    return lo


for name, delta, beta in SETS:
    for owners, drawn in ('fixed', n), ('adaptive', n * n):
        print(
            f'  {name}, {owners} owners: privacy {lg(privacy(0, delta, beta, drawn)):.1f} at Q = 0, {lg(privacy(n * n, delta, beta, drawn)):.1f} at 2^128, '
            f'1 at {reach(lambda Q: privacy(Q, delta, beta, drawn)):.1f}; failure term {lg(n * drawn) + delta:.1f} at Q = 0, {lg(drawn) + delta:.1f} per query'
        )
    print(
        f'  {name}, lost payments: 1 at {(1 - delta) / 2:.1f} (one key held), {(1 - delta - 64) / 2:.1f} (2^64 keys), {(log2(3) - delta) / 3:.1f} (chosen key)'
    )
print(
    f'  D87: ideal distributions {lg(n * two ** -139.6 + two ** -84):.1f}, bad keys {65 - 128.2:.1f}, last term of Theorem 3 {64 - 135.7:.1f}; losses {log2(31.2) + 64:.1f} (key), 129 (sender)'
)


def hidden(Q):
    return 2 * n * n * two**-192 + (Q + n) * n * two ** (7 - 192) + (Q + 2 * n) * n * two**-255


print(
    f'  L34t: privacy {lg(privacy(0, -278.6, None, n * n, hidden(0))):.1f} at Q = 0, and {lg(2 * (hidden(1) - hidden(0))):.1f} more per query; '
    f'2^129/128! {129 - lgamma(129) / log(2):.1f}'
)
print(f'  at D* = 2^70, per query, in 2 Delta_k: {71 - 278.6:.1f} (L34), {71 - 204.3:.1f} (L35)')

print(
    '  the two bounds on lost payments of delivery-kem-quantum.md, 8 Q^2 sqrt(delta) and 12 Q^2 delta^(1/3), reach 1 at: '
    + '; '.join(
        f'{(-delta / 2 - 3) / 2:.1f} and {(-delta / 3 - log2(12)) / 2:.1f} ({name})'
        for name, delta, _ in (SETS[0], SETS[3])
    )
)

print('Module-LWE terms, with an advantage taken as time over the core-SVP cost (Sections D, H, Appendix J)')
key, snd = {'L34': 937, 'L35': 937, 'L24': 623, 'D87': 863}, {'L34': 624, 'L35': 860, 'L24': 632, 'D87': 863}
for name in snd:
    c = 1 if name == 'D87' else 1.09
    k = 2 * 31.2 * n if name == 'D87' else 2
    cost = 0.292 * snd[name]
    print(
        f'  {name}: sender cost {cost:.1f}, factor {lg(4 * c * n * n):.1f}, 1 at time {cost - lg(4 * c * n * n):.1f}; '
        f'{cost - lg(4 * c * two ** 80):.1f} at D = n_1 = 2^40; {cost - lg(4 * c * n):.1f} with payees fixed; key side 1 at time {0.292 * key[name] - lg(k):.1f}'
    )
print(
    f'  quantum, advantage Q^2 over the cost: key side 1 at {0.265 * 937 / 2:.1f}; rooted term at D = n_1 = 1: '
    + ', '.join(f'{(0.265 * snd[name] - log2(4 * 1.09)) / 3:.1f} ({name})' for name in ('L34', 'L35'))
)
price = {}
for line in open('../../shared/lattice_prices.out').readlines()[1:]:
    f = line[44:].split()
    price[line[:44].strip()] = float(f[2]), float(f[4])
l34, l35, d87, mk = (price[x] for x in ('L34, sender side', 'L35, sender side', 'ML-DSA-87, and D87', 'ML-KEM-1024'))
print(
    '  dual and hybrid attacks, below the primal cost: '
    + ', '.join(f'{0.292 * snd[x] - p[0]:.1f} ({x})' for x, p in (('L34', l34), ('L35', l35), ('D87', d87)))
)
print(
    '  in the two models of lattice_prices.out: '
    + '; '.join(
        f'{x} {p[0] - r[0]:+.1f} and {p[1] - r[1]:+.1f}'
        for x, p, r in (
            ('L35 over ML-KEM-1024', l35, mk),
            ('L35 over ML-DSA-87', l35, d87),
            ('D87 over ML-KEM-1024', d87, mk),
        )
    )
)

print('A server with the check field, at the times per key for 65,536 keys in time.out (Appendix K)')
print(
    f'  10^6 wallets at 100 payments a second: {1e8 * 0.73e-6:.0f} cores (AVX-512), {1e8 * 1.39e-6:.0f} cores (AVX2); '
    f'keys {206045 / 65536:.1f} GB; pairs of keys {comb(10 ** 6, 2):.1e}'
)

print('Lemma 18, with p* = -1448 and p_col = -1915')
for keys in 64, 256:
    b, c = 256 + 2 * (keys + 128 + 247) - 1, keys + 247 + 256 + 128 + 511
    print(f'  2^{keys} keys: (b) pairs {b}, error {b - 1915}; (c) pairs {c}, error {c - 1915}')
print(
    f'  (d) {1024 - 1448} by p*, {1023 - 1915} by p_col, and {247 + 256 + 128 + 1023 - 1915} over all 2^{247 + 256 + 128} triples'
)

print('Bytes')
for name, c in ('L34, L35', 1488), ('D87', 2384), ('wrapped ML-KEM-1024', 1616):
    print(
        f'  {name}: {c + 168} per payment; GB a day at 1, 100 and 50,000 payments a second: '
        + ', '.join(f'{(c + 168) * 86400 * r / 1e9:.4g}' for r in (1, 100, 50000))
    )

print('Other routes (Appendix M)')
q, sigma = 3329, 2.3
dev = sqrt(
    2048 * sigma**2 + 1 + 1024 * sigma**2 * 0.385 + (q / 32) ** 2 / 12
)  # 0.385: rounding 3329 residues to 11 bits
print(
    f'  ML-KEM-1024 with key deviation {sigma}: noise {dev:.0f}, failure {log2(256 * erfc(832 / dev / sqrt(2))):.1f}; deviation for the guide {64 / sqrt(2 * pi):.1f}'
)
print(f'  key-shaped errors at ML-KEM-1024: noise {sqrt(1024 * 2048) / q:.2f} q; ratio of the moduli {8380417 / q:.0f}')
q = 8380417
for name, k, var, period in ('ML-DSA-87', 7, 2, 5), ('ML-DSA-65', 5, 20 / 3, 9):
    s = (
        period / 5
    ) ** 2  # the kernel's variances grow with the square of the period, and v_2 also with the key's variance
    f = 512 * k * var * v1 * s + v2 * s * var / 2
    print(
        f'  on {name}: noise {sqrt(256 * k * var * (f + (q / 2048) ** 2 / 12 + (q / 1024) ** 2 / 12 + var) + (q / 16) ** 2 / 12) / q:.3f} q'
    )
wide = q ** (7 / 15)
print(
    f'  leftover hash: width {wide:.0f} against {14 * sqrt(2 * pi):.0f}, noise {sqrt(3584 * 3584 * 2) * wide / sqrt(2 * pi) / q:.2f} q; coefficients published {log2(1792) + 64:.1f}'
)
print(f'  margin for Gaussian flooding {(log2(1792) + 64) / 2:.1f}; for one address, sqrt(1792) = {sqrt(1792):.1f}')
