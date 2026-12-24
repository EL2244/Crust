#!/usr/bin/env python3
"""Error terms, norm bounds, tail cuts and pad bounds of Parts 4 and 5."""

from math import log, log2, sqrt, pi, sin, exp, lgamma, comb
import cmath

p = 2**254 + 45560315531419706090280762371685220353
N, n, mu, unit, s0 = 2**17, 2**11, 129 / 5**64, 5461 * 2**17, 8750
psi = lambda u: (-log(1 - u) - u) / (2 * u * u)


def lemma_s(t, root_f, l, bits):
    """Bound on the norm of z_A, with the bit columns and column 0. Both t and f are divided by 64."""
    tr, Fr, l, x = 64 * t + 0.14, 8 * root_f + 0.1, l + 0.07, bits * log(2)
    return 6 * sqrt(N) + min(
        sqrt(unit * (2 * tr + 2 * (x + 4 * a * a * Fr**2 * psi(2 * a * l)) / a))
        for a in (i / (2000 * l) for i in range(1, 1000))
    )


def clip(bz, ln_M):
    """The offset of mode B's fold, and log2 of the probability of clipping."""
    v = 32 * bz / sqrt(sum(256**t for t in range(6)))
    return v, -pi * ((s0**2 * ln_M / (2 * pi) - v * v / 2) / (s0 * v)) ** 2 / log(2)


def outside(s, j=0, step=1):
    """Mass of D_s on j + step Z beyond 14.6 standard deviations."""
    xs = [x for x in range(-8 * int(s), 8 * int(s)) if (x - j) % step == 0]
    rho = lambda x: exp(-pi * x * x / (s * s))
    return sum(rho(x) for x in xs if abs(x) > 14.6 * s / sqrt(2 * pi)) / sum(map(rho, xs))


print('Part 4')
bz = sqrt(2**42 - 1 + 13 * 2**37)
blocks = [(6.2, 5.4, 1.5), (6.0, 7.0, 1.5), (1.5, 3.35, 1.5)] + 3 * [(2.05, 2.13, 1.35)]
print(
    '  Lemma S6: bound on the norm %.0f against %.0f'
    % (lemma_s(sum(b[0] for b in blocks), sum(sqrt(b[1]) for b in blocks), sum(b[2] for b in blocks), 140), bz)
)
deg = 194 + 33 + 2068 + 90 + 32771 + 6143 + 2047 + 895 + 20484
print(
    "  Theorem C'': degrees %d, log2 error %.3f, log2 of an honest y %.2f, or %.2f in mode B"
    % (deg, log2(2**-135 + 31 * mu + deg / p), log2(32 * sqrt(N) * bz), log2(16 * sqrt(N) * bz))
)
for b_A, k_A in ((764, 1), (560, 16)):  # the digest has block size 556 and loses a factor 2
    cost = -log2(99 * (2 * 2 ** (-0.292 * 556) + k_A * 2 ** (-0.292 * b_A)))
    print(
        '    solvers in strict time, A at block size %d: 1/2 at log2 t = %.1f, log2 at t = 2^27 %.1f'
        % (b_A, cost - 4, 1 + (27 - cost) / 2)
    )
w = (154**-2 + 4250 / s0**2) ** -0.5 / 17
eps = 2.01 * N * (21 * exp(-pi * w * w) + 2 * exp(-pi * 36))
v, c = clip(bz, 0.31)
run = eps + 1.001 * 2**-140 + 4 * 2**c
print(
    "  Theorem H'': width %.3f, log2 smoothing %.2f, |v| %.2f, log2 clipping %.2f, log2 delta_run %.2f,"
    % (w, log2(eps), v, c, log2(run))
)
print('    log2 distance over 16 runs %.2f' % log2(16 * 2 * run))
k = [outside(s0 / sqrt(4161), j, 16) for j in range(16)]
k6, k154 = outside(6), max(outside(154, j, 16) for j in range(16))
ct = N * k6 + 23 * N * k154 + 3.003 * N * max(max(k), exp(0.31) * sum(k) / 16)
print(
    '  tail cuts, log2: width 6 %.2f, width 154 %.2f, k_max %.2f, k_mean %.2f, a run %.2f, a release %.2f'
    % tuple(map(log2, (k6, k154, max(k), sum(k) / 16, ct, 16 * (2 * 2**-137.75 + ct))))
)
bz = sqrt(2**42 - 1 + 5 * 2**37)
print('  with pads: log2 beta %.2f, |v| %.2f, log2 clipping %.2f' % (log2(660 * bz), *clip(bz, 0.281)))
keep, big = (16 / 17) ** 5, p / (2**50 - 2687) ** 5 - 16
print('  Lemma M+: log2 share of large fibers %.1f, log2 factor %.2f' % (log2(big), log2(1 + 16 / 15 * 1280 / 12) / 2))
m = 3300 - 20
few = sum(
    exp(lgamma(m + 1) - lgamma(i + 1) - lgamma(m - i + 1) + i * log(keep) + (m - i) * log(1 - keep)) for i in range(n)
)
print(
    '    log2 Pr[too few columns are kept] %.1f, log2 Pr[some column has six large fibers] %.1f'
    % (log2(few), log2(m * comb(256, 6) * big**6))
)

print('Part 5')
# A word cut to 254 bits has 31 cells uniform on [-128, 127] and one uniform on [0, 63].
cells = 31 * [range(-128, 128)] + [range(64)]
mom = lambda r, e: sum(x**e for x in r) / len(r)
V = sum(mom(r, 2) - mom(r, 1) ** 2 for r in cells) / (32 * 5461)
var_t = 4096 * sum(mom(r, 4) - mom(r, 2) ** 2 for r in cells) / unit**2
mean = [
    n * abs(sum(mom(cells[u % 32], 1) * cmath.exp(1j * pi * e * u / 64) for u in range(64))) ** 2 / unit
    for e in range(1, 64, 2)
]
tM, fM, lM = sum(mean) / 32, sqrt(sum(x * x for x in mean) / 32), max(mean)


def padded(m, t, loss_D, loss_M):
    """(t, f, l) for m padded columns, by Lemma Wh and Markov, and the probability of exceeding them."""
    s1 = 32 * ((2 * m**3 + m) / n**2 + (105 * m**4 + m) / n**3) / loss_D
    s2 = 32 * V**2 * (m * m + m) * (m * fM) ** 2 / n**2 / loss_M
    f = 2 * V * t - m * V * V + (V * (m * s1 / 32) ** 0.25 + 2 * (s2 / 32) ** 0.25 + m * fM) ** 2
    l = V * (1 + s1**0.25) + 2 * s2**0.25 + m * lM
    return t, f, l, loss_D + loss_M + m * var_t / (t - m * (V + tM)) ** 2


print('  V %.5f' % V)
print('  a set: (%.3f, %.3f, %.3f), except with probability %.3f' % padded(2, 1.97, 0.3, 0.06))
t, f, l, loss = padded(8, 7.85, 0.18, 0.03)
print('  the wires: (%.3f, %.3f, %.3f), except with probability %.3f' % (t, f, l, loss))
fixed = 2 * [(7, 6.02, 6.45, 1.84)] + [(2, 1.97, 1.98, 1.17)]
tY, fY, lY = sum(b[1] for b in fixed), sum(sqrt(b[2]) for b in fixed), sum(b[3] for b in fixed)
s3 = 32 * V**2 * (64 * fY**2 + 8 * sum(sqrt(b[0] * b[2]) for b in fixed) ** 2) / n**2 / 0.25
c_op, c_F = s3**0.25 + sqrt(lY * 8 * lM), (8 * s3 / 32) ** 0.25 + sqrt(lY * 8 * tM)
print('  cross block: operator norm %.3f, Frobenius norm %.3f, except with probability 0.25' % (c_op, c_F))
top = (lY + 1.65) / 2 + sqrt((lY - 1.65) ** 2 / 4 + 1.13**2)
z = lemma_s(tY + 7.85, sqrt(fY**2 + 7.90 + 2 * 0.9**2), top, 131)
bz = sqrt(1.05 * 2**42)
c = clip(bz, 0.261)[1]
run = 1.001 * 2**-131 + 2**-132.9 + 4 * 2**c
print('  Theorem 3: squared bound on the norm %.4f against 1.05 (times 2^42), log2 clipping %.2f,' % (z * z / 2**42, c))
print(
    '    log2 delta_run %.3f, log2 of an honest y in mode B %.2f, growth of log2 beta %.3f,'
    % (log2(run), log2(16 * sqrt(N) * bz), log2(1.05) / 2)
)
print('    log2 distance over 200 runs with 140 tries for a pad %.3f' % log2(200 * (2 * 2**-130.6 + 2**-140)))


# Theorem 3(c): the output of one try passes Adm. Its response is z = x + y, where x is fixed before the
# low bytes D0, which are uniform. Z holds D0 and the three stage columns, and D1 = (x + y - D0) / 256.
def gamma_tail(k, loss):
    """Least g with exp(-(g - k - k log(g / k))) <= loss: the Chernoff bound for a sum of k unit exponentials."""
    g = k
    while g - k - k * log(g / k) < -log(loss):
        g *= 1.0005
    return g


def fold_tail(t, root_f, l, loss):
    """Lemma S without column 0: bound on the squared norm of a fold, in units."""
    tr, Fr, l, x = 64 * t + 0.14, 8 * root_f + 0.1, l + 0.07, -log(loss)
    return min(
        2 * tr + 2 * (x + 4 * a * a * Fr**2 * psi(2 * a * l)) / a for a in (i / (2000 * l) for i in range(1, 1000))
    )


def output(t_x, l_x, t_z, d_y, a1=0.2, a2=0.03, a3=0.2, t0=1.012, t3=2.95):
    """(t, f, l) of the seven columns and the loss. t_x, l_x bound x / 256, t_z bounds z / 256, and d_y bounds
    the length of y / 256 at every embedding."""
    m, V0 = 4, mom(range(-128, 128), 2) / 5461
    var0 = N * (mom(range(-128, 128), 4) - mom(range(-128, 128), 2) ** 2) / unit**2
    # All rows share one mean, so at each embedding the means have rank one. A byte's is below fM.
    s1 = 32 * ((2 * m**3 + m) / n**2 + (105 * m**4 + m) / n**3) / a1
    s2 = 32 * V0**2 * (m * m + m) * (m * fM) ** 2 / n**2 / a2
    l_mean, t_mean = 3 * lM + l_half, 3 * tM + 0.25 / 5461
    lZ = V0 * (1 + s1**0.25) + 2 * s2**0.25 + l_mean
    fZ = (
        2 * V0 * t0
        - (V0 - 0.25 / 5461) ** 2
        + 2 * V * t3
        - 3 * V * V
        + (V0 * (m * s1 / 32) ** 0.25 + 2 * (s2 / 32) ** 0.25 + m * fM) ** 2
    )
    lY, fY, trY = 1.17 + l_x, 1.98 + t_x * l_x + 2 * 1.17 * t_x, sqrt(2 * 1.98) + sqrt(t_x * l_x)
    s3 = 32 * V0**2 * (m * m * fY + m * trY**2) / n**2 / a3
    d = d_y + sqrt(lZ) / 256
    c_op = s3**0.25 + sqrt(lY * l_mean) + sqrt(lZ) * d
    c_F = (3 * s3 / 32) ** 0.25 + sqrt(lY * t_mean) + sqrt(lZ) * d
    t1, l1 = (sqrt(t_z) + sqrt(t0) / 256) ** 2, (sqrt(l_x) + d) ** 2
    f = fZ + 1.98 + t1 * l1 + 2 * 1.17 * t1 + 2 * c_F**2
    l = (1.17 + l1 + lZ) / 2 + sqrt((1.17 + l1 - lZ) ** 2 / 4 + c_op**2)
    return t0 + t3 + 1.97 + t1, f, l, a1 + a2 + a3 + var0 / (t0 - V0) ** 2 + 3 * var_t / (t3 - 3 * (V + tM)) ** 2


l_half = n * (0.5 / sin(pi / 128)) ** 2 / unit  # a column whose cells are all 1/2, the mean of a byte
spread = gamma_tail(n, 0.005 / 32) / n  # 2,048 subgaussian rows at each of 32 embeddings
# Mode P: x is the fold of the 31 columns, and y is a column of uniform bytes.
root_f, l, trace = sqrt(fY**2 + 7.90 + 2 * 0.9**2), top + 0.07, 14 * 1.84 + 2 * 1.17 + 8 * 1.65 + 0.07
t_x = fold_tail(tY + 7.85, root_f, top, 0.01) / 256**2
l_x = 128 * l * gamma_tail(trace / l, 0.01 / 32) / 256**2
d_y = (sqrt(spread * 5461.25 / 5461) + sqrt(l_half)) / 256
t_z = (sqrt(t_x) + 128 / sqrt(5461) / 256) ** 2
t, f, l, loss = output(t_x, l_x, t_z, d_y)
print('  Theorem 3(c), mode P: the folded columns have T %.2f, l %.3f' % (trace, top + 0.07))
print('    x / 256 has t %.4f, l %.4f; squared norm %.3f (times 2^42)' % (t_x, l_x, t_z * 256**2 * unit / 2**42))
print(
    '    output (%.3f, %.3f, %.3f) against (6.02, 6.45, 1.84), except with probability %.3f; p_f %.3f'
    % (t, f, l, loss + 0.025, 1 - (1 - loss - 0.025) / 2)
)
tries = next(k for k in range(1, 1000) if k * log2(0.77) <= -128)
print('    log2 Pr[140 tries fail] %.1f; tries for 2^-128: %d' % (140 * log2(0.77), tries))
# Mode B: y has width 1510, and x is the rest of the Gaussian plus the fold of the nine public columns.
var = lambda w2: w2 / (2 * pi * 5461 * 256**2)
g_z, g_y = var(s0**2 + 150**2 * 4250), var(1510**2)
t_pub = fold_tail(1.97, sqrt(1.98), 1.17, 0.01) / 256**2
l_pub = 128 * 1.24 * gamma_tail((2 * 1.17 + 0.07) / 1.24, 0.01 / 32) / 256**2
wide = gamma_tail(N / 2, 0.001) / (N / 2)  # N subgaussian cells
t_z = wide * g_z + 2 * sqrt(2 * log(1000) * g_z * t_pub / N) + t_pub
l_x = (sqrt(spread * (g_z - g_y)) + sqrt(l_pub)) ** 2
t, f, l, loss = output(t_z, l_x, t_z, sqrt(spread * g_y), a1=0.25, a3=0.25, t0=1.011)
print('  Theorem 3(c), mode B: squared norm %.3f (times 2^42)' % (t_z * 256**2 * unit / 2**42))
print('    output (%.3f, %.3f, %.3f), except with probability %.3f' % (t, f, l, loss + 0.035))
