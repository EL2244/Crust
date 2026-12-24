#!/usr/bin/env python3
"""Recomputes the block sizes and refusal bounds of Appendix C, and the spare tries of Appendix F."""
import cmath, os, sys
from math import ceil, exp, lgamma, log, log2, pi, sqrt
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import sis_block_l2

p = 2**254 + 45560315531419706090280762371685220353
n, N = 2**11, 2**17  # rows and entries of a column
u = 5461 * N         # the unit: about the squared norm of a column of uniform bytes
BZ2_BASE, BZ2 = 2**42 - 1 + 13 * 2**37, 2**42 - 1 + 2**37

print('Key A: log2 radius; block size at rank 4, at rank 3, and after the modulus switch of Lemma M+')
for name, c, b2 in [('no pads', 660, BZ2_BASE), ('pads', 660, BZ2), ('no pads, Pf and Bal', 244.6, BZ2_BASE),
                    ('pads, Pf and Bal', 244.6, BZ2), ('capped, Pf and Bal', 199.3, BZ2)]:
    r = c * sqrt(b2)
    print(f'  {name}: {log2(r):.2f};', sis_block_l2(256, N, p, r), sis_block_l2(192, N, p, r),
          sis_block_l2(1280, 64 * 3250, 2**50 - 2687, r * 2**3.42))


# Column pads. A block of columns is a triple of upper bounds on (t, f, l).
def add(*blocks):
    return sum(b[0] for b in blocks), sum(sqrt(b[1]) for b in blocks)**2, sum(b[2] for b in blocks)


def words(k):
    """Any columns that hold k nonzero words."""
    t = k * 32 * 128**2 / u
    return t, 32 * t * t, 32 * t


def perturb(b, d, a):
    """Lemma Pt."""
    return (sqrt(b[0]) + a)**2, (b[1]**.25 + sqrt(a * d))**4, (sqrt(b[2]) + d)**2


def lemma_s(tr, fr, l, x):
    """A squared norm that the fold exceeds with probability at most e^-x."""
    psi = lambda y: (-log(1 - y) - y) / (2 * y * y)
    return min(2 * (tr + (x + 4 * a * a * fr * fr * psi(2 * a * l)) / a) for a in (i / (400 * l) for i in range(1, 200)))


# A padded word without its carry has 31 uniform bytes and a top digit of 6 uniform bits.
DIGITS = 31 * [range(-128, 128)] + [range(64)]
moment = lambda r, k: sum(x**k for x in r) / len(r)
V = sum(moment(r, 2) - moment(r, 1)**2 for r in DIGITS) / 32 / 5461  # its variance, and that of a byte
V_BYTE = 5461.25 / 5461
T_WORD, T_BYTE = sum(moment(r, 2) for r in DIGITS) / 32 / 5461, 5461.5 / 5461
VAR = 32 * (moment(DIGITS[0], 4) - moment(DIGITS[0], 2)**2)          # bounds the variance of a word's squared norm
MEANS = [2 * n / u * abs(sum(moment(r, 1) * cmath.exp(1j * pi * w * j / 64) for j, r in enumerate(DIGITS)))**2
         for w in range(1, 64, 2)]                                   # the mean column at each embedding
carry = lambda m: sqrt(4 * m / (64 * 5461))


def trace(m, mean, loss):
    """t of m padded columns, by the fourth moment of a sum of 4-wise independent words."""
    return mean + sqrt(2 * n * m * VAR) / u * (3.01 / loss)**.25


def cross(m, k, f, v, loss):
    """Lemma Wh and Markov: the sum over w of tr (CC*)^2, for m padded columns against k fixed ones."""
    return 32 * v * v * (m * m + m * k) * f / n**2 / loss


def padded(m, v, gram_loss, mean_loss, trace_loss):
    """m padded columns without their carries, scaled up to variance v. Fails with the sum of the losses."""
    s1 = 32 * ((2 * m**3 + m) / n**2 + (105 * m**4 + m) / n**3) / gram_loss
    f_mean, l_mean = (m * v / V)**2 * sum(x * x for x in MEANS) / 32, m * v / V * max(MEANS)
    s2 = cross(m, 1, f_mean, v, mean_loss)
    t = v / V * trace(m, m * T_WORD, trace_loss)
    h = v * (m * s1 / 32)**.25 + 2 * (s2 / 32)**.25 + sqrt(f_mean)   # rms distance of the Gram matrix from vI
    return t, 2 * v * t - m * v * v + h * h, v * (1 + s1**.25) + 2 * s2**.25 + l_mean


def beside(Y, k, W, m, v, loss):
    """k fixed columns Y with m padded columns W, which are nearly orthogonal to them."""
    s3, mean = cross(m, k, Y[1], v, loss), sqrt(Y[2] * m * v / V * max(MEANS))
    op, fro = s3**.25 + mean, (min(m, k) * s3 / 32)**.25 + mean
    return Y[0] + W[0], Y[1] + W[1] + 2 * fro * fro, (Y[2] + W[2]) / 2 + sqrt((Y[2] - W[2])**2 / 4 + op * op)


up = lambda x, k=2: ceil(x * 10**k) / 10**k                          # bounds are rounded up, and used as printed
show = lambda b: '(%.2f, %.2f, %.2f)' % tuple(up(x) for x in b)
ADM, SI = (4.2, 5.0, 1.84 + 2e-6), (2.05, 2.2, 1.8 + 2e-6)           # with the margin of Lemma FM(b)

print('Lemma R1, except with probability 0.09 + 0.31')
W = padded(8, V, .06, .02, .01)
for name, Y in [('(a)', add(ADM, ADM, words(128))), ('(b)', add(ADM, SI, SI, words(1)))]:
    t, f, l = perturb(beside(Y, 16, W, 8, V, .31), carry(8), carry(8))
    z = sqrt(u * lemma_s(64 * t + .14, sqrt(64 * f) + .1, 1.0127 * l + .07, 140 * log(2))) + 6 * sqrt(N)
    print(f'  shape {name}: 24 columns within {show((t, f, l))}, Z^2 <= {z * z / 2**42:.4f} x 2^42')

print('Lemma R2: each bound, and the probability allowed for its failure')
W = tuple(up(x) for x in perturb(padded(8, V, .03, .009, .001), carry(8), carry(8)))
print('  own columns, 0.04:', show(W))
t, f, l = add(ADM, ADM, (6.6, 6.6 * 13.2, 13.2), W)
norm2 = up(u * lemma_s(64 * t + .14, sqrt(64 * f) + .1, l + .07, log(1 / .011)) / 2**42, 3)
print(f"  |z'|^2, 0.011: {norm2:.3f} x 2^42")
# At one embedding, a block is (trace, largest eigenvalue). A pair of set columns under SI has trace up to 3.6.
at_w = [(5 * ADM[2], ADM[2]), (5 * ADM[2], ADM[2]), (13.2 + SI[2], 13.2), (8 * W[2], W[2]), (.07, .07)]
top = lemma_s(64 * sum(a for a, _ in at_w), 32 * sum(sqrt(2 * a * b) for a, b in at_w), 32 * sum(b for _, b in at_w), log(32 / .029))
top = up(top / 256**2, 3)
print(f"  l(z'/256), 0.029: {top:.3f}")


def wide(R, s=8.3e-4):
    """Chernoff bound on one entry of z' beyond 32,512, in a row whose fixed bytes have squared norm R."""
    mgf = lambda r: log(sum(exp((s * x)**2) for x in r) / len(r))
    return 2 * exp(s * s * (R + 7 * 64) + 16 * (31 * mgf(DIGITS[0]) + mgf(range(1, 65))) - s * 32512)


FULL = 16 * 64 * 128**2                                              # by convexity the worst rows are full or empty
share = (2 * ADM[0] + 6.6) * u / (n * FULL)
too_wide = up(N * (share * wide(FULL) + (1 - share) * wide(0)), 3)
print(f'  probability of an entry beyond 32,512: {too_wide:.3f}')
t0 = norm2 * 2**42 / 256**2 / u
_, f, l = beside((t0, t0 * top, top), 1, padded(4, V_BYTE, .14, .03, .01), 4, V_BYTE, .06)
out = perturb((t0 + trace(4, 3 * T_WORD + T_BYTE, .01), f, l), carry(3), carry(3))
print('  output, 0.25:', show(perturb(out, sqrt(64 / 5461), sqrt(1 / 5461))))


def short(m, k, fail):
    """The probability that m tries hold fewer than k successes."""
    term = lambda j: exp(lgamma(m + 1) - lgamma(j + 1) - lgamma(m - j + 1) + j * log(1 - fail) + (m - j) * log(fail))
    return sum(term(j) for j in range(min(k, m + 1)))


def spare(k, fail, bits=136):
    """The least r such that k + r tries hold k successes, except with probability 2^-bits."""
    lo, hi = 0, 2 * k + 1000
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if short(k + mid, k, fail) <= 2**-bits else (mid + 1, hi)
    return lo


# The challenge cap: the law of the squared norm of 64 coefficients uniform on -2, ..., 2.
law = [1.] + 256 * [0.]
for _ in range(64):
    law = [.2 * law[i] + .4 * (law[i - 1] if i >= 1 else 0) + .4 * (law[i - 4] if i >= 4 else 0) for i in range(257)]
missed = 1 - sum(law[:171])**31
print(f'One of 31 challenges has squared norm above 170 with probability {missed:.4f}')

print('Failure of one try; log2 of the failure of 320; tries per step in the limit; spare tries r(n)')
one_try = up(.04 + .04 + too_wide + 2**-26 + .25, 3)
for fail in (one_try, up(one_try + missed, 3)):
    print(f'  {fail}; {320 * log2(fail):.1f}; {1 / (1 - fail):.2f};', {k: spare(k, fail) for k in (3, 7, 18, 40, 130, 400)})

for fail in (one_try, up(one_try + missed, 3)):
    print(f'Appendix F (retries), Section 4, at {fail}: log2 of the probability that a round overruns 1, 2, 4, 10 s')
    for ms in (60, 95, 400):
        print(f'  {ms} ms per step:', ' '.join(f'{log2(short(max(1000 * s // ms - 2, 0), 3, fail)):.1f}' for s in (1, 2, 4, 10)))
    print('  2 s at 60 ms, with 6 and 18 padded steps:', ' '.join(f'{log2(short(2000 // 60 - 2, k, fail)):.1f}' for k in (6, 18)))
    print(f'  delay at 60 ms for 2^-136: {(5 + spare(3, fail)) * .06:.1f} s')
    for bits in (40, 136):
        print(f'  tries per step for 2^-{bits}:', {k: round(1 + spare(k, fail, bits) / k, 1) for k in (40, 1000, 4000, 10**5)})

# Test SI on a full set, in a model: the entries are independent Gaussians with the variance of a uniform word's digits.
# Then t is a chi-square sum, and each of the 64 eigenvalues costs n (x - 1 - log x) to raise by a factor x. That cost
# is convex in x^2 for x < 2, so the cheapest way to raise f raises all of them alike.
rate = lambda x: (x - 1 - log(x)) / log(2)
print('A full set under SI in a Gaussian model: log2 of the probability of missing each cap')
print(f'  t: {-N * rate(2.05 / (2 * T_WORD)):.0f}, f: {-64 * n * rate(sqrt(2.2 / 2) / T_WORD / sqrt(1 + 2 / n)):.0f}, '
      f'l: {6 - n * rate(1.8 / (V * (1 + n**-.5)**2 + 2 * max(MEANS))):.0f}')
