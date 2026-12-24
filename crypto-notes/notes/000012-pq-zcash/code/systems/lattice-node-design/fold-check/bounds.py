#!/usr/bin/env python3
"""The numbers in Appendix G, Section 3: degrees, errors, ranges, and the terms of the hiding bound."""
from math import ceil, exp, log2, pi, sin, sqrt

p = 2**254 + 45560315531419706090280762371685220353
N, K, BZ2 = 2**17, 31, 2**42 - 1 + 2**37
bz = sqrt(BZ2)

print('Degrees in step 3')
for name, lanes, keccak, mu in (('Poseidon variant, with the cap', 7, 0, 5**-64), ('Poseidon variant, no cap', 7, 0, 129 * 5**-64),
                                ('standard variant', 18, 144, 129 * 5**-64)):
    d = {'rho': (92 + 40 + lanes - 1) + 63, 'row sumcheck': 11 * 3, 'g, alpha, tau\'': 19 + 6 + 2047, 'gate sumcheck': 15 * 6,
         'gamma, tau': 3 + 2**15 - 1, 'links': 6143, 'shortness test': 2047, 'bits': 128 * 6 + 2 * 55,
         'set identities': (6 + 2 * 8191) + 2 + 4095, 'Keccak rows': keccak}
    total = sum(d.values())
    print(f'  {name}:', ' + '.join(map(str, d.values())), f'= {total}')
    print(f'    log2 of 31 mu {log2(K * mu):.2f}, of the degrees over p {log2(total / p):.2f}, of the error {log2(2**-135 + K * mu + total / p):.3f}')

print('Binding')
print(f'  operator norm of a difference < {4 / sin(pi / 128):.2f}; log2 of 652 b_z {log2(652 * bz):.2f}, of 660 b_z {log2(660 * bz):.2f}')
print(f'  squared norm of a difference of capped challenges <= {4 * 170}, against 27^2 = {27**2}')
print(f'  log2 of a packed difference of digests < {log2(2**80 * (1 + 2**81 + 2**162)):.1f}')
T = p // 5**96
print(f'  floor(p / 5^96) = {T} = 2^{log2(T):.2f}; log2 Pr[a word of c is out of range] {log2(1 - T * 5**96 / p):.1f}')

print('Shortness test')
for mode, block, count, top in (('mb = 0', 256, 2, 35), ('mb = 1', 128, 1, 55)):
    mid = block + 4 * 135
    h1, h2 = ceil(ceil(block / 4) / 2), ceil(ceil(mid / 9) / 2)
    cell = h1 + h2 + top
    print(f'  {mode}: degree of y {mid - 1 + 9 * 135}, cells <= 2^{cell}, N cells squared 2^{17 + 2 * cell} < p, '
          f'honest |y| <= 2^{log2(16 * sqrt(count * N) * sqrt(count) * bz):.2f}')
print(f'  CANON is at most {512 * (8 + 63)} < 2^16; at most {BZ2 // 32640**2} cells of a short z exceed two bytes, against room for 6400')

print('Hiding')
s, s0, lnM = 154, 8750, 0.281
w = (s**-2 + 4250 / s0**2)**-0.5 / 17
eps = 2.01 * N * (21 * exp(-pi * w * w) + 2 * exp(-pi * 36))
v = 32 * bz / sqrt(sum(256**t for t in range(6)))
clip = exp(-pi * ((s0**2 * lnM / (2 * pi) - v * v / 2) / (s0 * v))**2)
run = eps + 1.001 * 2**-140 + 4 * clip + 2**-220
print(f'  width {w:.3f}, log2 smoothing {log2(eps):.2f}, |v| <= {v:.2f}, log2 clipping {log2(clip):.2f}, log2 delta_run {log2(run):.2f}')


def outside(s, j=0, step=1):
    """Mass of D_s on j + step Z beyond 14.6 standard deviations."""
    xs = [x for x in range(-8 * int(s), 8 * int(s)) if (x - j) % step == 0]
    rho = lambda x: exp(-pi * x * x / (s * s))
    return sum(rho(x) for x in xs if abs(x) > 14.6 * s / sqrt(2 * pi)) / sum(map(rho, xs))


k = [outside(s0 / sqrt(4161), j, 16) for j in range(16)]
cut = N * outside(6) + 23 * N * max(outside(s, j, 16) for j in range(16)) + 3.003 * N * max(max(k), exp(lnM) * sum(k) / 16)
print(f'  log2 delta_cut {log2(cut):.2f}')
for name, runs in (('with the cap', 27), ('without the cap', 16)):
    print(f'  {name}, {runs} runs: log2 distance {log2(2 * runs * run):.2f}, with tail cuts {log2(runs * (2 * run + cut)):.2f}, '
          f'between two releases {log2(2 * runs * (2 * run + cut)):.2f}')
dist = {0: 1.0}
for _ in range(64):
    nxt = {}
    for a, q in dist.items():
        for sq, r in ((0, .2), (1, .4), (4, .4)):
            nxt[a + sq] = nxt.get(a + sq, 0) + q * r
    dist = nxt
print(f'  all 31 challenges pass the cap with probability {sum(q for a, q in dist.items() if a <= 170)**K:.4f}')
