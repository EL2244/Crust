#!/usr/bin/env python3
# The query bounds of Theorems 2 and 5, the privacy bound, and the counts of calls, bytes and randomness for hiding shapes.
from math import log2, sqrt

def root(f, lo=0.0, hi=200.0):
    "log2 of the Q at which the increasing function f crosses zero"
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2.0 ** mid) < 0 else (lo, mid)
    return lo

e = 2.0 ** -128
classical = lambda Q: Q * e + Q * Q / 2.0 ** 257
quantum = lambda Q, e=e: 10 * Q * Q * (e + Q / 2.0 ** 256)
print('Theorem 2, eps = 2^-128')
print('  classical bound reaches 1/2 at 2^%.2f and 1 at 2^%.2f' % (root(lambda Q: classical(Q) - .5), root(lambda Q: classical(Q) - 1)))
print('  quantum bound reaches 1 at 2^%.1f, its collision term alone at 2^%.1f' % (root(lambda Q: quantum(Q) - 1), root(lambda Q: quantum(Q, 0) - 1)))
print('  reaching 2^64 needs eps = 2^-%.1f' % -log2(1 / (10 * 2.0 ** 128) - 2.0 ** -192))

def chain(words):
    "calls of a chain that takes 12 words first and 8 more in each later call"
    return 1 + max(0, -(-(words - 12) // 8))

def shape(name, nu, nr, ns, nf, levels):
    print(name)
    size = pairs = prover = 0
    for l, (k, d, t, g) in enumerate(levels):
        words = nr + 3 + ns if l == 0 else 3 << k
        leaf, path, roots = chain(words), 2 * (d // 3) + d % 3, t // 2
        bytes_path = 32 * (4 * (d // 3) + d % 3)
        size += t * (8 * words + bytes_path)
        pairs += t * (d // 3)
        n = t << d
        nodes = sum(4 * t << (d - 3 * j) for j in range(1, d // 3 + 1)) + t * (2 ** (d % 3) - 1)
        prover += n * leaf + nodes + 2 ** g
        print('  level %d: leaf %d bytes, %d calls; path %d bytes, %d calls; openings %d calls, %d bytes; worth %.2f bits each at the Johnson radius'
              % (l, 8 * words, leaf, bytes_path, path, t * (leaf + path) + roots, t * (8 * words + bytes_path),
                 -log2(sqrt((nf << sum(x[0] for x in levels[l + 1:])) / n))))
    k0, n0 = levels[0][0], levels[0][2] << levels[0][1]
    N0 = nf << sum(x[0] for x in levels[1:])
    blocks = N0 >> (8 - k0)
    final = 24 * nf + 8
    folds = sum(x[0] for x in levels[1:]) + (nu + 8 - sum(x[0] for x in levels))
    # field elements: R, step 2, steps 3 and 4, step 5, step 6, S', step 8, step 9, one y per code switch, later rounds
    elems = 63 + 2 * (nu + 8) + 2 + 6 + 28 + 1 + 64 + 2 * k0 + 2 + (len(levels) - 1) + 2 * folds
    rest = 24 * elems + 8 * (nr + 2 + ns) + 8 * (len(levels) - 1) + 32 * len(levels)  # with tau, nonces and roots
    total = size + final + rest
    print('  final vector and nonce %d bytes; rest of the transcript %d bytes; total at most %d, mean %d (%d pairs)'
          % (final, rest, total, total - 8 * pairs, pairs))
    print('  hiding adds %d bytes' % (levels[0][2] * 8 * (ns + 3) + 8 * (nr + 2 + ns) + 5 * 24))
    print('  least calls for that many bytes: %d; at 80 bytes a call: %d' % (-(-(total - 32) // 64), total // 80))
    print('  pads %d of 159; calls proved %d; fully wired calls %d'
          % (63 + 2 * (nu + 8) + 8 + 28 + 1 + 2 * k0, blocks - 2 ** k0 - 1, 12 * 2 ** nu // 14))
    coins = 8 * (n0 * ns + 256 * nr + 3 * N0 + nr + 2 + ns)
    for lgN in (0, 40):
        print('  witness indistinguishability, 2^%d attempts: 2^%.1f' % (lgN, (1 + lgN + log2(n0) + 256 - 64 * ns) / 2))
    print('  true randomness %.1f MB; prover calls for trees and grinding %.2f million, %.2f with a seed to expand'
          % (coins / 1e6, prover / 1e6, (prover + coins / 64) / 1e6))
    return prover + coins / 64

p = shape('main shape', 11, 49, 8, 512, [(6, 12, 48, 18), (4, 12, 28, 19)])
shape('148-bit shape', 11, 49, 8, 512, [(6, 12, 55, 18), (4, 12, 33, 16)])
shape('payment of 681 calls', 10, 50, 8, 188, [(6, 12, 40, 18), (4, 12, 26, 18)])

def size(s, acc=0):
    "largest and mean bytes of a proof; s lists nu, n_r, lanes, hiding, n_s, binary trees, n_f and the levels, as the prover reads it"
    a = list(map(int, s.split(',')))
    nu, nr, _, hiding, ns, binary, nf = a[:7]
    levels = [a[i:i + 4] for i in range(7, len(a), 4)]
    total = pairs = 0
    for l, (k, d, t, g) in enumerate(levels):
        words = (nr + (3 + ns) * hiding) if l == 0 else 3 << k
        total += t * (8 * words + 32 * (d if binary else 4 * (d // 3) + d % 3)) + 32 + 8
        pairs += 0 if binary else t * (d // 3)
    k0 = levels[0][0]
    elems = 63 + 2 * (nu + 8) + 6 + 28 + 64 + 2 * k0 + 5 * hiding + (len(levels) - 1) + 2 * (nu + 8 - k0) + nf
    total += 24 * elems + 8 * (nr + 2 + ns) * hiding + acc
    print('  %s: largest %d, mean %d' % (s, total, total - 8 * pairs))

print('bytes of wallet proofs')
for s in '''10,49,1,1,8,0,224,6,13,35,18,4,12,25,18 10,49,1,1,8,0,256,6,11,48,18,4,12,25,20 11,49,1,1,8,0,384,6,12,44,21,4,12,27,18
11,49,1,1,8,0,512,6,12,48,18,4,12,28,19 11,49,1,1,8,0,512,6,12,55,18,4,12,33,16 11,49,1,1,8,0,512,6,13,40,22,4,13,25,20
11,49,1,1,8,2,512,6,12,48,18,4,12,28,19 12,49,1,1,8,0,128,6,13,48,19,4,13,28,19,3,12,24,13'''.split():
    size(s)
print('bytes of merge proofs, with the accumulator')
for s, acc in (('12,52,1,0,0,0,400,6,14,39,19,5,13,24,21', 1008), ('15,51,1,0,0,0,400,6,12,106,18,4,11,54,18,4,10,35,15', 1152),
               ('12,52,1,0,0,0,404,6,15,33,24,5,15,20,22', 1152), ('11,52,1,0,0,1,344,6,18,21,24,4,17,17,21', 1176),
               ('11,52,1,0,0,1,400,6,16,26,24,4,15,20,22', 1008), ('11,52,1,0,0,1,400,6,14,34,19,4,14,22,21', 960),
               ('12,52,1,0,0,0,512,6,11,70,19,5,11,32,17', 1008), ('15,51,1,0,0,0,448,6,12,122,20,4,11,63,18,4,11,36,16', 1152),
               ('12,52,1,0,0,0,456,6,15,34,24,5,15,21,20', 1152), ('11,52,1,0,0,1,360,6,18,22,21,4,17,17,23', 1176)):
    size(s, acc)
N = 2.0 ** 40
print('Theorem 5(a), 2^40 honest proofs: reaches 1 at 2^%.2f'
      % root(lambda Q: Q * e + (Q + N * p) ** 2 / 2.0 ** 257 + Q * N / 2.0 ** 256 + N / 2.0 ** 183 - 1))
print('statement chains: %.2f calls per wallet proof' % (9 / 16 + 5 / 112))
