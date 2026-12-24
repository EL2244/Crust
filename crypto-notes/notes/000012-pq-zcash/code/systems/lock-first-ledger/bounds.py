# The oracle's term, Lemma 1, thinning, the other costs of Section H, and spot checks of the inequalities.
import pathlib, random, re
from math import cosh, exp, expm1, factorial, log, log2, sqrt
from draw import *

LN2 = log(2)


def half(f, hi=300):
    """The base-2 logarithm of the number of queries at which f reaches 1/2."""
    lo = 0
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2**mid) < .5 else (lo, mid)
    return lo


def mixed(T, C, eps, sigma):
    """The mixed bound of Theorem A, for T quantum and C classical queries."""
    q = 3 * (T + C) / 2**sigma
    u, e, w = T * sqrt(3 * (eps + q)), sqrt(C * eps), C * q + 2 * sqrt(q * C * T)
    return (u + 2 * sqrt(e * u) + 4.24 * e + sqrt(w)) ** 2


def hash_table(mu, e, a, n):
    """Lemma 6 of the quantum tower theorem: gates per query and the error, for 2^mu queries and a target of 2^-e."""
    r = 3 * mu + 2 * e + 8
    B = next(b for b in range(1, 999) if factorial(b) >= 2 ** (2 * mu + 2 * e + 7))
    k = r - mu
    W = k + a + n + 1
    gates = 2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * W + 40) + 3 * mu + 2 * a + 11 * n + k + 64
    return gates, 6 * 2**mu * sqrt(1 / factorial(B) + 2.5 * 2.0 ** (mu - r))


print('Theorem A')
honest = {100: 2**23 * BLOCKS * PER_BLOCK, 50000: 2**23 * BLOCKS * PER_BLOCK * 500}
for name, eps, sigma in (('P1', 2.**-128, 256), ('P2', 2.**-256, 384)):
    print(' ', name, 'kappa = 1/2 at classical 2^%.1f, quantum 2^%.1f'
          % (half(lambda Q: Q * eps + 3 * Q * Q / 2**(sigma + 1)), half(lambda Q: 8 * Q * Q * (eps + 3 * Q / 2**sigma))))
    for rate, C in honest.items():
        print('    %d per second: honest queries 2^%.1f; quantum bound there 2^%.1f; mixed bound 2^%.1f at T = 0, and 1/2 at T = 2^%.1f'
              % (rate, log2(C), log2(8 * C * C * (eps + 3 * C / 2**sigma)), log2(mixed(0, C, eps, sigma)), half(lambda T: mixed(T, C, eps, sigma))))
print('  queries to make both proofs: %.2f million = 2^%.1f' % (QUERIES / 1e6, log2(QUERIES)))
for name, sigma in (('P1', 256), ('P2', 384)):
    for rate, C in honest.items():
        print('  plain circuits, %s, %d per second: T (T + C) reaches 2^%.1f at T = 2^%.1f'
              % (name, rate, .4 * sigma, half(lambda T: T * (T + C) / 2 ** (.4 * sigma + 1))))
gates, error = hash_table(63, 128, 826, 256)      # inputs of 12 words and a tweak
print('  hash table, P1, 2^63 queries: %.1f million gates per query, error 2^%.1f' % (gates / 1e6, log2(error)))
tower = (pathlib.Path(__file__).parent / '../../quantum-proofs/tower-quantum-theorem/bounds.out').read_text()
blake2b = int(re.search(r'BLAKE2b +(\d+)', tower).group(1))
gates, error = hash_table(122, 10, 1338, 384)     # inputs of 20 words and a tweak
print('  hash table, P2, 2^121 to 2^122 queries: %.1f million gates per query, error 2^%.1f' % (gates / 1e6, log2(error)))
print('    that is %.0f calls of %d gates, and 2^128 calls at 2^%.1f queries'
      % (gates / blake2b, blake2b, 128 - log2(gates / blake2b)))

print('Lemma 1')
p, g0, nR, nL, a, l = 1 / 8, 18, 37, 296, .42, 2
KL = a * log(a / p) + (1 - a) * log((1 - a) / (1 - p))
print('  p 1/8, g0 %d, nR %d, nL %d, a %.2f: error 2^%.1f; f = %.2f at l = %d'
      % (g0, nR, nL, a, log2(2**-g0 * (exp(-nL * KL) + p**nR)), 1 - a**l, l))

print('Theorem 2: 1/K^2 = %.4f (uniform), %.4f (all)' % (1 / (2 * LN2)**2, 1 / (2 * LN2 * cosh(1))**2))
print("Theorem 3(a): bits between the level and k'")
for name, items in (('one block', PER_BLOCK), ('ten years', PER_BLOCK * BLOCKS)):
    print('  %s: %.1f' % (name, log2(4 * 2**23 * items)))

print('Thinning: factor on the lock, and the best alpha')
for r in (10, 50, 200):
    print('  m theta / tau = 1/%d: %.2f, %.3f' % ((r,) + min(((1 / r + x / 1000) / -expm1(-x / 1000), x / 1000) for x in range(10, 900))))
tau = 8 * DRAW / 1e6          # eight audits per item at 1,000 kB per block
print('  tau %.3f blocks: theta = %.2f / m coins, below a cap of 0.2 from m = %d' % (tau, tau * PER_BLOCK * .2 / 200, int(tau * PER_BLOCK / 200) + 1))

print('Sizes')
print('  host %d, device %d, aux %d, path %d: item %d, draw %d bytes' % (HOST, DEVICE, AUX, 32 * INDEX_HEIGHT, ITEM, DRAW))
year = 100 * 31557600
print('  per year: %.3g transactions; bodies of 300 bytes %.2f TB; 3 status bits %.2f GB; archive %.2f PB'
      % (year, 300 * year / 1e12, 3 * year / 8e9, ITEM * year / 1e15))
print('  trees of statements: %.0f GB per year at one inner node per item; subtree sums: %d bytes per draw for a digest and a 14-byte sum per level'
      % (32 * year / 1e9, 46 * INDEX_HEIGHT))
print('  whole proofs on 0.1%% of traffic: %.0f bytes per transaction' % (ITEM / 1000))
shapes = (pathlib.Path(__file__).parent / '../../short-proofs/blake3-leaf-proof/bounds.out').read_text()
block_proof = int(re.search(r'11,52,1,0,0,1,344,\S+ largest (\d+)', shapes).group(1))     # the last wrap
print('  a %.0f kB block proof: %.1f bytes per transaction' % (block_proof / 1e3, block_proof / PER_BLOCK))
print('  four shares of 0.004 coins: %.0f%% of a cap of 0.2; w = 512 blocks: %.1f hours' % (100 * 4 * .004 / .2, 512 * 75 / 3600))
print('  leaves in ten years, six per transaction: %.2g, against 3^24 = %.2g' % (6 * PER_BLOCK * BLOCKS, 3**24))
for ell in (2**12, 2**15):
    print('  epochs of %d blocks: %.0f per year; %d lookups cover %.0f days; window of three epochs %.0f GB'
          % (ell, 31557600 / 75 / ell, LOOKUPS, LOOKUPS * ell * 75 / 86400, 3 * ell * PER_BLOCK * 2 * 64 / 1e9))

print('Spot checks')
rng = random.Random(1)
one_value = general = 0
for _ in range(4000):
    A, B = rng.randint(1, 40), rng.randint(1, 40)
    w = sorted((rng.choice([0, 1, 1]) * exp(rng.gauss(0, rng.choice([.1, 1, 2]))) for _ in range(A)), reverse=True)
    p = sorted((exp(rng.gauss(0, rng.choice([.1, 1, 2]))) for _ in range(B)), reverse=True)
    if sum(w) > 0:
        ratio = lambda p: sum(min(1, w[i] * p[j]) / (i + j + 1) for i in range(A) for j in range(B)) / sqrt(sum(w) * sum(p))
        general, one_value = max(general, ratio(p)), max(one_value, ratio([p[0]] * B))
print('  Lemma 13, largest ratio: one value %.4f, general %.4f' % (one_value, general))
print('  entropy inequality', all(-(q * log(q) + (1 - q) * log(1 - q)) <= 2 * LN2 * sqrt(q * (1 - q)) + 1e-12 for q in (i / 10000 for i in range(1, 10000))))
m0 = (1 - exp(-2)) / 2
print('  psi is above min(1, e^-u)', all((1 - m0 * u if u <= 2 else exp(-u)) >= min(1, exp(-u)) - 1e-12 for u in (i / 100 - 5 for i in range(1500))))
print('  step of Proposition 2', all(u**s * expm1(x) <= expm1(x * u) * (1 + 1e-12)
      for s in (2, 3, 5, 10, 31, 71) for x in ((s - 1) * i / 20 for i in range(1, 21)) for u in (i / 500 for i in range(501))))
print('  binary counter', all(sum(m & -m for m in range(1, 2**r + 1)) == 2**r * (r / 2 + 1) and sum(bin(m).count('1') for m in range(2**r)) == 2**r * r / 2 for r in (3, 6, 10)))
