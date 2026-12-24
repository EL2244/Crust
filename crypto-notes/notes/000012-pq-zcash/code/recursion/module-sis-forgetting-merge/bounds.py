#!/usr/bin/env python3
"""Evaluates the bound of Theorem 2 as in Section F, with Q = T. All quantities are base-2 logarithms."""

from math import factorial, inf, log2, sqrt

WORD = 331776
CASES = ((20, True), (1024, False), (4096, False))  # D, and whether only one node is named


def add(*logs):
    return log2(sum(2.0**x for x in logs))


def collision(j, n):
    """Generic cost of j inputs with the same n-bit value."""
    return (log2(factorial(j)) + n * (j - 1)) / j


def chained(j, n):
    """The same for two chained calls, where collisions in the two calls multiply."""
    return min(add(collision(a, 256), collision(-(-j // a), n)) for a in range(1, j + 1))


HASHES = (
    ('ideal, 21 bytes', lambda K: collision(K + 1, 168)),
    ('chained, 21 bytes', lambda K: chained(K + 1, 168)),
    ('none (Corollary 14)', lambda K: inf),
    ('chained, 32 bytes', lambda K: chained(K + 1, 256)),
)


def nu(K, D):
    return log2(6 * WORD * K * K * D * D)


def factor(K, one, P=20):
    b, b1 = (1, 1) if one else (3, 2)
    return log2(1 + (3 * P + 2) * K * b + K * (1 + 6 * K) * b1)


def bits(work, f, K, D):
    return (work - 2 - f - nu(K, D)) / 2 - 1


def solver(WL, h, K, D, one, P=20):
    return bits(-add(-WL, -h(K)), factor(K, one, P), K, D)


def decoding(K, D):
    """The term 2 D t_dec, for interpolation in nearly linear time."""
    n = nu(K, D)
    return log2(2 * D * (38 * K * D) ** 1.81 * 225 * n * n) + n


def net(b, K, D, slow=0):
    """What is left of b bits once decoding, at 2^slow times its estimate, is counted in Gamma."""
    left = 2.0 ** (2 * b) - 2.0 ** (decoding(K, D) + slow - nu(K, D))
    return log2(left) / 2 if left > 1 else -inf


def payload(h, K, D, one):
    """The lesser of the solver's bits and the extractor's, for a payload of work factor 2^128."""
    return min(solver(160, h, K, D, one), bits(128, log2(1 + 2 * K), K, D))


def added(b, honest):
    """The steps x that an attacker adds to the honest parties' 2^honest, from x (x + 2^honest) = 2^(2b)."""
    ratio = 2.0 ** (honest - b)
    return b + log2(2 / (ratio + sqrt(ratio**2 + 4)))


def best(f):
    return max((f(K), K) for K in range(1, 100))


def show(x):
    return '%.2f bits at K = %d' % x if x[0] > -inf else 'vacuous'


for WL in (160, 146, 186):
    print('lattice work factor 2^%d: one node at D = 20; all at D = 1024; all at D = 4096' % WL)
    for name, h in HASHES:
        row = (best(lambda K: solver(WL, h, K, D, one)) for D, one in CASES)
        print('  %-20s' % name, '; '.join('%.2f bits at K = %d' % x for x in row))

print('largest change of an entry at 2^160 for the riding variant (P = 16) and for Proposition 15 (P = 21, 17)')
for P in (16, 21, 17):
    change = max(
        abs(best(lambda K: solver(160, h, K, D, one, P))[0] - best(lambda K: solver(160, h, K, D, one))[0])
        for _, h in HASHES
        for D, one in CASES
    )
    print('  P = %d: %.2f bits' % (P, change))

print('reruns over nearly linear decoding at D = 4096')
for WL in (160, 146):
    for name, h in HASHES:
        T, K = best(lambda K: solver(WL, h, K, 4096, False))
        print('  lattice work factor 2^%d, %-20s 2^%.1f' % (WL, name, nu(K, 4096) + 2 * T - decoding(K, 4096)))

for name, h in HASHES[:2]:
    for D, one in CASES[::2]:
        T, K = best(lambda K: solver(160, h, K, D, one))
        n = nu(K, D)
        print('%s, D = %d, lattice work factor 2^160' % (name, D))
        print('  loss f*nu 2^%.1f; the term in nu*Q allows %.1f bits' % (factor(K, one) + n, 138.9 - n))
        print(
            '  reruns 2^%.1f; decoding 2^%.1f by elimination, 2^%.1f if nearly linear'
            % (n + 2 * T, log2(2 * D) + 2.81 * (log2(120) + n), decoding(K, D))
        )
        print('  extractor at T = 2^%d: 2^%.1f' % (T, log2(1 + 2 * K) + n + 2 * int(T)))
        T, K = best(lambda K: net(payload(h, K, D, one), K, D))
        print('  with a 128-bit payload and decoding counted: %.2f bits at K = %d' % (T, K))
        slow = next(s for s in range(99) if best(lambda K: net(payload(h, K, D, one), K, D, s))[0] == -inf)
        print(
            '    reruns over decoding 2^%.1f; vacuous at every K if decoding takes 2^%d times as long'
            % (nu(K, D) + 2 * T - decoding(K, D), slow)
        )

print('least D at which (1 + 6K)^D passes f*nu, for one node')
for K in (15, 1):
    D = next(D for D in range(1, 99) if D * log2(1 + 6 * K) > factor(K, True) + nu(K, D))
    print('  K = %d: D = %d' % (K, D))

print('lattice work factor 2^117, decoding counted')
for name, h in HASHES:
    row = (best(lambda K: net(solver(117, h, K, D, one), K, D)) for D, one in CASES)
    print('  %-20s' % name, '; '.join(map(show, row)))

print('work that the table credits to h, at D = 20')
for name, h in HASHES[:2] + HASHES[3:]:
    print('  %-20s 2^%.1f' % (name, h(best(lambda K: solver(160, h, K, 20, True))[1])))
print('lattice work factor 2^160, a further term for h at work 2^128.5, decoding counted')
for name, h in HASHES[:2] + HASHES[3:]:
    row = (best(lambda K: net(solver(-add(-160, -128.5), h, K, D, one), K, D)) for D, one in CASES)
    print('  %-20s' % name, '; '.join(map(show, row)))

# merge_times.out, hashed, in ms: a merge, decoding and deciding two inputs, encoding, and a replay at each of 12 levels
cycles = 4096 * (40.5 + 2 * (5.7 + 8.5) + 3.8 + 12 * 0.10) * 2.9e6
assert cycles < 2**40
print('honest work for a balanced tree of 4096 merges: 2^%.1f cycles, taken as 2^40' % log2(cycles))
for step in (7, 0):
    print('bits that the attacker adds at D = 4096, if a step is 2^%d cycles' % step)
    for name, h in HASHES[:2]:
        T = best(lambda K: net(payload(h, K, 4096, False), K, 4096))[0]
        print('  128-bit payload, %-20s %.2f becomes %.2f' % (name, T, added(T, 40 - step)))
    T = min(best(lambda K: solver(160, h, K, 4096, False))[0] for _, h in HASHES)
    print('  least entry of the table: %.2f becomes %.2f' % (T, added(T, 40 - step)))
