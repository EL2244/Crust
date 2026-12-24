# sizes, daily figures and bounds quoted on the page; times per entry are the medians of the saved runs
import os, re, statistics
from math import log2, prod

here = os.path.dirname(os.path.abspath(__file__))


def median(path, build, name):  # median over the passes of the faster compiler, in microseconds
    runs = {}
    for line in open(os.path.join(here, path)):
        head, _, rest = line.partition(': ')
        m = re.search(re.escape(name) + r' ([\d.]+)/', rest)
        if m and head.split(' ', 1)[-1] == build:
            runs.setdefault(head, []).append(float(m[1]))
    return min(map(statistics.median, runs.values()))


# payments per day at ten per second; first payments; payments per year at one per second
day, first, year = 864000, 172800, 365 * 86400
print('sizes')
for name, key, ct in ('one-key memo', 49, 49), (
    'eight-sample memo',
    1 + 7 * 256 * 11 // 256,
    (7 * 256 * 10 + 256 * 4) // 256,
):
    entry = 6 + 2 + ct
    body = 352 + 32 * (3 + entry)  # a body of one group has 352 bytes besides its memo
    print(
        '  %s: key %d, ciphertext %d, entry %d words; payment %d B, address %d B, at most %d entries; %.0f MB per day with headers, %.0f GB per year'
        % (name, key, ct, entry, body, 32 * (3 + key), (2**15 - 3) // entry, day * body / 1e6 + 1.7, year * body / 1e9)
    )
print(
    '  first payments: ciphertexts %.0f MB per day; 16 more bytes per tag %.1f MB per day, %.1f GB per year'
    % (first * 1584 / 1e6, first * 16 / 1e6, first * 16 * 365 / 1e9)
)

print('times')
v4, v3, v2 = '-march=x86-64-v4 -mprefer-vector-width=512 -mno-gather', '-march=x86-64-v3', '-march=x86-64-v2'
# on batches, with AVX2
eight = float(
    re.search(
        r'eight accounts, 64 keys +([\d.]+)', open(os.path.join(here, '../trial-decapsulation/timing.out')).read()
    )[1]
)
for name, t in (
    ('eight-key memo', eight),
    ('shared trial', median('timing.out', v3, 'shared trial')),
    ('full trials', median('timing.out', v3, 'full trials')),
):
    print(
        '  %s with AVX2: %.0f us, %.1f times the first; %.0f core-seconds per day, %.1f core-hours per year'
        % (name, t, t / eight, t * day / 1e6, t * year / 3.6e9)
    )
for b in v4, v3, v2:
    s, o, f = (median('timing.out', b, x) for x in ('shared trial', 'with pk test', 'full trials'))
    print('  %s: shared %.0f us, owner test adds %.1f%%, full %.0f us' % (b.split()[0], s, 100 * (o / s - 1), f))
# a trial of one channel key: ../../wallets/seed-chain-payment-recovery/reader/bench.c
print('  light wallet, 30 keys at 9 to 95 ns: %.1f to %.1f core-seconds per day' % (30 * day * 9e-9, 30 * day * 95e-9))
h = median('timing.out', v3, '100 keyed hashes') / 100
print(
    '  channel wallet, eight checks per first tag at %.2f us: %.2f core-seconds per day; needless keys per year %.2f'
    % (h, 8 * first * h / 1e6, 8 * first * 365 / 2**32)
)
print('  two of seven payers share one of 32 labels: %.2f' % (1 - prod(1 - i / 32 for i in range(7))))

print('bounds, base-2 logarithms')
Q, N, nu, m = 2.0**64, 2.0**64, 8, 1
print(
    '  Lemma 1 at Q = 2^64: (b) %.1f, (c) %.1f; Grover search on 116 bits %.1f'
    % (log2(Q * 2.0**-116 + Q * Q * 2.0**-251), log2(3 * Q * Q * 2.0**-256), log2(3.1416 / 4) + 58)
)
guess = N * m * 2.0**-247 + (2 * N * N + 2 * N * nu) * 2.0**-256
for name, delta, rest, factor, bk, se in (
    ('one-key', 2.0**-255, 3 * N * 2.0**-190, 2 * N, 0, 0),
    (
        'eight-sample',
        2.0**-227,
        2 * N * 2.0**-128.2 + 2.0**-135.6 * N + 2.0**-116 * N**0.5,
        31.2 * N + N * N,
        2.0**-128.2,
        2.0**-170,
    ),
):
    known = lambda q: 8 * (bk + q * q * delta / 2 + 3 * q * 2.0**-256) + q * se
    chosen = lambda q: (q + 1) ** 3 * delta / 6 + q * (bk + se) + 3 * q * q * 2.0**-256
    end = lambda f: max(k for k in range(1, 2000) if f(2.0 ** (k / 10)) < 1) / 10
    print(
        '  %s: lattice factor %.1f; other terms %.1f (fixed owners), %.1f (adaptive, per query %.1f); delivery %.1f (eight known keys, ends at %.1f), %.1f (chosen keys, ends at %.1f)'
        % (
            name,
            log2(factor),
            log2(N * N * delta + guess + rest),
            log2(N**3 * delta + guess + rest),
            log2(N * N * delta),
            log2(known(Q)),
            end(known),
            log2(chosen(Q)),
            end(chosen),
        )
    )

# the rough model of the KEM's page: an advantage is running time over the core-SVP cost, at one step per call to Dec
cost = 0.292 * 863
floor = lambda n, n1: log2((31.2 * n + n * n1) * n * n) - cost
print(
    '  eight-sample lattice term on the rough model, core-SVP cost %.1f: %.1f at counts 2^64, %.1f without challenges, %.1f at counts 2^40'
    % (cost, floor(N, N), floor(N, 0), floor(2.0**40, 2.0**40))
)
