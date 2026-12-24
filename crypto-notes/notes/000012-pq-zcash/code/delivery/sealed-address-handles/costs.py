"""The figures of Sections D to F: downloads, work and the terms of the bounds."""

from math import ceil, log2

TPS, BLOCK = 100, 75
blocks, txs = 86400 // BLOCK, 86400 * TPS
depth = lambda B: (ceil(log2(B)) + 1) // 2
print(
    'a day: %d blocks, %.3g transactions; an epoch %.1f days; 32 epochs %.0f days, 128 epochs %.0f days'
    % (blocks, txs, 4096 * BLOCK / 86400, 32 * 4096 * BLOCK / 86400, 128 * 4096 * BLOCK / 86400)
)
print('finality at 10 to 100 blocks: %.1f to %.0f minutes' % (10 * BLOCK / 60, 100 * BLOCK / 60))


def half(bound):
    """The log2 of the number of queries at which an increasing bound reaches 1/2."""
    lo, hi = 0.0, 300.0
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(2.0**mid) < 0.5 else (lo, mid)
    return lo


for name, n, tau in (('P1', 256, 128), ('P2', 384, 256)):
    a = half(lambda q: q / 2.0**tau + q**2 / 2.0 ** (n + 1))
    b = half(lambda q: (6 * q**2 + 4) / 2.0**tau + 3 * q**3 / 2.0**n)
    print('Theorem 2 at %s: reaches 1/2 at 2^%.1f classical, 2^%.1f quantum' % (name, a, b))
stream = 2 * 25 * txs
# name, key and ciphertext bytes, failure rate of FIPS 203, block size from ../cell-labeled-kem/terms.out
KEMS = (
    ('ML-KEM-512', 800, 768, 138.8, 405),
    ('ML-KEM-768', 1184, 1088, 164.8, 625),
    ('ML-KEM-1024', 1568, 1568, 174.8, 877),
)
for name, ek, ct, fail, _ in KEMS:
    print(
        '%s: entry %d, handshake %d, a day at 1%% %.2f GB, equals the stream at %.1f%%, N delta 2^%.1f'
        % (name, ek + 70, ct + 64, 0.01 * txs * (ct + 64) / 1e9, 100 * stream / txs / (ct + 64), 30 - fail)
    )
print('stream a day, MB: ' + ', '.join('%d records %.0f' % (r, r * 25 * txs / 1e6) for r in (2, 4, 5)))
print(
    'two records: %.0f GB a year; %.1f MB a day at 1 a second, %.0f GB at 50,000'
    % (365.25 * stream / 1e9, stream / TPS / 1e6, stream * 500 / 1e9)
)
print('nine tachygrams %.1f GB a day; two memos of 512 bytes %.1f GB' % (9 * 32 * txs / 1e9, 2 * 528 * txs / 1e9))
print(
    'a year, GB: handshake lists at 1%% %s; nine tachygrams %.0f'
    % (', '.join('%.0f' % (365.25 * 0.01 * txs * (k[2] + 64) / 1e9) for k in KEMS), 365.25 * 9 * 32 * txs / 1e9)
)
B = 2 * TPS * BLOCK
u = ceil(log2(B)) + 6
path = sum(ceil(B / 4**l) for l in range(1, depth(B) + 1))
print(
    'B = %d: prefix %d bits; false matches a day for 400 probes at most %d; channels for one Try a record 2^%.0f; a path %d hashes'
    % (B, u, 400 * blocks / 64, u - 3, path)
)
print('fingerprint bound: %.0f bits, %.1f bytes' % (128 - 13, (128 - 13) / 8))
for name, n, tau in (('P1', 32, 16), ('P2', 48, 32)):
    # 64 bytes a compression; a long hash also pays one parent for each 1,024 bytes
    y, long = n + 19, (1 + 1 / 16) / 64
    parts = ceil(y / 64), ceil(4 * tau / 64) / 3, y * long, (9 + tau) * long
    print(
        '%s compressions a record: leaf %d, nodes %.2f, salt %.2f, digest %.2f, sum %.1f' % (name, *parts, sum(parts))
    )
print(
    'a wallet that builds every tree and checks every digest, P1: %.1f million compressions a day'
    % (blocks * (path + B * 25 * (1 + 1 / 16) / 64) / 1e6)
)
print(
    'depth of the block tree: '
    + ', '.join('%d a second, %d records %d' % (t, r, depth(t * BLOCK * r)) for t in (100, 50000) for r in (2, 5))
)
N, Y, n, tau, kappa = 2**30, 2**40, 256, 128, 256
p = [2 * N / 2**n + 2.0**-kappa, Y / 2**n]
print(
    'Theorem 1 at P1: terms in q reach 1 at 2^%.0f classical, 2^%.0f quantum'
    % (-log2(sum(p)), -log2(2 * sum(x**0.5 for x in p)))
)
weight = N * 8 * blocks * 365.25 / 64
print('a year of scanning: weight 2^%.1f, 2 q_T / 2^tau = 2^%.1f' % (log2(weight), log2(weight) + 1 - tau))
for name, _, _, fail, b in KEMS:
    print(
        '%s, N eps_cca, classical: N 12 q delta reaches 1 at 2^%.1f, N 16 T / 2^(0.292 b) at 2^%.1f'
        % (name, fail - log2(12 * N), 0.292 * b - log2(16 * N))
    )
print('every set, N eps_cca, quantum: N 4 q^2 / 2^128 reaches 1 at 2^%.0f' % ((128 - log2(4 * N)) / 2))
print(
    'guessing one of 2^30 seeds of 256 bits: 2^226 classical, 2^113 quantum; a 256-bit shared key: 2^256, 2^%.0f'
    % (-log2(2 * 2.0 ** (-kappa / 2)))
)
