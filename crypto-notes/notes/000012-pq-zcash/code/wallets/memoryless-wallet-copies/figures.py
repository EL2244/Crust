# The figures of Section 8 and of the remarks after Theorems 1 and 3; standard library only
from math import log2, e, ceil

C = 0.72  # at most (2/e)(1-rho) for rho < 0.01, Theorem 3(b)
M = 30  # channels of a wallet
FIRST = 1 / 5  # share of first payments
BUDGET = 30 - 1.7 - 4.3 - 2  # MB per day left for common bits

print('(2/e)(1-0.01) = %.4f; budget %.1f MB' % (2 / e * 0.99, BUDGET))
print('bits for a later payment at lambda=2^-24, f=1: %.2f' % (log2(C * M) + 24))
for rate in (100, 10):
    mb = rate * 86400 / 8e6  # MB per day for one bit per payment
    a, b = FIRST * mb, (1 - FIRST) * mb
    # with L = log2(1/(lambda f)): a(L + log2 C) + b(L + log2(C M)) <= BUDGET
    both = (BUDGET - a * log2(C) - b * log2(C * M)) / (a + b)
    later = BUDGET / b - log2(C * M)
    print(
        '%d payments/s: MB per bit %.3f first, %.3f later; lambda f >= 2^-%.1f shared, 2^-%.1f all on later payments'
        % (rate, a, b, both, later)
    )

print(
    'tournament tickets for 2^-24 at q=2, t=1:',
    ceil((24 - 1) / log2(3)),
    '; log2 qW at q=2t=4096: %.4f' % log2(4096 * 4097),
)
N, kappa = 7500, 128
print('ranked tree (N), r=1: best (lookups, q) =', min((round(2 * N / q + kappa + q * kappa), q) for q in range(1, N)))
D = 64 * (2 * 1 + 1) ** 2 + 2
print('D = %d; left side of Theorem 1(c) at 256 bits: %.2e' % (D, (D * 257) ** 2))

# Theorem 3(b) with one wait, positions read, phi_1 = pi = 1/N, c = 0: the left side is at least 8 t/(eps^2 N)
best = max(x * x * (2 / e) * (1 - x) ** 5 * 2 ** (-0.45 / (1 - x)) for x in (i / 1000 for i in range(1, 1000)))
print('vacuous below N = %.0f t f' % (8 / best))

print('100 payments/s, 2 MB of rows a day')
a, b = FIRST * 100 * 86400 / 8e6, (1 - FIRST) * 100 * 86400 / 8e6
both = (BUDGET - a * log2(C) - b * log2(C * M)) / (a + b)
blocks = 86400 // 75
for name, row in ('1,638 bytes', 1638), ('59 kB', 59e3), ('109 kB', 109e3):
    f = 2e6 / row
    print(
        '  rows of %s: f = %.0f a day, %.2f for each of %d blocks; with one index, lambda >= 2^-%.1f'
        % (name, f, f / blocks, blocks, both + log2(f))
    )

print('15 tickets at 75 s a slot: %.0f minutes' % (15 * 75 / 60))
# name, neighbor, digest of the post and one path; a row with no path
probe, row = (3 + ceil(log2(N))) * 32, 64
print(
    'ranked tree (N), r=1, in bytes: probe %d; %d probes at q=11 take %.2f MB; all rows %.2f MB'
    % (probe, 11 * kappa, 11 * kappa * probe / 1e6, N * row / 1e6)
)
print('  least (bytes, q) =', min((round((2 * N / q + kappa) * row + q * kappa * probe), q) for q in range(1, N)))
miss = log2(11) - kappa * log2(1.92)
print('  log2 of the bound on misses at q=11: %.1f + log2(T+1), or %.1f at T=2^64' % (miss, miss + 64))

# Theorem 1 with P = 1 and no errors: m_1 = N/4 at r = 0; at r = 1, m_1 m_2 <= N/8 and S = S_1 = 0
print('root bound at r=0: S+1 >= %.0f bits' % (N / 4 / 8))
pairs = [(m, N // 8 // m) for m in range(2, N // 16 + 1)]
print(
    'root bound at r=1, least right side at S=S_1=0: %.2f, or %.2f without yields'
    % tuple(min(k * (8 / m) ** 0.5 + (8 / n) ** 0.5 for m, n in pairs) for k in (2, 1))
)
print('random waits: N^2/2 = %.1e slots, %.0f years' % (N * N / 2, N * N / 2 * 75 / 86400 / 365.25))
