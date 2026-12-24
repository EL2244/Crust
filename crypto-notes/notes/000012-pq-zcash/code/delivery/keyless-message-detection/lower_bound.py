# The lower bound at real sizes (Corollary 11, Section H), with s = 40 and one entry per transaction.
from math import ceil, comb, log2

s = 40
for rate in (100, 50000):
    N = rate * 86400
    hidden = [(N * log2(1 + 2**l) - s - 1) / 8 for l in (0, 256)]
    padded = (log2(comb(N, 64)) + 64 * 256 - s - 1) / 8
    print(
        '%d a second: N %.3g, lg N %.1f | hidden count: %.3g B with no payload, %.3g B with 32-byte payloads | padded to 64: %.1f B | scan at 1,784 B: %.3g B | 25 s per 2^19 entries scaled: %.0f s'
        % (rate, N, log2(N), hidden[0], hidden[1], padded, N * 1784, 25 * N / 2**19)
    )
for r in (10**7, 10**4):  # a read of r bytes, by an observer who makes all tau entries
    tau = ceil((8 * r + s + 1) / 256)
    print('read of %d B: tau %d, lg(1/tau) %.1f' % (r, tau, -log2(tau)))
# detection with false hits at 2^-21 and misses at 2^-30 per entry, and an output allowed to be 2^-11 N slots from S;
# a uniform assignment halves both rates
rho = 2**-11
h = -rho * log2(rho) - (1 - rho) * log2(1 - rho)
print(
    'false hits in a uniform assignment: %.2f, %.0f | h(2^-11) %.5f | lg of Markov bound %.2f'
    % (100 * 86400 * 2**-22, 50000 * 86400 * 2**-22, h, log2((2**-22 + 2**-31) / rho))
)
