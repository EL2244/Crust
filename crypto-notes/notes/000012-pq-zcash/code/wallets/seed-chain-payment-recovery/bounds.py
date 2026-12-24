# Where the page's bounds become void, and the sizes that its remarks quote; standard library only
import os, re
from math import comb, exp

HERE = os.path.dirname(os.path.abspath(__file__))

rate = 56 - 174.8  # 2^56 keys an account, at the mean failure rate of FIPS 203
print('decapsulation: log2 of the sum of rates %.1f; (2q+1)^2 times it is 1 at q = 2^%.1f' % (rate, -rate / 2 - 1))
print('  with a view root that the attacker chose: q^2 times the mean rate is 1 at q = 2^%.1f' % (174.8 / 2))

trial = float(re.search(r'lanes: n ([\d.]+)', open(os.path.join(HERE, 'reader', 'bench.out')).read()).group(1))
print('2^40 hashes at %.1f ns: %.1f core-hours' % (trial, 2**40 * trial / 3.6e12))

batches = 4 * 2 * 365
print('Theorem 7(b): %d batches a year, N_2 = %d' % (batches, sum(comb(batches, i) for i in range(3))))

print(
    'private read: a coefficient of the secret is 0 with probability %.2f'
    % (1 / sum(exp(-2 * x * x) for x in range(-9, 10)))
)
print(
    'long fat excerpt before its date: %d bits with 64-bit W, %d with W = A_r, against %d'
    % (3 * 64 + 64, 3 * 64 + 256, 2 * 192)
)
