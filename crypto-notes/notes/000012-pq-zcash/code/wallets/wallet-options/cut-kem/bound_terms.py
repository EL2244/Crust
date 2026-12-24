# Where the loosest terms of Theorems 1.3 and 2.4 reach their limits, as exponents of 2. Computed.
from math import log2

N = n1 = 2**40  # honest keys, and challenges for each key
factor = log2(2 * N * (1 + n1))
print('Theorem 1.3: the factor 2N(1+n_1) at N = n_1 = 2^40 is %.1f' % factor)
# the best attack at core-SVP rates, from the column 'rough' of ../../../shared/lattice_prices.out
for rank, cost in ((3, 174.3), (4, 241.8)):
    print('  rank %d: attack %.1f, the term reaches 1 at time %.1f' % (rank, cost, cost - factor))
for name, bits in (('cut KEM', 247), ('ML-KEM', 256)):
    print('  search for the seed of one ciphertext, %s: %d tries, %.1f by Grover' % (name, bits, bits / 2))
print('Theorem 2.4: J T^2 cor reaches 1/2, at J = 1 and the failure rates of FIPS 203')
for name, cor in (('ML-KEM-768', 164.8), ('ML-KEM-1024', 174.8)):
    print('  %s: %.1f' % (name, (cor - 1) / 2))
