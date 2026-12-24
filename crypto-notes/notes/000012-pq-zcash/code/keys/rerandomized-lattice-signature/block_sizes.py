# Core-SVP block sizes (primal attack) of the Module-LWE problems of sets I to III, beside those of ML-DSA,
# and the numbers of queries at which the lattice terms of Theorem A reach 1.
# MLWE(a, b, eta) has a samples, rank b, and secret and error uniform on [-eta, eta].
import sys
from math import log, log2, sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import delta, lwe_block


def size(n, q, a, b, eta):
    return lwe_block(n * b, n * a, q, sqrt(eta * (eta + 1) / 3))


def block(n, q, a, b, eta):
    return 'MLWE(%d,%d,%d) block %d' % (a, b, eta, size(n, q, a, b, eta))


def all_rows(n, q, a, b, sigma):
    """The same success condition with every sample used."""
    dim = n * (a + b) + 1
    return next(m for m in range(50, dim) if log(sigma * sqrt(m)) <= (2 * m - dim) * log(delta(m)) + n * a / dim * log(q))


n, q, etap = 512, 12439554041857, 2
sets = (('set I', 5, 5, 2), ('set II', 6, 5, 2), ('set III', 8, 7, 7))
for name, k, l, eta in sets:
    print(name, '| key:', block(n, q, k, l, eta), '| matrix:', block(n, q, l, k - 1, etap))
for name, k, l, eta in (('ML-DSA-44', 4, 4, 2), ('ML-DSA-65', 6, 5, 4), ('ML-DSA-87', 8, 7, 2)):
    print(name, '| key:', block(256, 8380417, k, l, eta))
# The figures of Jackson, Miller and Wang (ePrint 2023/1968), beside the formula on all rows with deviation eta.
for a, b, quoted in ((10, 4, 605), (12, 5, 794)):
    print(f'MLWE({a},{b},2) | quoted {quoted} | all rows, deviation 2: {all_rows(n, q, a, b, 2)} | best rows:', block(n, q, a, b, 2))
# Appendix A.4: each advantage is time / 2^(0.265 block), and the time is Q or 4Q^2.
N = 2**30
print('log2 Q at which the lattice terms of host forgery reach 1, for 2^30 keys')
for name, k, l, eta in sets:
    key, matrix = (2.0 ** (-0.265 * b) for b in (size(n, q, k, l, eta), size(n, q, l, k - 1, etap)))
    static, adaptive = -log2(16 * N * key + 8 * matrix), -log2(2 * N * (key + matrix))
    print(
        f'{name} | time Q: static {static:.1f}, adaptive {adaptive:.1f}'
        f' | time 4Q^2: static {(static - 2) / 2:.1f}, adaptive {(adaptive - 2) / 2:.1f}'
    )
