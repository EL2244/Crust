# The size of a conjunction obfuscator by the formulas of Cousins et al. (ePrint 2017/844, Section V), as a proxy for a
# lock.
# A program on L words of w bits has a modulus of k bits, ring degree n, gadget base t and kappa = ceil(k / log t).
from math import log2, sqrt, ceil

SIGMA = 4.578


def modulus_bits(L, n, logt):
    """The least k that meets their correctness constraint (1), or None."""
    k = 30
    while k < 10**7:
        kappa = max(2, ceil(k / logt))
        s = (
            log2(1.3 * SIGMA * SIGMA * (sqrt(n * kappa) + sqrt(2 * n) + 4.7))
            + log2(2 ** min(logt, 60) + 1)
            + max(0, logt - 60)
        )
        need = log2(192 * k * sqrt(n) * SIGMA) + L * (1 + s + log2((2 + kappa) * n) / 2)
        if k > need:
            return k
        k = max(k + 1, int(need))


def size(w, L, n, k, logt):
    """Their formula (2), in bytes."""
    return (2**w * L + 1) * (2 + max(2, ceil(k / logt))) ** 2 * n * k / 4


print(
    'their Tables III and IV, at their parameters: %.2f GB (measured 5.85), %.0f GB (measured 748)'
    % (size(8, 4, 1024, 180, 20) / 1e9, size(8, 8, 8192, 360, 18) / 1e9)
)
print(
    'least modulus for those two: %d bits (they use 180), %d bits (360)'
    % (modulus_bits(4, 1024, 20), modulus_bits(8, 8192, 18))
)

# 128-bit security: the caps on log q of Bossuat et al. (ePrint 2024/463, Table 5.2), continued in proportion to the
# degree.
CAP = {12: 106, 13: 214, 14: 430, 15: 868, 16: 1747, 17: 3523}
CAP.update({e: 3523 << e - 17 for e in range(18, 31)})


def smallest(bits):
    found = None
    for w in range(1, 17):
        L = ceil(bits / w)
        for e, cap in CAP.items():
            for logt in range(1, 400):
                k = modulus_bits(L, 2**e, logt)
                if k and k <= cap:
                    x = size(w, L, 2**e, k, logt)
                    if not found or x < found[0]:
                        found = (x, w, L, e, k, logt)
    return found


for bits, what in (
    (32, ''),
    (64, ''),
    (256, ': a ciphertext as short as its message'),
    (6144, ': an ML-KEM-512 ciphertext'),
):
    x, w, L, e, k, logt = smallest(bits)
    print(
        '%d input bits%s: %.2g bytes (w %d, L %d, log n %d, k %d, log t %d); 13 of them %.2g bytes'
        % (bits, what, x, w, L, e, k, logt, 13 * x)
    )
