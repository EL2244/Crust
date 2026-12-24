# Section 6: the batches in a block, and the decoder's products and refusals.
from itertools import combinations_with_replacement
from math import log2
import levels

PAYMENTS, BATCHES, TOPS = 13443, 96, 27

# A top of 2^j batches must hold more payments than the format before it has room for.
room = [512] + [768 << j for j in range(1, 7)]
least = [1] + [r + 1 for r in room[:-1]]
formats = [j for j in range(7) if least[j] <= PAYMENTS]
print(
    'most batches of two-item payments in a block:',
    max(
        sum(1 << j for j in c)
        for c in combinations_with_replacement(formats, TOPS)
        if sum(least[j] for j in c) <= PAYMENTS
    ),
)


def products(d, kappa, R, w, e):
    """Parts (b) and (c) of Lemma (decoder), at D = d."""
    M, K = 2**d, 2**kappa
    return (
        M * (0.75 * d * (d + 1) + 3.5 * d + w + 6)
        + w * (M * (d / 2 + 2) + K * (kappa + 1))
        + 2 * e * e
        + 520 * e
        + 256
        + M * (d / 2 + 2**R)
    )


BATCH = [
    (x['n'].bit_length() - 1, (x['k'] - 1).bit_length(), x['R'], 16 if i else 32, x['e'])
    for i, x in enumerate(levels.batch(True))
]
print(
    'most errors in one proof: batch %d, top %d, seal %d'
    % tuple(
        max(sum(x['e'] for x in L) for L in P)
        for P in ([levels.batch(True)], levels.tops(True), levels.seals().values())
    )
)
print('products to decode a batch: 2^%.3f' % log2(sum(products(*level) for level in BATCH)))
print(
    'probability of a refusal in 2^24.3 full blocks: 2^%.2f'
    % (24.3 + log2(2 * PAYMENTS * 2**8 + (BATCHES + TOPS) * 2**17) - 128)
)
