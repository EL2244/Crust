# Size of the seal of Section D: rate 1/4 at every level, unique decoding, 8-byte words at the first level and
# 24-byte field elements after it, 32-byte pointers, and paths that share their common nodes.
from functools import lru_cache
from math import ceil, log2

# elements in messages 2 to 6 for 2^13 blocks in pieces of 3, 5 and 5 bits, with four lanes
FRONT = 64 + 128 + 80 + 64 + 64 + 200


def size(lg, target, lq=60.6):
    # 10 q'^2 e <= 2^-target needs e <= 2^-bits in a round without grinding
    bits = target + log2(10) + 2 * lq
    t = ceil((bits - 24) / -log2(5 / 8))  # 24 zero bits on the query challenges; radius 3/8

    def siblings(depth):  # expected number of siblings that t uniform paths need
        return sum(2**d * ((1 - 2**-d) ** t - (1 - 2 ** (1 - d)) ** t) for d in range(1, depth + 1))

    @lru_cache(None)
    def best(lg, first):  # (bytes, folds per level) for 2^lg symbols
        options = [] if first else [(24 * 2**lg, ())]  # send the row in the clear
        for a in range(1, min(9, lg)):
            rest, folds = best(lg - a, False)
            options.append(
                ((8 if first else 24) * t * 2**a + 32 * siblings(lg - a + 2) + 32 + 3 * 24 * a + rest, (a,) + folds)
            )
        return min(options)

    total, folds = best(lg, True)
    fold, lean = (log2((c * 2 ** (lg - folds[0] + 2) + 2) / 2**192) for c in (1, 3))  # n bad folds, or 3n as in Lean
    assert lean < -bits
    print(
        f"kappa_top 2^-{target}: round error 2^-{bits:.1f}, {t} queries per level, {(total + 24*FRONT)/1e3:.0f} kB with a front end of {24*FRONT/1e3:.1f} kB,",
        f"folds per level {folds}, fold error 2^{fold:.0f} (2^{lean:.1f} with 3n bad folds), front error 2^{log2(5 * 2**15 / 2**191):.1f}, pointer term 2^{log2(40) + 3*lq - 256:.0f}",
    )


size(21, 6)
size(21, 20)

# The two bounds of Theorem 2 for 158 queries per level, at q' of other budgets in merge.out. In the second, the
# attacker and Verify make 2^60 + 2 k_V queries, with k_V as in model.py: under 2^14.1 for each cover and 2^5 for each
# base proof.
e = (5 / 8) ** 158 / 2**24
for name, lq, covers, base in (
    ('our budget', 60.6, 31.9, 40.5),
    ('ten years', 62.5, 35.3, 43.9),
    ('a cover for each transaction', 67.6, 40.5, 40.5),
):
    q, kV = 2**lq, 2 ** (covers + 14.1) + 2 ** (base + 5)
    qa = 2**60 + 2 * kV
    first = 10 * q * q * max(e, 4 * q / 2**256) + 2 * kV / 2**256
    second = (qa * (10 * e) ** 0.5 + q * (40 * q / 2**256) ** 0.5) ** 2 + 2 * kV / 2**256
    print(
        f"158 queries, {name}: first bound 2^{log2(first):.1f}, q_a 2^{log2(qa):.2f}, second bound 2^{log2(second):.1f}"
    )
