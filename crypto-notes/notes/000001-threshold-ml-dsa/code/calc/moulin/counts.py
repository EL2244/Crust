#!/usr/bin/env python3
"""Signs, products and openings of one attempt, one batch and one key generation of unaided Moulin.

Run: python3 counts.py
The counts follow the programs of specs/moulin-unaided.md (sections 6 and 7) and the gadgets of specs/moulin-unaided-engine.md.
"""


def less(digits):
    """Products of bits in a comparison on base-4 digits, round by round, after the products inside digits."""
    rounds = []
    while digits > 1:
        pairs = digits // 2
        rounds.append(2 * pairs - (digits % 2 == 0))
        digits = pairs + digits % 2
    return rounds


NONCE_SIGNS = 2816 * (14 + 7 + 1)
NOISE_SIGNS, MASK_SIGNS = 12 * 46 + 4 * 31, 2 * 44
SIGNS = NONCE_SIGNS + NOISE_SIGNS + MASK_SIGNS
FIELD_PRODUCTS = 3 * 2816                      # inside an entry, by the last sign, nonce times key mask
PAIRS = 12 * 23 + 2 * 22                       # products of adjacent bits
COMPARISONS = 13 * sum(less(23)) + 2 * sum(less(22))
ONE_HOT = 2 * (2**7 - 1 - 7 - 3)               # monomials in seven bits, less the bits and three pairs at hand
BIT_PRODUCTS = PAIRS + COMPARISONS + ONE_HOT
ROWS = {"test": 2816 + 256 + 128 + 1, "cell": 120, "digit": 768, "cover": 429}
MAC_PRODUCTS = 3 * sum(ROWS.values())
LOADING = 3 * 982 * 9 + 3 * 2946               # key rows and the product row, once a batch
KEY_GAMMA, KEY_TEST = 11 * 128, 6 * 22 + 6 * sum(less(22)) + 4 * sum(less(22)) + 127


def batch_openings(attempts, kept=1.0):
    """Values that the program of a batch opens from round 4 on (Table 6 of the engine's specification)."""
    fixed = 8835 + 3 * 2946 + 2816 * min(attempts, 12)
    return fixed + attempts * (3315 + 5632 + 128 + 426 + PAIRS + 2 * 2816 + 256 + COMPARISONS + ONE_HOT + 2 + 121 * kept)


KEY_OPENINGS = 6 + 22497 + 2 * 5632 + 8960 + 4096 + 2816 + 132 + 2946 + 127 + 234 + 6 + 2 + 156 + 5895 + 2
WIDE_KEY_OPENINGS = KEY_OPENINGS - 2 * 5632
RESHARE_OPENINGS = 6 + 29673 + 8960 + 3 * 2946

if __name__ == "__main__":
    hidden = lambda k: k * (FIELD_PRODUCTS + BIT_PRODUCTS + MAC_PRODUCTS) + LOADING
    import engine_layouts

    def laid(k):
        """Hidden products of a batch as engine_layouts.py lays it out: three for each mask of a row, the copies, the twins, and the runs less the squares that open."""
        engine_layouts.finish = lambda out, stacks, twins, plain, runs, *_: (3 * sum(c * w for c, w, _ in out.sets.values()) + 2816 * k + sum(c for c, _ in twins)
                                                                              + runs - (62716 * k - sum(c for c, kind in twins if kind == "sign")))
        return engine_layouts.batch(k)

    assert all(hidden(k) == laid(k) != hidden(k + 1) for k in range(4, 33, 4)), "control: the hidden products of the layouts"
    assert (44 * batch_openings(32) + 7) // 8 == engine_layouts.sizes()[0]["openings"], "control: the openings of the layouts (costs.py sets batches beside the rows of the crate)"
    assert sum(less(24)) != sum(less(23)), "plant: one more digit changes the count"
    total = SIGNS + FIELD_PRODUCTS + BIT_PRODUCTS + MAC_PRODUCTS
    print(f"an attempt: {SIGNS:,} signs ({NONCE_SIGNS:,} for the nonce, {NOISE_SIGNS + MASK_SIGNS} for noise and mask)")
    print(f"            {FIELD_PRODUCTS:,} products of field elements, {BIT_PRODUCTS:,} of bits ({PAIRS}, {COMPARISONS}, {ONE_HOT})")
    print(f"            {MAC_PRODUCTS:,} products with MAC keys on {sum(ROWS.values()):,} masks:", {k: 3 * v for k, v in ROWS.items()})
    print(f"            test and cell rows {3 * (ROWS['test'] + ROWS['cell']):,}; {total - MAC_PRODUCTS:,} products without MACs, "
          f"{total - SIGNS:,} beside the signs, {total:,} in all; signs are {100 * SIGNS / total:.0f}%")
    print(f"a batch adds {LOADING:,} products to load the key; a batch of 32 opens {batch_openings(32) / 32:,.0f} masked values an attempt")
    print(f"a key: {2 * 2816:,} trits of two products each, {KEY_GAMMA:,} products for Gamma and {KEY_TEST} for the key test "
          f"({KEY_GAMMA + KEY_TEST:,}); {1536 * 20 + 6 * 44:,} signs; the lopsided key takes {1280 * 5 + 1536 * 4:,} more signs")
    print(f"openings from round 4 on: key generation {KEY_OPENINGS:,}, resharing {RESHARE_OPENINGS:,}")
    print(f"the cover: 3 x 427 = {3 * 427} places for 1,280; z takes {1280 * 44 // 8:,} bytes modulo P and {1280 * 23 // 8:,} modulo q")
