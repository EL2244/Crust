"""Bytes that one signer sends under the plain swap of engines (ideas/test-hidden/moulin-majority-identify.md), on T = 2f + 1 signers.

The form keeps the batch of specs/moulin-unaided.md from round 3 on: the opened squares, the program of rounds 4 to 11, the loading, the test of the key rows and the four
online rounds. In place of the lattice engine the signers deal each random value of the program by Algorithm 1 of specs/moulin-majority.md, multiply shares locally, and
test all opened values by its Algorithm 2. It has no tosses, no audit, no commit point of its own and no sealed layer. It is a count and no specification.
"""
import costs
import _majority_model as model
from _majority_model import NONCE, TAG, folds, per, vp
from _moulin import ATTEMPTS, VOID
from counts import BIT_PRODUCTS, FIELD_PRODUCTS, ROWS, SIGNS, batch_openings

PRODUCT_ROW = 2946  # masks of the product row, and the plain values m''


def rows(k):
    """Rows of a batch of k attempts, as (count, masks in a row): key rows, the product row, then test, cell, digit and cover rows."""
    return [(982, 9), (1, PRODUCT_ROW), (k, ROWS["test"]), (k, ROWS["cell"]), (ROWS["digit"] // 3 * k, 3), (ROWS["cover"] * k, 1)]


def slot_values(k):
    """Later keys of rows and copies of the key's mask. Only the slots of ciphertexts need them, and each opens one tie."""
    return sum(3 * count * (per(masks, 3) - 1) for count, masks in rows(k)) + 2816 * min(k, 12)


def values(k, slots=True):
    """Random values: first keys and masks of rows, plain values, twins, sources of signs that no twin holds, and square masks."""
    return (sum(count * (3 + masks) for count, masks in rows(k)) + PRODUCT_ROW + 4 * 2816 * k + (SIGNS - 2816 + BIT_PRODUCTS) * k
            + slots * slot_values(k))


def products(k):
    """Products that an opened value reads."""
    return (SIGNS + FIELD_PRODUCTS + BIT_PRODUCTS) * k + 3 * PRODUCT_ROW


def engine(f, count, squares, m):
    """Fields modulo P of majority Moulin's engine at a dealer, for so many working values, opened squares and products: the deal, in which f + 1 receivers take
    their points from streams and which also serves the coins, masks, random pair and blind of the check; the squares; and steps 1 to 5 of the check."""
    E, (k1, k2) = model.E, folds(m)
    return [(f - 1) * vp(per(count + 2 * E * (2 + k1 + k2), f + 1)), vp(squares), vp(E), vp(E * (2 * k1 - 2)), vp(E), vp(2 * E * k2), vp(E)]


def kept(t, k, slots=True):
    """The rounds of unaided Moulin that stay: the program in one sum, the loading and the test of the key rows."""
    program = batch_openings(k, 1 - VOID) - (not slots) * slot_values(k)
    return 5.5 * program, 5.5 * (5895 + 768 * k * (1 - VOID)), costs.mac_check(t, costs.HASHED)[0]


def batch(t, k, slots=True):
    """Bytes sent in a batch, and its rounds: nonce, deal, squares with an echo, 8 of the program, 6 of the check, 3 for the key. Step 6 of the check echoes four lists."""
    new, tags = engine((t - 1) // 2, values(k, slots), SIGNS * k, products(k)), TAG * (t - 1)
    return NONCE + sum(new) + 2 * tags + vp(4 * model.E) + sum(kept(t, k, slots)), 1 + len(new) + 1 + 8 + 3


def chance(t, key="small"):
    """That an attempt which is not void signs, with a dither from each of t signers."""
    return 1 / (ATTEMPTS[key, t] * (1 - VOID))


def later(t, slots=True, p=None):
    sent, rounds = batch(t, 32, slots)
    return costs.later_signature((sent, 0, rounds), 32, 1, p or chance(t))[0]


def first(t, slots=True):
    sent, rounds = batch(t, 4, slots)
    return costs.first_signature((sent, 0, rounds), 4, chance(t))[0]


def search(draws, t=17, slots=True):
    """Bytes until a first signature, if so many sets are drawn in the mean and each set with a cheater loses a whole batch of four."""
    return (draws - 1) * batch(t, 4, slots)[0] + first(t, slots)
