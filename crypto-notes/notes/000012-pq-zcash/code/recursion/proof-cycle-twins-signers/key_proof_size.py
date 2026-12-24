# Bytes of a key proof: the BLAKE3 format's, and an estimate for SHA-256 as the key map.
# The two formulas are those of code/keys/hash-key-blinding/bounds/row_coding.py.
from math import comb, log2

DEPTH, GRIND, TARGET = 6, 8, 132  # the format's tree depth, grinding bits and soundness


def lg(x):
    return (x - 1).bit_length()


def bits(t, seeds, w, m):
    """Soundness of the column test: t opened columns, w witness polynomials of m symbols."""
    k, deg, n = m + t + 1, seeds - 1, t << DEPTH
    base = seeds * (128 - log2(w + 2)) - log2(comb(n, k + 2 * deg + 1))

    def at(agreement):
        q, r = divmod(agreement - 1, t)
        openings = t * DEPTH - (t - r) * log2(q) - r * log2(q + 1) + GRIND
        return min(base + log2(comb(agreement - deg - 1, k + deg)), openings)

    return max(at(a) for a in range(k + 3 * deg + 1, k + 3 * deg + 60))


def size(constraints, t, seeds, w, m):
    k, rounds = m + t + 1, 19 + lg(-(-constraints // 64)) + lg(w)
    return 268 + 16 * (2 * k + seeds - 1) + 36 * rounds + t * (16 * w + 16 + 32 * DEPTH)


# One SHA-256 compression has 600 additions and 128 ANDs. We give each a constraint and a
# 64-bit word of its own, and a symbol holds two words. The BLAKE3 format packs two
# compressions side by side, so it needs about half as many.
SHA256 = 64 * 7 + 48 * 3 + 8 + 64 * 2
# For the statement y = G(a) alone, the 55-byte secret takes 14 more words.
ALONE = (SHA256, SHA256 + 14)
# The real scheme also proves the outer BLAKE3 call. Its 336 additions share the rows of SHA-256's 600, in the
# high halves of the words. Its inputs alpha and y fill the high halves of 16 words, with the secret in the low
# halves, and 8 rows check y against the output of SHA-256 and u against that of BLAKE3.
BLINDED = (SHA256 + 8, SHA256 + 16)

for name, (constraints, words), w, m in (
    ("BLAKE3", (344, 352), 5, 41),
    ("SHA-256", ALONE, 6, 64),
    ("SHA-256", ALONE, 8, 50),
    ("SHA-256 under BLAKE3", BLINDED, 6, 64),
    ("SHA-256 under BLAKE3", BLINDED, 8, 50),
):
    # The format's conditions: at most 64 symbols to a polynomial, and room for the witness
    # and the sumcheck's pads in w + 1 polynomials (Par.okV and Par.hz in the Lean).
    assert m <= 64 and words < 2 * w * m
    assert (words + 1) // 2 + 63 + 2 * lg(w) <= (w + 1) * m
    total, t = min(
        (size(constraints, t, seeds, w, m), t)
        for t in range(20, 50)
        for seeds in range(2, 12)
        if bits(t, seeds, w, m) >= TARGET
    )
    print(f"{name}: {w} polynomials of {m} symbols, " f"{t} of {t << DEPTH} columns opened, {total} bytes")
