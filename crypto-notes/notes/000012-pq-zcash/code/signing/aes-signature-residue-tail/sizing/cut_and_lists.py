"""Section 3: the firmware's cut searches beside Lemma R of Section S13, and two terms for short digests."""

from contextlib import redirect_stdout
from math import ceil, factorial, log2

with redirect_stdout(None):
    from nonces import siblings

# The last search of device/shown.c tries the nonces 0 to CUT, and the search of round 1 tries 28 * 2^g1 of them.
# Its short searches try 999 nonces for 3 bits and 256 for 1 bit.
CUT = {85: 14600, 86: 31500, 87: 7100}

print("Cut searches")
for line in list(open("../reference/formats.txt"))[:7]:
    rel, f, N, ht, k, j, tb, r, eta, sh, l, g1, g, cap, nz = map(int, line.split())
    if rel != 1 or sh:
        continue
    rows = ceil((31 + 4 + 10 + 2 * nz) / (k // 8))
    bits = max(g1, (nz + 1).bit_length())
    text = "  format %d: %d bits in the data rows of a column, at most %d ground bits before the last round" % (
        f,
        16 * rows,
        bits,
    )
    if f in CUT:
        good = sum(c for w, c in siblings(N, ht, l, sh).items() if w <= cap)
        p = good * factorial(l) / 2 ** ((N - 1).bit_length() * l + g)
        refuse = (1 - p) ** (CUT[f] + 1) + 2 * (7 / 8) ** 999 + nz * 2.0**-256
        if g1:
            refuse += (1 - 2.0**-g1) ** (28 << g1)
        text += ", last search cut at %.1f means, refusal 2^%.1f" % (CUT[f] * p, log2(refuse))
    print(text)

print("Short digests of 192 bits, at Q = 2^126.7")
Q = 2**126.7
print("  three inputs with one digest, Q^3 / (6 * 2^384): 2^%.1f" % (3 * log2(Q) - log2(6) - 384))
# Of Q queries, a make nodes and b later ones make their children at one address: at most a b / 2^192 matches on average, and a b <= Q^2 / 4.
print("  late links, Q^2 / 2^194: 2^%.1f" % (2 * log2(Q) - 194))
