# Sizes behind Section 5 of closing-merged-logs.md: the calls of h in the example ledger's spend relation,
# with and without the encrypted witness of closing-merged-logs-bytes.md.
from math import ceil

# A string of n bytes takes ceil((n + 8) / 136) calls of TurboSHAKE256, with its tag and padding.
calls = lambda n: ceil((n + 8) / 136)
H, NK, V, RC, INDEX, DEPTH = 64, 32, 8, 32, 6, 48       # bytes of a hash, nk, v, rc and an index; levels of the note tree
INPUTS, OUTPUTS = 2, 2

def spend(cm):                                          # cm: bytes of a note commitment
    note = calls(H + NK) + calls(H + V + RC)            # h3, h2
    nullifier = calls(NK + cm + INDEX) + calls(2 * H) + calls(H)   # h4, h5, h6
    path = DEPTH * calls(2 * H)
    return INPUTS * (note + nullifier + path) + OUTPUTS * calls(H + V + RC)

print('spend relation, calls', spend(64), 'of 304')

# The encrypted witness: C = h(salt, k, m), kv = h(k), and a keystream squeezed at 136 bytes a call.
TAU, KEY = 10, 32
e = INPUTS * (H + NK + V + RC + INDEX) + OUTPUTS * (H + V + RC)
extra = calls(32 + KEY + TAU * KEY) + calls(KEY) + ceil(e / 136)
ands = TAU * 16 * 256
print('encrypted witness: ciphertext bytes', e, '| calls', spend(32) + extra, 'of 304 | AND gates for the points', ands,
      '= %.1f calls of 12 * 1600' % (ands / (12 * 1600)))
