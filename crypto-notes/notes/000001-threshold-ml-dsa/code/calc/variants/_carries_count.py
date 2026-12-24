"""Bytes of round 3 of the ring engine for one party, sent and received, for Multiply without carries and with carries (proofs/engine-carries.md, section 4).
A row is (design, setting, figure, printed, old, new, slots): printed is what the note prints, old and new are what a part counts without and with carries (some rows take printed for old), each as (sent, received) in bytes, and slots is (ciphertexts, pairs, opened slots), with None where there is no layout."""
N = 16384
size = lambda count, bits: (count * bits + 7) // 8
word = lambda t: (t**11 - 1).bit_length()                      # eleven digits below t
digits = lambda count, t: size(-(-count // 11), word(t))
PLANT = {"digit": 0, "share": 1}                               # planted changes: more bits in a word of digits; no share at an opened slot


def old(t, pairs, opened, n=N, value=44, top=40):
    """A masked term in each slot; opened slots return to all, hidden ones to one party each (a mean over parties)."""
    return size(pairs * n, top + (15 * t).bit_length()), size(opened, value) + (pairs * n - opened) * value / 8 / t


def new(t, pairs, opened, n=N, value=44, top=40):
    """A digit in each slot and a share in each opened one; the carries of each pair go to one party (all pairs are counted, also those with no hidden slot)."""
    d = size(-(-pairs * n // 11), word(t) + PLANT["digit"])
    return d + PLANT["share"] * size(opened, value), size(opened, value) + d / t


def saved(t, pairs, opened, **k):
    a, b = old(t, pairs, opened, **k), new(t, pairs, opened, **k)
    return a[0] - b[0], a[1] - b[1]
