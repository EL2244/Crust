#!/usr/bin/env python3
"""Segments and pads of the block proof's seven formats, from the shape of the clients' program."""

# groups of calls, segments of hints, units of two segments
CALLS, HINTS, UNITS, LG_SLOTS, LG_ANCHORS = 14, 29, 30, 20, 13
FORMATS = [
    (23040, 20, 42),
    (44800, 21, 41),
    (88320, 22, 41),
    (176384, 22, 50),
    (354304, 23, 49),
    (708608, 23, 63),
    (1413120, 24, 63),
]  # k, lg n, t


def lg(n):
    return (n - 1).bit_length()


print("indices of segments that step 6 reads:", 2 * CALLS + HINTS, "of", 2 << lg(UNITS))
for g, (k, lg_n, t) in enumerate(FORMATS):
    # the four low segments, and zero segments up to a multiple of 2^g
    low = ((3 >> g) + 1) << g
    segments = ((4 * CALLS + HINTS) << g) + low + 1  # the last one holds the pad and ring places
    call_bits, list_bits = 9 + lg(CALLS) + g, 11 + g
    layers = 4 * 2 * (call_bits + 13) + 4 + 3 * 28 + 2 * 4  # steps 1 and 2
    trees = list_bits * (list_bits - 1) + 2 + 2 * LG_ANCHORS + 8 * list_bits + 12  # steps 3 and 4
    singles, pairs = layers + trees, 4 + list_bits + 4
    row_pads = 68 + 3 * g + 3 * LG_SLOTS + 2 * lg(UNITS)
    assert singles == 542 + 37 * g + g * g and pairs == 19 + g and row_pads == 138 + 3 * g
    print(
        f"g {g}: k/256 {k // 256}, lg n {lg_n}, t {t}; segments {segments}, fit {256 * segments <= k};"
        f" singles {singles} of 852, pairs {pairs} of 28, pads from pi {row_pads} of 192; codimension {t + 4 * 13} of 125"
    )
