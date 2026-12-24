"""The bits left when a block proof's bodies can be read only by rewinding it.

Collisions of 32-byte values then have to be excluded for the whole time t of the extraction, which adds t / 2^127.
"""
from math import log2

from long_block import COLUMN_GRINDING, columns, levels

WORK = 127  # half the birthday level of 32 bytes, as in bound.py
_, _, dimension, length = levels(1024)[0]
opened = columns(dimension, length, COLUMN_GRINDING[0])


def bits(cost, grinding):
    """log2 T at which cost * 2^-grinding * T^2 / 2^WORK reaches 1/2."""
    return (WORK - 1 + grinding - log2(cost)) / 2


print(f"level 0 at 1,024 slots: dimension {dimension}, length {length}, {opened} columns opened")
for grinding in (16, 22):
    print(f"grinding {grinding}: {bits(5 * 4 * length, grinding):.1f} bits by Lemma 6 of the short batch proof "
          f"(cost 20 n_0); {bits(2 / 3 * dimension / opened, grinding):.1f} bits if k_0 / t_0 undone reruns were enough")
