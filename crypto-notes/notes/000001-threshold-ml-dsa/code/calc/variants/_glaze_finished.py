"""Rows and counts of proofs/glaze-finished-coins.md: Glaze on a pool of finished coins that all makers hold in Shamir points."""
from _glaze_groups import *
from _glaze_groups import ROWS as OLD

NEW = [
    Grouped(151, F87, 17, 25, 21, 102500, 24500, 50000, 3444, 70, 762000000, 128, 0, 1490, 10, 4, 1004, 4096, 4, LESS),
    Grouped(152, F87, 17, 25, 25, 100000, 24000, 50000, 2737, 44, 687000000, 128, 0, 1295, 10, 4, 1006, 4096, 4, LESS),
    Grouped(153, F87, 13, 19, 16, 100000, 24000, 50000, 3173, 80, 732000000, 128, 80, 1194, 9, 4, 1006, 4096, 3, LESS),
]
FAR = {151: 1490, 152: 1490, 153: 1194}  # the level from which far is formed, in thousandths of a nat
by = {r.no: r for r in OLD + NEW}
quorum = lambda makers, t: -(-(makers + t) // 2)
VALUES, SLOTS_MORE, OPEN_MORE = 44, 11, 9  # values of a quartet; slots and openings of a coin beside its sources and the masks of its program
