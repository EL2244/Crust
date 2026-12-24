"""The generalized birthday search on scores that the view leaves out (proofs/pingo.md), at 17 signers with f = 8.

Run: python3 pingo_scores_search.py

72 lists of 8,192 scores must give a sum that vanishes modulo a prime of 255 bits. As in the extended tree of Minder and Sinclair
(J. Cryptology 25(2), 2012), short lists are first merged: b bits of choice give a list of 2^s entries with b - s bits cancelled.
Wagner's tree on 16 such lists cancels s bits at each of three levels and 2 s at the last.
"""
from math import log2

LISTS, EACH, PRIME = (17 - 8) * 8, 13, 255
s = (PRIME - LISTS * EACH / 16) / 4
print("choices spread evenly over 16 lists of 2^%.1f: 2^%.1f entries in these, 2^%.1f at all levels" % (s, s + 4, s + log2(30)))
whole = lambda c: log2(8 * 2 ** (5 * EACH - c) + 8 * 2 ** (4 * EACH - c) + 14 * 2 ** ((PRIME - 9 * EACH + c) / 3))
print("eight groups of five lists and eight of four: 2^%.1f entries at all levels" % min(whole(c / 10) for c in range(260)))
print("control, no bits cancelled in the merge: 2^%.1f in the 16 lists, 2^%.1f at all levels" % (PRIME / 5 + 4, PRIME / 5 + log2(30)))
