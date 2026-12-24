"""Plays on the rules of circulant codes (proofs/cores-circulant.md, Tables A to C and Table 5), each under all rules and with the rules of its row dropped.

Run:  python3 circulant_inputs.py              (about three minutes)
Five or seven holders take messages only. The toy has the true q, five to 15 places and small chains, with b = 5 and r = 9 unless a play names others.
Ranges are those of Lemma 3 on cores, and in the rounding those of section 4.
Real: seeds, points of residues, pads, masks, lists, exact and packed sums, layouts and windows. Terms show whole, and ranks are tested on the whole matrix.
Ideal: set-up, key, Join, dealing, gates with the spoil, the sums of the link, the opening of the top, the values of tags, the test of the low part and the coordinator's copy of the program.
A release is a pass of tags and window. No response is formed. The key shows if the view fixes a sum on s2.
At b = 5 a cell of the adder is far wider than the margin, so a range that is short soon gives a false lift. The last lines run windows at full size, on values, and bound this chance.
The lines on a copied dealer lie outside the model (limit 4 of section 6).
"""
import sys
from math import log2

import numpy as np

import _circulant_full as full
import _circulant_plays as cores
import _circulant_round as rounding
from _circulant import CODES, ranges
from _circulant_parts import Q, World
from _inputs_kit import controls

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def short(ends, margin=196, width=None):
    """A bound on log2 of the chance that an attempt on 1,536 places has a false lift inside the window, if the window reads a range that is short by s points, for each s in ends (one for each end).
    A residue that lies d points past the end of the true range passes only if 16 |c s2| reaches 16 margin - s + d.
    An entry of c s2 is a sum of 49 values, uniform on [-4, 4] or from a discrete Gaussian of this width."""
    one = np.ones(9) if width is None else np.exp(-np.arange(-40, 41) ** 2 / (2 * width ** 2))
    mass = np.ones(1)
    for _ in range(49):
        mass = np.convolve(mass, one / one.sum())
    size = np.arange(len(mass)) - len(mass) // 2
    return log2(1536 / Q * sum(float(mass @ np.maximum(0, s - 16 * (margin - size))) for s in ends))


print("Tables A and B: cores")
controls(check, cores.TABLE, cores.IDLE, cores.HONEST, World)
n = World(0, ["senders"])
check("with two senders from the request the batch then fails", cores.senders(n) and not n.passed)
check("under all rules a spoil shows digits, and none of a group with a line in a live block, on seeds and on dealt values",
      all(cores.apart(World(0), P) for P in (cores.profile(nonce=True, blocks=cores.two), cores.dealt(nonce=True, blocks=[[0, 1, 2], [3, 4, 5], [6, 7, 8]]))))
check("with its whole margin the key with wide entries has releases, and no false lift", all(cores.clean(World(0), P(eta=30000, margin=48 * 30000), 200) for P in (cores.wide, cores.profile)))
n = World(0, ["negative range"])
check("under a negative range a release has a lift past q, and it is still psi' + 16 c s2", cores.until(n, cores.profile(codes=[cores.BELOW], eta=5000, margin=240000), "past q", 600) and "false lift" not in n.seen)
print("Table C: the secret rounding")
controls(check, rounding.TABLE, rounding.IDLE, rounding.HONEST, rounding.Round)
rounding.extra(check)
count = lambda rows: (len(rows), sum(len(r[2]) for r in rows))
print("rows and plays: %d and %d on cores, %d and %d for the rounding; idle rows and plays: %d and %d, %d and %d" % (count(cores.TABLE) + count(rounding.TABLE) + count(cores.IDLE) + count(rounding.IDLE)))
print("Windows at full size")
full.run(check)
print("Short ranges at full size: log2 of a bound on the chance of a false lift in one attempt")
for b in (17, 18, 19):
    up, down = max((r for c in CODES for r in ranges(c, b)), key=sum)
    cell = -(-Q // 2 ** b)
    print("   cores, b = %d, whole margin: one cell short %.0f, no range in place of the widest, (%d, %d), %.0f" % (b, short([cell]), up, down + 16, short([up, down + 16])))
print("   whole ranges: margin 173 in place of 196 %.0f, no margin %.1f" % (short([0, 0], 173), short([0, 0], 0)))
lack = (256, 515, 2323)      # one cell at b = 15; two cells there, or the upper range at weight 3; the upper range at weight 19 and b = 16
print("   the rounding, one end short by %d, %d and %d points: margin 196 %.0f, %.0f, %.0f" % (lack + tuple(short([s]) for s in lack)))
print("   the same at the margin 119 with s2 of width 2.714 (proofs/capped-window.md, section 3): %.0f, %.0f, %.0f, beside %.0f with whole ranges" % (tuple(short([s, 0], 119, 2.714) for s in lack) + (short([0, 0], 119, 2.714),)))
sys.exit(1 if bad else 0)
