"""Blocks of unaided Moulin by the counts of moulin/block.py, with round 3 counted by _carries_count.py."""
import sys
from math import log2
from pathlib import Path
import _carries_count as K

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "moulin"))
import block as B
import costs as C
import engine_modules as M
from _moulin import VOID
from engine_figures import constants, weights

N, RING = K.N, C.engine
OPENED = B.POINTS + 2 * B.LINES + (2816 + 764) * B.BLOCK
EACH = 3315 + 128 + 426 + 320 + 2816 + 256 + 611 + 234 + 2 + 121 * (1 - VOID)
OWN = B.conditions(**B.LONG)[1]
# name: engine, ciphertexts, ties of copies, bits of a cell, more bytes in fields modulo Q_1, chance that the own checks of a party fail (Table 4 of proofs/block-sessions.md)
ROWS = {"ring, 164 bits": (RING, 652, 135168, 114, 0, OWN), "ring, 166 bits": (RING, 643, 33792, 116, 2 * 128 * (42 + 2 * 28) // 8, 1.66e-4), "degree 256": (M.engine, 643, 33792, 114, 0, 1.97e-4)}
ATT = {t: (B.tries("lines")[t], a) for t, a in B.tries("centred").items()}      # attempts for a signature, plain and with the centred row


def block(row, t, how):
    base, cts, copies, cell, more, own = ROWS[row]
    def engine(s, layout, opened, _=114):
        m, (a, b), (c, d) = list(base(s, layout, opened, cell)), K.old(s, 725, opened), how(s, 725, opened)
        m[2] = (m[2][0] - a + c + more, m[2][1] - b + d + more)
        return tuple(m)
    C.engine = engine
    out = B.session(t, cts, 725, OPENED, 8835 + 3 * 2946 + copies + 2 * B.LINES + (2816 + EACH) * B.BLOCK, B.BLOCK, 68)
    C.engine = RING
    return out, (1 - own) ** -t


def later(row, t, how, centred=0):
    (x, again), a = block(row, t, how), ATT[t][centred]
    return tuple(b * again * a / B.BLOCK + o * a * (1 - VOID) for b, o in zip(x, C.online(1)))


first = lambda row, t, how: tuple(b * block(row, t, how)[1] for b in block(row, t, how)[0])


def rows():
    out, size = [], {2: "2 of 3", 17: "17 of 25", 67: "67 of 100"}
    for row, printed in (("ring, 164 bits", (1.79, 1.88, 2.18)), ("ring, 166 bits", (1.79, 1.87, 2.15)), ("degree 256", (2.19, 2.28, 2.62))):
        slots, design = (ROWS[row][1], 725, OPENED), "blocks, " + row
        for t, x in zip(ATT, printed):
            out.append((design, size[t], "later signature", (x * 1e6, None), later(row, t, K.old), later(row, t, K.new), slots))
        out.append((design, "17 of 25", "first signature", ({"ring, 164 bits": 251e6, "ring, 166 bits": 250e6, "degree 256": 306e6}[row], None), first(row, 17, K.old), first(row, 17, K.new), slots))
    for t, x in ((2, (244.89e6, 226.83e6)), (17, (249.35e6, 213.86e6)), (67, (252.33e6, 218.22e6))):
        out.append(("blocks, ring, 164 bits", size[t], "a block", x, block("ring, 164 bits", t, K.old)[0], block("ring, 164 bits", t, K.new)[0], (652, 725, OPENED)))
    out.append(("blocks, degree 256", "17 of 25", "a block", (304.79e6, 271e6), block("degree 256", 17, K.old)[0], block("degree 256", 17, K.new)[0], (643, 725, OPENED)))
    for row, x in (("ring, 166 bits", 1.66e6), ("degree 256", 2.02e6)):
        out.append(("blocks, %s, centred row" % row, "17 of 25", "later signature", (x, None), later(row, 17, K.old, 1), later(row, 17, K.new, 1), (643, 725, OPENED)))
    return out


def room(t, pm, q1=None):
    """log2 of T sp / Q_1 at the hard sizes of masks and phases."""
    c = constants()
    p, nz = c["p"], weights(16) + [3 * weights(16)[-1]]
    phase = 155 * sum(nz) + p[0] // 2
    return log2(t * (t * 155 * sum(pm) + N * (t * t + t) * phase**2) / (q1 or p[0] * p[1] * p[2] * p[3]) + t * t * 2.0**-60)


def checks():
    p = constants()["p"]
    out = [("blocks: 5,805,993 of the 11,878,400 slots of pairs are opened", (OPENED, 725 * N) == (5805993, 11878400))]
    for text, x, bound in (("control, batches of 32 at 128 parties", room(128, B.SHORT["pm"]), -20), ("blocks at 164 bits, 128 parties", room(128, B.LONG["pm"]), -19),
                           ("blocks at 166 bits, 128 parties", room(128, B.LONG["pm"], p[0] * p[1] * p[2] * (2**48 - 527)), -21), ("blocks at degree 256, 128 parties, on the sizes of the ring", room(128, B.SHORT["pm"]), -20)):
        out.append(("room of Lemma 1, %s: 2^%.2f, under 2^%d" % (text, x, bound), x < bound))
    out.append(("control: a modulus of 146 bits leaves a block no room at 128 parties", room(128, B.LONG["pm"], 2**146) > -2))
    return out
