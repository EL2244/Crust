"""Unaided Moulin, with round 3 counted by _carries_count.py. Printed figures are read from the stored outputs of the design's scripts."""
import re
import sys
from pathlib import Path
import _carries_count as K

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "moulin"))
import costs as C
from counts import SIGNS

ENGINE, OUT = C.engine, (HERE.parent / "moulin" / "costs.out").read_text()


def engine(how):
    def f(t, layout, opened, cell=114):
        m, (a, b) = list(ENGINE(t, layout, opened, cell)), how(t, C.EXPECTED[layout][1], opened)
        m[2] = (a + 3584, b + 3584 + 96 * (t - 1).bit_length())
        return tuple(m)
    return f


def cell(t, n, name, how):
    C.engine = engine(how)
    out = C.cell(t, n, name, C.HASHED)
    C.engine = ENGINE
    return out


def printed(t, n, name, label):
    block = OUT[OUT.index("%d of %d, set %s," % (t, n, name)):]
    return tuple(float(x) * 1e6 for x in re.search(re.escape(label) + r" ([\d.]+) / ([\d.]+)", block).groups())


FIGURES = (("one", "later, one attempt a request", "later signature", 32), ("first", "first signature", "first signature", 4), ("key", "key generation", "key generation", "key"),
           ("old", "resharing, old party", "resharing, old party", "reshare"))


def rows():
    out, design = [], "unaided Moulin"
    for t, n, name in ((2, 3, "small"), (3, 5, "small"), (7, 10, "small"), (17, 25, "small"), (67, 100, "large"), (128, 128, "large")):
        a, b = cell(t, n, name, K.old), cell(t, n, name, K.new)
        for key, label, figure, layout in FIGURES:
            slots = (*C.EXPECTED[layout][:2], SIGNS * layout if isinstance(layout, int) else C.OPENED[layout])
            out.append((design, "%d of %d" % (t, n), figure, printed(t, n, name, label), a[key][:2], b[key][:2], slots))
        if t == 17:
            out.append((design, "17 of 25", "later, two attempts at a time", printed(t, n, name, "later, two a request"), a["two"][:2], b["two"][:2], (167, 176, 32 * SIGNS)))
            out.append((design, "17 of 25", "batch of 32", printed(t, n, name, "batch of 32"), a["runs"][32], b["runs"][32], (167, 176, 32 * SIGNS)))
            for i, (s, x) in enumerate(zip((1, 3, 6, 12), re.search(r"signatures: (.*) MB", OUT[OUT.index("17 of 25, set small"):]).group(1).split(", "))):
                out.append((design, "17 of 25", "the set ends after %d" % s, (float(x) * 1e6, None), (a["short"][i], None), (b["short"][i], None), None))
    return out


def checks():
    same = all(ENGINE(t, k, SIGNS * k) == engine(K.old)(t, k, SIGNS * k) for t in (2, 3, 7, 17, 67, 128) for k in C.SIZES)
    return [("unaided Moulin: the count of round 3 without carries is that of costs.py on all batch sizes", same),
            ("unaided Moulin: a batch of 32 has 2,006,912 opened and 876,672 hidden or empty slots of pairs", (32 * SIGNS, 176 * K.N - 32 * SIGNS) == (2006912, 876672))]
