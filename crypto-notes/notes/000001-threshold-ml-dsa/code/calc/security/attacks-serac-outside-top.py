"""Serac for outside signers: under all rules the coordinator moves the top by one at a few places.

Run:  python3 attacks-serac-outside-top.py   (about two minutes)

The parties and their ideal parts are those of variants/outside_serac_toy.py. The move is fixed before the seeds open, on an approved message.
"""
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the toy needs these)
import mpmath  # noqa: F401
import numba  # noqa: F401

toy = Path(__file__).resolve().parents[1] / "variants" / "outside_serac_toy.py"
sys.path.insert(0, str(toy.parent))
exec(toy.read_text().split("good = [run(")[0], globals().update(__file__=str(toy)) or globals())


def moved(places, runs):
    w, released, valid = small(""), 0, 0
    while released < runs:
        al = w.ready(); B = w.att[al]; top, at = B["jt"].copy(), rng.choice(1536, places, replace=False); top.ravel()[at] = (top.ravel()[at] + 1) % 16
        seeds = w.seeds(al, b"x", B["om"], top)
        try: c = w.told(al, seeds)
        except Refused: w.drop(al); continue
        w1 = w.top(al, B["om"], top, seeds); assert (w1 != B["w1"]).sum() == places
        end = w.finish(al, b"x", c, w1, w.low(al, c)); w.drop(al)
        if end is not None: released, valid = released + 1, valid + end
    print("the top moved by one at %d places: %d of %d releases verify, %d values off the simulator's" % (places, valid, released, w.n["bad"]), flush=True)
    return valid, w.n["bad"]


got = [moved(*x) for x in ((0, 40), (1, 400), (2, 100), (4, 100), (8, 100))]
holds = got[0][0] > 36 and 170 < got[1][0] < 230 and 40 > got[2][0] > got[3][0] > got[4][0] and not any(x[1] for x in got)
print("a hint mends a move at one place about half of the time:", holds)
sys.exit(0 if holds else 1)
