"""Seconds of one core for the streams of rows, read from the stored rows of glaze-lasting in benchmarks/rows (TurboSHAKE256, four streams side by side).
A rate divides the whole time of a stored step by its streams, so it also holds the other work of this step. The main form is not built, and takes the rate of the late set-up."""
import json
from pathlib import Path

import _lasting_setup as setup

NOTE = Path(__file__).resolve().parents[3]


def stored(design, what, **setting):
    """The one stored row whose setting has these words, and lacks those given as None."""
    rows = map(json.loads, (NOTE / "benchmarks" / "rows" / (design + ".jsonl")).read_text().splitlines())
    (row,) = [x for x in rows if x["what"] == what and all(x["setting"].get(k) == v for k, v in setting.items())]
    return row["value"] / 1e3


late = lambda n, t: setup.Form(parties=n, signers=t, degree=256, rank=32, bits=132, **setup.LATE)
SETUP = {n: (stored("glaze-lasting", "cpu-party-setup", n=n, generated=None), setup.streams(late(n, t))) for n, t in ((10, 7), (19, 13), (25, 17))}      # seconds, and bytes of stream
BYTE = SETUP[25][0] / SETUP[25][1]
