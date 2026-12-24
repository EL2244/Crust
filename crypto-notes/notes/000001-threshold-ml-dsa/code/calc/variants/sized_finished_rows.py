#!/usr/bin/env python3
"""The conditions on rows 81 to 84, which serve finished coins at 2^44 attempts of each party (proofs/glaze-sized-forms.md).
Run: python3 sized_finished_rows.py   (from code/calc/variants; needs numpy, scipy and mpmath; about a quarter of an hour on two cores)

It runs glaze_sized_keys.py on these rows, and glaze_sized_rows.py on them beside rows 41, 44, 46, 66 and 68 and on the three lists, each with its controls.
It prints the lines of these rows and lists and each failure, and adds the terms that lists read.
"""
import contextlib
import io
import runpy

import _glaze_sized as sized
from _sized_lasting import *

if __name__ == "__main__":
    beside, text = [r for r in sized.ROWS if r.no in (41, 44, 46, 66, 68)], io.StringIO()
    sized.LISTS = [(82, 46), (83, 68), (84, 66)]
    with contextlib.redirect_stdout(text):
        for name, sized.ROWS in (("glaze_sized_keys.py", FINISHED), ("glaze_sized_rows.py", beside + FINISHED)):
            runpy.run_path(os.path.join(HERE, name), run_name="__main__")
    print("".join(x for x in text.getvalue().splitlines(True) if re.match(r"[2-6]\. |\w+ +(8[1-4]|46|66|68) |\w+ +lists of|FAIL", x)), end="")
    ok = text.getvalue().count("all conditions and controls hold") == 2
    printed = {21: [100279, 14028, 7109], 16: [173533, 33147, 16181]}
    for r in FINISHED:
        w, p_b = [int(x * 2 ** 24) for p, x in sorted(r.key.weights(r.signers).items()) if p[1] > 1], sized.rippled(r)[1]
        loose = log2(r.units * (2.0 ** -190 + 2.0 ** -169.9 * r.signers + (1 + r.t / r.k) / P ** 4 + 2.0 ** p_b + 2.0 ** -221 + 1 / r.k / P ** 4))
        ok = ok and w[:3] == printed[r.signers] and loose < -92 and r.k % 4 == 0 and log2(r.units / r.k) - 2 * log2(P) > -64
        print("%d | 2^24 gamma for j >= 2: %s (printed %s) | log2 of the terms over attempts but honest failures, on all lists: %.1f; control, the check on two keys: %.1f"
              % (r.no, w, printed[r.signers], loose, log2(r.units / r.k) - 2 * log2(P)))
    print("all conditions and controls hold" if ok else "A CONDITION OR A CONTROL FAILS")
    sys.exit(0 if ok else 1)
