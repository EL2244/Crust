#!/usr/bin/env python3
"""Values that the crate takes from calc/variants/rime_wider_ramp.py, as words that stand in a row in its source (tools/reference.py).

Run: python3 pins.py rows      src/params.rs, the variances and weights of the five rows of the ramp
     python3 pins.py family    src/tests.rs, the first five sets of the family
The script is the source of these numbers, so the rows show that source and crate agree and check neither.
"""
import ast
import contextlib
import io
import re
import runpy
import sys
from pathlib import Path

with contextlib.redirect_stdout(io.StringIO()) as out:
    ramp = runpy.run_path(str(Path(__file__).resolve().parents[2] / "calc" / "variants" / "rime_wider_ramp.py"))
if sys.argv[1] == "family":
    print("sets 5", *(hex(sum(1 << i for i in held)) for held in ramp["family"](25, 17, 30000)[:5]))
else:
    pattern = r"^(\d+) of (\d+), f = (\d+), (?:sizes \[2, 3\]|family of (\d+)).*\n(?:   listed.*\n)?   integers (.*)$"
    for t, n, f, family, integers in re.findall(pattern, out.getvalue(), re.M):
        x, size = ast.literal_eval(integers), 2 if family else 3
        print(t, n, f, family or 0, size, *x["v"], *x["noise"][size], *(x["beta"].get((size, a), 0) for a in range(3)))
