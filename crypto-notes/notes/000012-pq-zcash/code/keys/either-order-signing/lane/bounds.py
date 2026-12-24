"""The rounds of the lane, and the sum of their errors of 2^-132 each. Run build.sh first."""
import re
import subprocess
from math import log2
from pathlib import Path


for scheme, form, sizes in ("", "top", (7, 10, 12)), ("", "plain", (10,)), ("-many", "top", (7, 10, 12)), ("-many", "plain", (10,)):
    for L in sizes:
        out = subprocess.run([Path(__file__).parent / f"bin/alone{scheme}", form, str(L)], capture_output=True, text=True, check=True).stdout
        rounds = int(re.search(r"rounds (\d+)", out)[1])
        print(f"{scheme[1:] or 'one'}, {form} form, {2**L} slots: {rounds} rounds, errors sum to at most 2^{log2(rounds) - 132:.2f}")
