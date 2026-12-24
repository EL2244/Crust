#!/usr/bin/env python3
"""How far the estimates of work in security/generator.md and generator-lock.md move with the fit of unit costs.

Run: python3 code/calc/security/generator-work-spread.py   (numpy; under a minute)
It runs three scripts under each fit of graupel/acyclic_costs.py. The fits with no conversions and with no transforms meet the measured seconds
about as well as the full one, and they put all the weight on one side, so they mark the ends. Control: the full fit gives the stored outputs.
"""
import os
import re
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
LINES = (("generator-forms", "work of an attempt modulo 769^2, over Graupel's", r"work an attempt ([\d.]+) at"),
         ("generator-others", "AES-192, seconds a signature", r"cipher and bits: (\d+) s"),
         ("generator-others", "the same with the lift of the bits", r"cipher and bits: (\d+) s.* adds (\d+) s"),
         ("generator-others", "the cipher over Graupel's generator", r"cipher and bits: \d+ s, or (\d+) times"),
         ("generator-lock-budget", "the verdict under encryption, seconds after c", r"^\| 4\.\d \| .* \| (\d+) \|$"))
for fit in ("all steps", "no conversions", "no transforms"):
    run = lambda name: subprocess.run([sys.executable, HERE / (name + ".py")], env=os.environ | {"FIT": fit}, check=True, capture_output=True, text=True).stdout
    said = {name: run(name) for name in {line[0] for line in LINES}}
    assert all((text == (HERE / (name + ".out")).read_text()) == (fit == "all steps") for name, text in said.items())
    print(fit)
    for name, what, pattern in LINES:
        x = [sum(map(float, m.groups())) for m in re.finditer(pattern, said[name], re.M)]
        print("  %s: %s" % (what, "%g" % x[0] if len(x) == 1 else "%g to %g" % (min(x), max(x))))
