#!/usr/bin/env python3
"""The test that check.sh mutants gives to tools/lean/mutate.py. It fails if the changed Lean definitions for SLH-DSA
disagree with a vector."""

import os, subprocess, sys

import run

sys.path.insert(0, run.CODE + '/../lean')
from changed import link

program = link('shared/standard-vectors/Answers.lean')
run.lean = lambda which: run.process('sh', '-c', f'ulimit -s 1000000; exec {program} {which} 2> /dev/null')
run.folders = [run.HERE]
changed = {name.split('.')[0] for name in os.environ['MUTANT_MODULES'].split()}
rows = [row for row in run.DEFINITIONS if 'slh' in row[1]]
holds = lambda row: all(os.path.isdir(f'{run.CODE}/../lean/{row[0]}/{top}') for top in changed)
for folder, ops, sets, forms, options, make in list(filter(holds, rows)) or rows:  # the folder of the change
    formed = [run.in_form(c, forms.split()) for c in run.cases() if c.op in ops.split() and c.set in sets]
    cases = [c for c in formed if c and run.fits(c, options)]
    assert cases
    ask = make()
    try:
        for i in range(0, len(cases), 8):
            if not all(run.agrees(*pair) for pair in zip(cases[i : i + 8], ask(cases[i : i + 8]), strict=True)):
                sys.exit(1)
    except subprocess.CalledProcessError:
        sys.exit(137)  # the program has stopped, which is no verdict
