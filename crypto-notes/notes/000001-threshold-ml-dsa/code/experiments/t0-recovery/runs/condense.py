#!/usr/bin/env python3
"""Condenses the logs in a folder that run.sh wrote to one line of JSON for each key, then one for each run of cube.py.
Use, from code/: python3 experiments/t0-recovery/runs/condense.py FOLDER > calc/security/_ladder-t0-runs.jsonl"""
import ast, json, re, sys
from pathlib import Path

read = ast.literal_eval
for path in sorted(Path(sys.argv[1]).glob("*.txt"), key=lambda p: int(p.stem.split("-")[-1])):
    t = path.read_text()
    field = lambda name: read(re.search(name + r" (\[.*\]|[0-9.]+)", t)[1].split(" band")[0])
    key, signer, n = re.search(r"key (\d+) signer (\S+) signatures (\d+)", t).groups()
    # A step: signatures, wrong coefficients in the six candidates, and the first letters of the eleven verdicts.
    steps = [[int(a), sum(read(b)[:6]), "".join(v[0] for v in read(c))]
             for a, b, c in re.findall(r"^step (\d+) wrong (\[.*?\]) error \S+ verdicts (\[.*?\])", t, re.M)]
    lines = [(int(a), read(b), read(c)) for a, b, c in re.findall(r"^projection (\d+) wrong (\[.*?\]) squares (\[.*?\])", t, re.M)]
    # The projection: signatures, wrong coefficients and the largest squared distance; all eight squares at powers of 2 and last.
    coarse = [[a, sum(b[:6]), float(f"{max(c[:6]):.3g}")] for a, b, c in lines if a <= 2621440]
    squares = [[a, c] for a, b, c in lines if a & (a - 1) == 0 or a == lines[-1][0]]
    seconds = [float(re.search(s + r" ?([0-9.]+)", t)[1]) for s in ("six searches", r"six polynomials\)")]
    print(json.dumps(dict(key=int(key), signer=signer, n=int(n), steps=steps, projection=coarse, squares=squares,
                          least=read(re.search(r"needed\) (.*)", t)[1]), plus=field("plus"), minus=field("minus"),
                          cell0=field("cell0"), band=field("band"), hints=field("hints"), mean=field("model mean"),
                          ratio=field("ratio"), passes=field("pass"), most=field("most"), low=field("least"),
                          spectrum=field("spectrum"), seconds=seconds, rows=field("most rows"),
                          kb=int(re.search(r"VmHWM:\s*(\d+)", t)[1])), separators=(",", ":")))
for path in sorted(Path(sys.argv[1]).glob("cube-*.log")):
    found = re.findall(r"radius (\S+) signatures (\d+)", path.read_text())
    print(json.dumps(dict(cube=path.stem[5:], **{r: int(n) for r, n in found}), separators=(",", ":")))
