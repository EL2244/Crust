#!/usr/bin/env python3
"""gains.py WORK > ../results/MACHINE/gains.csv: for each timed search in WORK (see run.py), the sum of the gains that it recorded for the moves it took,
and the gain of its last schedule over its first, both timed against the text that it was given."""
import glob, os, re, sys
print("kernel,search,tried,taken,recorded_percent,gain_percent")
for path in sorted(glob.glob(sys.argv[1] + "/timed-*/*.log"), key=lambda p: p.split(os.sep)[::-1]):
    log = open(path).read()
    moves = re.findall(r" (\d+)/(\d+)/(-?[\d.]+)%", log)
    first, last = map(float, re.findall(r"new over old ([\d.]+)", log))
    print(os.path.basename(path)[:-4], path.split(os.sep)[-2], *(sum(int(m[k]) for m in moves) for k in (0, 1)), f"{sum(float(m[2]) for m in moves):.1f}", f"{100 * (1 - last / first):.1f}", sep=",")
