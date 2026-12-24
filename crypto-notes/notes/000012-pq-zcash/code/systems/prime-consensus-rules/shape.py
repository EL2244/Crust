#!/usr/bin/env python3
# The shape of the builders' circuits, read from their source: for each level the least number of queries that gives
# 132 bits at the cube-root radius, and the bits of every round.
import os, re, subprocess, sys

here = os.path.dirname(os.path.abspath(__file__))
coding = os.path.join(here, "../../short-proofs/self-verifying-proof-coding")
sys.path.insert(0, coding)
from search import tmin

words = re.search(r"from_words\(&\[(.*?), \d+ << 32 \| (\d+), 3, (.*?)\]", open(here + "/builder/src/circuits.rs").read())
last, v = int(words[2]), [int(x) for x in words[3].split(",")]
levels = [v[i : i + 4] for i in range(0, len(v), 4)]
rest = sum(k for k, *_ in levels[1:])
print("blocks", last << rest >> 1)
for i, (k, d, t, g) in enumerate(levels):
    rest -= k if i else 0
    print(f"level {i}: dimension {last << rest}, height {d}, grinding {g}: {t} queries, least", tmin(last << rest, d, g, 132, "mixed", 1, 0 if i else 2**31))
sys.stdout.flush()
subprocess.run([sys.executable, "-B", coding + "/rounds.py", "cube", ",".join(words.groups()).replace(" ", "")], check=True)
