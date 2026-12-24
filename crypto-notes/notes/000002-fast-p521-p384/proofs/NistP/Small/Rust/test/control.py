#!/usr/bin/env python3
"""control.py CORPUS VERDICTS: writes ../promises.txt for ../Promises.lean from the cases of promises.py, and prints those that are left out."""
import os, sys
c, v = sys.argv[1:3]
seen = dict(l.split("\t")[:2] for l in open(v))
out, texts = [], {}
for i, l in enumerate(open(c + "/cases.tsv")):
    f, mode, _, _, args, want, _, _ = l.split("\t")
    if f.startswith("made/promise-") and mode == "r" and args.endswith(",3"): texts.setdefault(f, []).append((args[0], want, seen[str(i + 1)]))
for f, l in texts.items():
    how = [want if s in ("equal", "stuck-aliases", "stuck-junk") else {"refused": "stuck", "refused-aliases": "aliases", "refused-junk": "junk"}.get(s, "-") for _, want, s in l]
    if len(how) != 2: continue
    if "-" in how: print(f[13:-3], *(s for _, _, s in l))
    out.append(f"=== {f[13:-3]} {' '.join(how)}\n" + open(f"{c}/{f}").read())
open(os.path.dirname(os.path.abspath(__file__)) + "/../promises.txt", "w").write("".join(out))
