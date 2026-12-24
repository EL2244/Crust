#!/usr/bin/env python3
"""cut.py LEAN AENEAS FILE: prints FILE. In place of a line "--#cut lean/NAME A B" or "--#cut aeneas/NAME A B" it prints the lines A to B of
NAME.lean in the folder LEAN (the source of the toolchain) or AENEAS (the library), whose hash must be that in cut.sha256.
"OLD => NEW" at the end of such a line replaces the first OLD."""
import hashlib, os, re, sys
folder = dict(lean=sys.argv[1], aeneas=sys.argv[2])
pinned = dict(reversed(x.split()) for x in open(os.path.dirname(os.path.abspath(__file__)) + "/cut.sha256"))
for line in open(sys.argv[3], encoding="utf-8"):
    if line.startswith("--#cut"):
        m = re.fullmatch(r"--#cut ((lean|aeneas)(/[\w/]+)) (\d+) (\d+)(?: (.+) => (.+))?\n", line) or sys.exit("not understood: " + line)
        text = open(folder[m[2]] + m[3] + ".lean", "rb").read()
        if hashlib.sha256(text).hexdigest() != pinned.get(m[1] + ".lean"): sys.exit(m[1] + " is not the pinned file")
        part = "".join(text.decode().splitlines(True)[int(m[4]) - 1:int(m[5])])
        if not part or (m[6] or "") not in part: sys.exit("not found: " + line)
        line = part.replace(m[6] or "", m[7] or "", 1)
    sys.stdout.buffer.write(line.encode())
