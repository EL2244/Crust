#!/usr/bin/env python3
"""used_forms.py FILE..: the distinct instruction forms of AT&T assembly files, with addresses moved
into the test buffer (one line for each mnemonic, kinds of operands and immediate)."""
import re, sys
seen = {}
for p in sys.argv[1:]:
    for l in re.sub(r"/\*.*?\*/", "", open(p, errors="replace").read(), flags=re.S).split("\n"):
        l = re.sub(r"^[\w.$]+:", "", l.split("#")[0].split("//")[0].strip()).strip()
        if not l or l[0] in "./*" or l.startswith("FASTP_"): continue
        l = re.sub(r"^(call\w*|j[a-z]+)\s+[^*].*", r"\1 T", l)
        l = re.sub(r"[^\s,{}]*\(%rip\)", "D(%rip)", l)
        l = re.sub(r"([-+\w]+)\((?!%rip)", lambda m: "%d(" % (sum(int(t, 0) for t in re.findall(r"-?\w+", m.group(1))) % 64), l)
        key = re.sub(r"%([xyz]mm|k)\d+", r"%\1", re.sub(r"-?\d*\(.*?\)", "M", re.sub(r"\s+", " ", l)))
        key = re.sub(r"%(r[a-ds][xip]|r\d+)\b", "%r", re.sub(r"%(e[a-ds][xip]|r\d+d)\b", "%e", key))
        seen.setdefault(key, l)
print("\n".join(seen.values()))
