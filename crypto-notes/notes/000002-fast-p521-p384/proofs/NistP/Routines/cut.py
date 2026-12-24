#!/usr/bin/env python3
"""cut.py MACHINE.S LABEL OUT.S [STACK]: the pieces of code and data that LABEL reaches in the text that Small/X86/text.py writes.  A theorem on OUT.S counts for the machine through Small/Routine/Linked, where Reloc places it."""
import re, sys
src, label, out = sys.argv[1:4]
L = open(src).read().split("\n"); d = next(i for i, l in enumerate(L) if l.startswith("FASTP_RODATA"))
def pieces(lines, ends):
    r, cur = [], []
    for l in lines:
        if ends(l, cur): r.append(cur); cur = []
        cur.append(l)
    return r + [cur]
code = [[l for l in p if l != "  int3" or any(x.startswith("  jmp") for x in p)] for p in pieces(L[3:d], lambda l, cur: cur and cur[-1].split()[:1] in (["ret"], ["ud2"], ["jmp"] * (".p2align" in l)))]
e = next((i for i in range(d, len(L)) if L[i].startswith("FASTP_TEXT")), len(L))
data = pieces([l for l in L[d:e] if l], lambda l, cur: l.startswith("FASTP_RODATA"))      # whole blocks, as Reloc places them
home = {l[:-1]: p for p in map(tuple, code + data) for l in p if l.endswith(":")}
todo, seen = [home[label]], []
while todo:
    p = todo.pop()
    if p not in seen: seen.append(p); todo += [home[w] for l in p for w in re.findall(r"\bL\w+", l) if w in home]
named = {label} | {w for p in seen for l in p if not l.endswith(":") for w in re.findall(r"\bL\w+", l)}
first = lambda p: next((i for i, l in enumerate(p) if l.startswith("  ") and l[2] != "."), 0)
pick = lambda ps: [l for p in map(tuple, ps) if p in seen for i, l in enumerate(p) if not l.startswith(("FASTP_LOCAL", "FASTP_END")) and (i >= first(p) or l[-1] != ":" or l[:-1] in named or ps is data)]
text = "\n".join(L[:1] + ["FASTP_TEXT cut_text"] + pick(code) + pick(data)) + "\n"
for n in sys.argv[4:]: text = text.replace(label + ":\n", label + ":\n#@ stack %s\n" % n)      # what the caller grants
open(out, "w").write(text)
