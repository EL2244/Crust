#!/usr/bin/env python3
"""items.py DIR: the definitions of DIR/{Types,Funs}.lean, sorted, without comments, and with one name for what arch and other both offer."""
import re, sys
text = "".join(open(f"{sys.argv[1]}/{f}.lean").read() for f in ("Types", "Funs"))
one = lambda x: re.sub(r"(?<!def )\b(arch\.assembly|arch|other)\.(?=adc|sbb|opaque|escape|prefetch_line|clear_registers|clear_x18|drain|enter|leave|detect|machine|text|ASSEMBLY)", "arch.", x)
items = (" ".join(one(x).split()) for x in re.split(r"/--.*?-/|\nend fastp|\nmutual\n|\nend\n", text, flags=re.S))
print("\n".join(sorted(x for x in items if "def other.ASSEMBLY" not in x)))
