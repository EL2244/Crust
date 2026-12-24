#!/usr/bin/env python3
"""variant.py plain|fenced|stamped CRATE: rewrites the x86-64 assembly in a copy of code/.

plain: a word of the frame comes back by a mov, not by way of a vector register. This breaks the rule, and is
the control of the test. fenced keeps the rule with an LFENCE after each group of such loads. stamped: the
routines that make rows of A with SHAKE write the clock to a table, which the test reads.
"""
import pathlib
import re
import sys

PAIR = r"\tvpbroadcastq (\d+\(%rsp\)), (%xmm\d+)\n\tvmovq \2, (%r\w+)\n"
GROUP = rf"(?:{PAIR}(?:\t\.cfi.*\n)*)+"
STAMP = "mov %rdx, %r11; rdtsc; movabs $1 << 44, %r10; mov %eax, (%r10,%rcx,4); mov %r11, %rdx"
crate = pathlib.Path(sys.argv[2]).resolve()
if crate == pathlib.Path(__file__).resolve().parents[2] / "code":
    sys.exit("CRATE has to be a copy of code/")
changed = 0
for path in crate.glob("src/*/asm/x86_64/*.s"):
    text = before = path.read_text()
    if sys.argv[1] != "stamped":
        fence = {"plain": "", "fenced": "\tlfence\n"}[sys.argv[1]]
        text = re.sub(GROUP, lambda group: re.sub(PAIR, r"\tmov \1, \3\n", group[0]) + fence, text)
    elif path.name.startswith("shake_rows"):
        text = text.replace("\tendbr64\n", f"\tendbr64\n\t{STAMP}\n")
    path.write_text(text)
    changed += text != before
sys.exit(0 if changed else "variant.py: nothing was changed")
