#!/usr/bin/env python3
"""div.py BINARY: lists the functions of code/core whose machine code divides; each must be in div.allow."""
import re
import subprocess
import sys
from pathlib import Path

allow = {l.split()[0] for l in Path(__file__).with_name("div.allow").read_text().split("\n") if l and l[0] != "#"}
asm = subprocess.run(["objdump", "-d", "--no-show-raw-insn", sys.argv[1]], capture_output=True, text=True, check=True).stdout
at = re.findall(r"^ *([0-9a-f]+):\s+(?:i?div|v?divs|call.*<__u?(?:div|mod)ti3)", asm, re.M)
out = subprocess.run(["addr2line", "-aifC", "-e", sys.argv[1], *at], capture_output=True, text=True, check=True).stdout
found, control = set(), False
for block in re.split(r"^0x\w+\n", out, flags=re.M)[1:]:
    lines = block.split("\n")
    frames = list(zip(lines[0::2], lines[1::2]))
    control |= any("controls.rs" in f for _, f in frames)
    # The innermost frame that is in the core.
    for name, where in frames:
        if m := re.search(r"code/core/src/(.*):(\d+)", where):
            found.add((m[1] + ":" + re.sub(r".*::", "", re.sub(r"(::)?<[^<>]*>$", "", name)), m[2]))
            break
bad = sorted(f for f in found if f[0] not in allow)
for f, line in bad:
    print(f"FAIL  div {f} (line {line}): avoid it, or list it in tools/ct/div.allow if both operands are public")
print("ok    div leak_divide" if control else "FAIL  div: the planted division was not seen")
print(f"div: {len(found)} sites in the core, {len(bad)} not allowed")
sys.exit(bool(bad) or not control)
