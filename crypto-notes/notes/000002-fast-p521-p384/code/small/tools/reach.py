#!/usr/bin/env python3
"""reach.py DIR: follows all jumps and calls from each entry of asm/machine_x86_64.S. Only fastp_run_open384, which takes public numbers,
may come to arithmetic in floating point, and no code jumps to an address that it computes."""
import re, subprocess, sys
subprocess.run(f"mkdir -p {sys.argv[1]} && cc -shared -nostdlib -Wa,-L -Iasm -o {sys.argv[1]}/reach.so asm/machine_x86_64.S", shell=True, check=True)
PREFIX = r"^((\{\w+\}|notrack|bnd|rep\w*|lock|data16|addr32|rex\S*|[c-gs]s)\s+(?=\S))+"
FLOAT = (r"f|v?(f\w*|h?(add|sub)|addsub|mul|div|r?sqrt\d*|rcp\d*|exp2|min|max|cmp\w*|dp\w*|round|rndscale|reduce|range|scalef|get\w+)[ps][sdh][xyz]?$"
         r"|v?(cvt|u?comi)")
code, entries = {}, {}
for l in subprocess.run(f"objdump -dw --no-show-raw-insn {sys.argv[1]}/reach.so", shell=True, capture_output=True, text=True).stdout.split("\n"):
    if m := re.match(r"([0-9a-f]+) <(fastp_run_\w+)>:", l): entries[m[2]] = int(m[1], 16)
    elif m := re.match(r"\s+([0-9a-f]+):\s+(.*)", l): code[int(m[1], 16)] = re.sub(PREFIX, "", m[2]).split()
after = dict(zip(sorted(code), sorted(code)[1:]))
failed = len(entries) < 2
for name, entry in entries.items():
    todo, seen, floats = [entry], set(), 0
    while todo:
        at = todo.pop()
        if at in seen: continue
        seen.add(at)
        op, *rest = code[at]
        floats += bool(re.match(FLOAT, op))
        if op[0] == "j" or op.startswith("call"):
            if rest[0][0] == "*": sys.exit(f"reach: a computed target at {at:x}")
            todo.append(int(rest[0], 16))
        if not op.startswith(("ret", "jmp", "ud2")): todo.append(after[at])
    if bool(floats) != (name == "fastp_run_open384"): failed = print(f"reach: {name} reaches {floats} instructions in floating point") or True
print("reach: ok" * (not failed))
sys.exit(failed)
