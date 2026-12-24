#!/usr/bin/env python3
"""Lists the Rust functions of an x86-64 program that read a flag which Memcheck does not follow. Use: kept.py PROGRAM

inc and dec keep the carry, and rotations keep sign, zero and parity. Memcheck takes the kept flags for public. The
script follows the code from each such instruction, over jumps, up to a call or to an instruction that sets the flag
anew. It exits 1 if it lists a function.
"""
import re
import subprocess
import sys

SETS = r"(add|adc|sub|sbb|cmp|test|and|or|xor|neg|sh[lr]d?|sa[lr]|i?mul|i?div|bt[crs]?|bs[fr]|[lt]zcnt|popcnt|andn|"
SETS += r"bls\w+|bextr|bzhi|v?u?comis[sd]|fu?comip?|v?ptest|xadd|cmpxchg|rdrand|lock|call|ret|ud2|%s)[bwlq]?\b"
CARRY = r"(adc|sbb|rc[lr]|cmc|lahf|pushf)|(j|set|cmov)n?(b|c|ae|a|be)[wlq]?\b", SETS % "r[oc][lr]"
OTHERS = r"(lahf|pushf)|(j|set|cmov)n?(e|z|s|p|pe|po|l|ge|le|g|a|be)[wlq]?\b", SETS % "inc|dec"

code, place, name = [], {}, ""
for line in subprocess.run(["objdump", "-d", "--no-show-raw-insn", "-C", sys.argv[1]], capture_output=True, text=True, check=True).stdout.splitlines():
    if found := re.match(r" *([0-9a-f]+):\s+(.*)", line):
        place[found[1]] = len(code)
        code.append((found[2], name))
    elif found := re.match(r"[0-9a-f]+ <(.*)>:", line):
        name = found[1]


def is_read(start, reads, sets):
    ways, seen = [start], set()
    while ways:
        at = ways.pop()
        while at < len(code) and at not in seen:
            seen.add(at)
            text = code[at][0]
            if re.match(reads, text):
                return True
            if found := re.match(r"j\w+ +([0-9a-f]+) ", text):
                ways.append(place.get(found[1], len(code)))
            if re.match(sets, text) or re.match(r"(notrack |bnd )?jmp", text):
                break
            at += 1
    return False


names = set()
for at, (text, name) in enumerate(code):
    kept = CARRY if re.match(r"(inc|dec)[bwlq]?\b", text) else OTHERS if re.match(r"r[oc][lr][bwlq]?\b", text) else None
    if kept and "::" in name and is_read(at + 1, *kept):
        names.add(name)
for name in sorted(names):
    print(f"    kept  {name[:100]}")
sys.exit(bool(names))
