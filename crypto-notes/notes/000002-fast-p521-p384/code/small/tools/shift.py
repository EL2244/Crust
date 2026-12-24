#!/usr/bin/env python3
"""shift.py [--check]: moves the returns of the x86-64 text off the places of loads of numbers.

The prefetcher of Granite Rapids and Emerald Rapids tells loads by the low ten bits of their place in the code (apart in
gen/x86.go). Returns are the loads to general registers that secret calls have left. One that shares its bits with a load of
any kind from there makes it follow secret words, for some places of the stack. Nops in front move it.
With the bytes behind it they fill a room of fixed size, so that nothing else moves. gen/returns.go keeps their numbers."""
import re, subprocess, sys
FILE, ROOM = "asm/machine_x86_64.S", 32     # room in gen/main.go
RET = re.compile(r"\s+retq?\s*$")
LOAD = re.compile(r"\s+(?:\{\w+\} )?(?!lea|prefetch|nop|call|j|\.)\w+\s[^#/]*\((?!%rsp|%rip)[^)]*\)(\{1to\d+\})?,")
# by field, the units of the others and those that only AMD's cores or Skylake run
NEVER = r"L(avx2|ifma128|plain|open|times521|full384|pair8|invert128|ifma521wide|fastp521avx2|fastp\w+_(zen5|adx))"
OTHER = dict(ifma=r"L(mulx|\w+x(SI|BP)?$|ripple|invert$)", mulx=r"L(ifma|fastp|times|pair|\w+(52|pair)$)")
# Units that load numbers from slots, digits and scratch. The divisions do so by R14, and routines before their first call or
# product; else these load from their frames.
NUMBERS = r"L(table|leave|check|load|store|wadd|reduce|wmul|digits|invert|join52|split52|ripple|\w+x(SI|BP)?$|ifma\d+(get|set|routine|divide|product|square))"
shell = lambda c: subprocess.run(c, shell=True, check=True, capture_output=True, text=True).stdout.split("\n")


def units(text, field, curve):
    """the lines that secret calls on Intel's cores may run: number, and whether a load there is of numbers"""
    out, unit, early = {}, "", False
    for n, l in enumerate(text):
        if l.strip() == "late": break  # the machine for public numbers, which these cores do not run
        if m := re.match(r"/\* (\w+) \(gen/", l):
            unit, early = "L" + m[1], m[1].startswith("fastp")
        early = early and not re.match(r"\s+(call|vpmadd)", l)
        if not re.match(NEVER + "|" + OTHER[field], unit) and {"384": "521", "521": "384"}[curve] not in unit:
            out[n] = early or re.match(NUMBERS, unit) or unit.startswith("Lpair") and "(%r14" in l
    return out


def places(text):
    """of the loads and returns, by line"""
    open("build/shift.S", "w").write("\n".join(f"Lplace{n}: " * bool(RET.match(l) or LOAD.match(l)) + l for n, l in enumerate(text)))
    shell("cc -c -Wa,-L -Iasm -o build/shift.o build/shift.S")
    return {int(l.split("Lplace")[1]): int(l.split()[0], 16) for l in shell("nm build/shift.o") if " Lplace" in l}


def written(nops):
    """the text with these nops, by the number of the return"""
    rows = "".join("\t" + ", ".join(map(str, nops[i:i + 32])) + ",\n" for i in range(0, len(nops), 32))
    open("gen/returns.go", "w").write("package main\n\n// returns has, for each return of the x86-64 text, the nops before it, or −1. tools/shift.py writes it.\n"
                                      "var returns = []int{\n" + rows + "}\n")
    shell("go run ./gen asm")
    return open(FILE).read().split("\n")


def taken(text):
    """for each return that matters, by line: its place and the places of loads of numbers"""
    at, out = places(text), {}
    for field, curve in [(f, c) for f in OTHER for c in ("384", "521")]:
        lines = units(text, field, curve)
        loads = {at[n] % 1024 for n in lines.keys() & at.keys() if lines[n] and not RET.match(text[n])}
        for n in lines.keys() & at.keys():
            if RET.match(text[n]):
                out.setdefault(n, (at[n], set()))[1].update(loads)
    return out


text = open(FILE).read().split("\n")
if not sys.argv[1:]:
    returns = lambda text: [n for n, l in enumerate(text) if RET.match(l)]
    mine = taken(text)
    text = written([0 if n in mine else -1 for n in returns(text)])
    free = {n: next(d for d in range(ROOM) if (p + d) % 1024 not in t) for n, (p, t) in taken(text).items()}
    text = written([free.get(n, -1) for n in returns(text)])
bad = sum(p % 1024 in t for p, t in taken(text).values())
print(bad, "returns share a place")
sys.exit(bad != 0)
