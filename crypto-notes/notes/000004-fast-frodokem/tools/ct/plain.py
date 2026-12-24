#!/usr/bin/env python3
"""plain.py --tools DIR [CONFIGURATION]: the plain loads of the compiled Rust that read a value which depends on an input.

A plain load is a pop, or a mov of 64 or 32 bits or a movzx of one byte to a general-purpose register
from a base register and a constant. The release build runs as in the mode values of check.py, for the
six FrodoKEM sets in the configuration icx unless another is named. A line has the source line, the
operations that reach it, the number of such instructions, and the most bits that differed in one.
The first lines count the plain loads in each routine, whatever they read.
"""
import argparse
import re
import tomllib
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import check

PLAIN = re.compile(r"(?:(?:mov[lq]?|movzb[lq])\s+(?:-?0x[0-9a-f]+)?\(%r(?!ip)\w+\),|pop\s+)%(\w+)$")
OPERATIONS = ("generate", "import", "encapsulate", "decapsulate")

parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
parser.add_argument("--tools", type=Path)
parser.add_argument("configuration", nargs="?", default="icx", choices=check.CONFIGURATIONS["x86_64"])
args = parser.parse_args()
expected = tomllib.loads((check.HERE / "expected.toml").read_text())
out = check.HERE / "out" / "plain"
out.mkdir(parents=True, exist_ok=True)
tools = check.Tools(args.tools and args.tools.resolve(), out)
binary = check.build(tools, check.HERE.parents[1] / "code", out, "x86_64", "release", True).static
for start, end, name in binary.routines:
    texts = (text.strip() for a, (_, text) in binary.instructions.items() if start <= a < end)
    if not name.endswith("_stub"):
        print(f"{name} | {sum(bool(PLAIN.match(text)) for text in texts)}")
cases = [c for c in expected["cases"] if re.fullmatch(rf"frodo\d+-?(aes|shake)-({'|'.join(OPERATIONS)})", c)]
assert len(cases) == 24, cases

found = defaultdict(lambda: (set(), set(), [0]))
with ThreadPoolExecutor() as pool:
    traces = pool.map(lambda c: binary.trace(args.configuration, c, expected, True), cases)
    for case, trace in zip(cases, traces):
        loads = {a: m for a in trace.values if binary.mnemonic(a) and (m := PLAIN.match(binary.instructions[a][1].strip()))}
        for address, frames in binary.frames(loads).items():
            callers = [f for f in frames if not f.function.endswith(("load_le64", "store_lanes"))]
            site = check.site_of(callers, binary.source_line)
            register, _ = check.x86_register(loads[address][1])
            after = trace.before.get(address + binary.instructions[address][0], {})
            operations, addresses, bits = found[site.file, site.function, site.text]
            operations.add(case.rsplit("-", 1)[1])
            addresses.add(address)
            bits[0] = max(bits[0], after.get(register, 0).bit_count())
print()
for (file, function, line), (operations, addresses, bits) in sorted(found.items()):
    if "harness::" in line:
        continue
    names = " ".join(o[:3] for o in OPERATIONS if o in operations)
    print(f"{file} {function} | {line} | {names} | {len(addresses)} | {bits[0]}")
