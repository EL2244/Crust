#!/usr/bin/env python3
"""lean_assignment.py FILE FIRST: prints an assignment, as the program assign writes it, as Lean data. FIRST is the first block that the circuit uses.

Of each block it keeps the words from 166 on. Lean computes the words before them. Equal blocks are written once."""
import struct, sys

data = open(sys.argv[1], 'rb').read()
words = struct.unpack(f'<{len(data) // 8}Q', data)[1:]
blocks = [words[b + 166:b + (200 if any(words[b + 193:b + 200]) else 193)] for b in range(256 * int(sys.argv[2]), len(words), 256)]
assert not any(x for i, x in enumerate(words) if i % 256 >= 200 and i >= 256 * int(sys.argv[2]))
distinct = list(dict.fromkeys(blocks))
print('/-! Written by code/systems/sealed-cell-design/circuit-checks/lean_assignment.py from an assignment of the prototype. -/')
print('namespace KernelRun.Assignment\n/-- words 166 to 192 of the distinct blocks, or to 199 where the block holds more -/')
print('def distinct : List (List (BitVec 64)) := [' + ',\n  '.join('[' + ', '.join(map(hex, b)) + ']' for b in distinct) + ']')
print(f'/-- for each block, its place in that list -/\ndef places : List Nat := {[distinct.index(b) for b in blocks]}\nend KernelRun.Assignment')
