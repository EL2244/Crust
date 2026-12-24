#!/usr/bin/env python3
"""blank.py IN.so OUT.so: a copy of an adapter for the C implementation in which no-ops stand for all instructions on 512-bit registers in its assembly,
so that a mispredicted branch cannot reach one.  For processors on which no 512-bit code is selected.  The rows of the copy are named blank."""
import re, subprocess, sys

b = bytearray(open(sys.argv[1], 'rb').read())
head = subprocess.run(['objdump', '-h', sys.argv[1]], capture_output=True, text=True, check=True).stdout
_, address, _, offset = (int(x, 16) for x in re.search(r'\.text +(\w+) +(\w+) +(\w+) +(\w+)', head).groups())
n = 0
for l in subprocess.run(['objdump', '-d', '-w', '-j', '.text', sys.argv[1]], capture_output=True, text=True, check=True).stdout.split('\n'):
    m = re.match(r' *(\w+):\t([0-9a-f ]+)\t(.*)', l)
    if m and '%zmm' in m[3]:
        at, size = int(m[1], 16) - address + offset, len(m[2].split())
        b[at:at + size] = b'\x90' * size
        n += 1
assert b.count(b'\0small\0') == 1
open(sys.argv[2], 'wb').write(b.replace(b'\0small\0', b'\0blank\0'))
print(n, 'instructions')
