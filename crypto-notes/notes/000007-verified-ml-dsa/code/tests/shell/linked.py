#!/usr/bin/env python3
"""linked.py PROGRAM FOLDER..: the program holds the bytes of each FOLDER/image.bin once, aligned, in memory that cannot be written, with a local symbol
at each entry; no raw entry is global, no two segments share a page, and the stack is not executable."""
import struct, subprocess, sys
exe = sys.argv[1]; d = open(exe, 'rb').read()
nm = {tuple(x.split()) for x in subprocess.run(['nm', exe], capture_output=True, text=True).stdout.split('\n')}
at, (size, n) = struct.unpack_from('<Q', d, 32)[0], struct.unpack_from('<HH', d, 54)
segs = [struct.unpack_from('<IIQQQQQQ', d, at + size * i) for i in range(n)]
pages = sorted((s[3] // 4096, (s[3] + s[6] + 4095) // 4096) for s in segs if s[0] == 1)
ok = all(x[1] <= y[0] for x, y in zip(pages, pages[1:])) and [s[1] for s in segs if s[0] == 0x6474e551] == [6]
ok &= not any(len(x) == 3 and x[1] != 't' and x[2].startswith('mldsa_') for x in nm)
for f in sys.argv[2:]:
    img = open(f + '/image.bin', 'rb').read(); p = d.find(img)
    here = [s for s in segs if s[0] == 1 and s[2] <= p and p + len(img) <= s[2] + s[5]]
    ok &= d.count(img) == 1 and len(here) == 1 and here[0][1] == 5
    if not ok: break
    a = p - here[0][2] + here[0][3]
    ok &= a % 64 == 0 and all(('%016x' % (a + int(w[2])), 't', 'mldsa_' + w[1]) in nm for w in map(str.split, open(f + '/image.spec')) if w[0] == 'entry')
print('linked:', len(sys.argv) - 2, 'binaries byte for byte, entries local,', 'passed' if ok else 'FAILED'); sys.exit(not ok)
