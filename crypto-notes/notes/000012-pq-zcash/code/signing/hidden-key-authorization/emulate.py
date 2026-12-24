# Runs device.elf on key.bin in a Cortex-M4 emulator; prints code and RAM bytes, instructions, modelled cycles (a cost
# table without wait states, no bound for a board) and stack; writes device.sig.
import os, struct, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../shared/cortex-emulator')
from core import Core, SP, LR

d = open('device.elf', 'rb').read()
ent, ph = struct.unpack('<II', d[24:32])
n = struct.unpack('<H', d[44:46])[0]
# Loads cost 2 and stores 1 wherever they stand, a division 1, and every branch 3, taken or not.
u = Core(load_paired=2, store=1, divide=1, taken=0, branch=2)
u.map(0, 1 << 20, 'rwx')
u.map(0x20000000, 1 << 16, 'rw', b'\xa5' * 65536)
u.map(0x30000000, 1 << 16, 'rw', open('key.bin', 'rb').read())
code = -ph - 32 * n
ram = 0  # the first segment also holds the ELF headers
for i in range(n):
    t, o, va, pa, fs, ms = struct.unpack('<6I', d[ph + 32 * i : ph + 32 * i + 24])
    if t == 1:
        u.write(va, d[o : o + fs])
        code += fs
        ram += ms - fs
print('code bytes', code, 'static RAM', ram)
u.r[SP] = 0x20010000
u.r[LR] = 0xF0001
assert u.run(ent, 0xF0000) == 'reached'
print('instr', u.steps, 'cycles(model)', u.cycles, 'stack', len(u.read(0x20000000, 65536).lstrip(b'\xa5')))
c, z = struct.unpack('<II', u.read(0x30000080, 8))
print('calls', c)
open('device.sig', 'wb').write(u.read(0x30000100, z))
