# usage: emulate.py elf seed out [blocks|mem]. Cycle model of the device code (Cortex-M4 manual, zero wait states, str = 2 unless pipelined).
# The last argument prints a hash of the executed blocks, with mem also of the memory addresses.
import os, sys, struct, subprocess, bisect

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)) + '/../../../shared/cortex-emulator')
from core import Core, SP

top = 0x20010000


def mk(elf, s=1):
    d = open(elf, 'rb').read()
    uc = Core()
    uc.map(0x08000000, 1 << 16, 'rx')
    uc.map(0x20000000, 1 << 16, 'rwx')
    uc.map(0x60000000, 4096, 'r')
    ent, ph = struct.unpack_from('<II', d, 24)
    sg = []
    for i in range(struct.unpack_from('<H', d, 44)[0]):
        t, o, va, pa, fs, ms = struct.unpack_from('<6I', d, ph + 32 * i)
        if t == 1 and va >= 0x08000000:
            uc.write(va, d[o : o + fs])
            sg.append(ms)
    uc.write(top - 8192, b'\xa5' * 8192)
    uc.write(0x60000000, struct.pack('<32I', *[(i * 0x9E3779B9 + s) & 0xFFFFFFFF for i in range(32)]))
    uc.r[SP] = top
    uc.c.fpu = 1
    return uc, ent | 1, sg


if __name__ == '__main__':
    uc, ent, sg = mk(sys.argv[1], int(sys.argv[2]))
    marks = [(0, 0, 0)]
    out = []

    def port(a, v):
        if a & 4:
            return out.append(v)
        marks.append((v, uc.cycles, uc.trace))
        uc.c.trace = 0
        if v >= 98:
            uc.stop()

    uc.port(0x40000000, 4096, port)
    uc.count(0x08000000)
    if sys.argv[4:] == ['mem']:
        uc.watch(0x08000000)
        uc.watch(0x20000000)
    assert uc.run(ent) == 'stopped'
    ph = {}
    for a, b in zip(marks, marks[1:]):
        ph[a[0]] = ph.get(a[0], 0) + b[1] - a[1]
    print(' '.join('%s %.3f' % ('in wit trees cons prod chi open'.split()[k], v / 1e6) for k, v in ph.items()))
    if len(sys.argv) > 4:
        print('trace %04x' % (hash(tuple(m[2] for m in marks)) & 65535))
    print(
        'total Mcyc %.2f Minstr %.2f flash %d static %d stack %d out %d end %d'
        % (
            uc.cycles / 1e6,
            uc.steps / 1e6,
            sg[0],
            sg[1],
            len(uc.read(top - 8192, 8192).lstrip(b'\xa5')),
            4 * len(out),
            marks[-1][0],
        )
    )
    open(sys.argv[3], 'wb').write(struct.pack('<%dI' % len(out), *out))
    sy = sorted(
        (int(l.split()[0], 16) & ~1, l.split()[2])
        for l in subprocess.check_output(['llvm-nm', sys.argv[1]], text=True).splitlines()
        if l.split()[1] in 'tT' and not l.split()[2].startswith('$')
    )
    f, counts = {}, uc.counts(0x08000000)
    nb = {a: k for a, (k, x) in counts.items()}
    for a, (k, x) in counts.items():
        s = sy[bisect.bisect(sy, (a, '~')) - 1]
        f[s] = f.get(s, 0) + x
    print(
        ' '.join(
            '%s %.2f(%d,%d)' % (k[1], v / 1e6, nb.get(k[0], 0), v / max(1, nb.get(k[0], 0)))
            for k, v in sorted(f.items(), key=lambda t: -t[1])[:14]
        )
    )
