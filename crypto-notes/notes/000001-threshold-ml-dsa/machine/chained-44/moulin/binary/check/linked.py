"""linked(exe, folder, pre): the program exe (not stripped) holds the bytes of folder/image.bin at the symbol pre followed by _image, in memory that cannot be
written, with one global symbol for each entry; no symbol is wrapped (the static C library for AArch64 names its start __wrap_main), no two segments share a page, and the stack is not executable."""
import sys
if not sys.flags.isolated: del sys.path[0]  # no module from this folder
import re, struct, subprocess
def linked(exe, folder, pre):
    d, img = open(exe, 'rb').read(), open(folder + '/image.bin', 'rb').read()
    nm = [x.split()[-3:] for x in subprocess.run(['nm', exe], capture_output=True, text=True).stdout.split('\n') if x.strip()]
    want = {pre + '_image': 0, **{pre + '_' + w[1]: int(w[2]) for w in map(str.split, open(folder + '/image.spec')) if w[0] == 'entry'}}
    mine = sorted(x for x in nm if x[-1].split('@')[0] in want)
    at, (size, n) = struct.unpack_from('<Q', d, 32)[0], struct.unpack_from('<HH', d, 54)
    segs = [struct.unpack_from('<IIQQQQQQ', d, at + size * i) for i in range(n)]
    load = sorted((s[3] // 4096, (s[3] + s[6] + 4095) // 4096) for s in segs if s[0] == 1)
    a = next((int(x[0], 16) for x in mine if x[1:] == ['T', pre + '_image']), -1)
    here = [s for s in segs if s[0] == 1 and s[3] <= a and a + len(img) <= s[3] + s[5]]
    if not (len(here) == 1 and here[0][1] == 5 and a % 16 == 0 and d[a - here[0][3] + here[0][2]:][:len(img)] == img and
            mine == sorted(['%016x' % (a + v), 'T', k] for k, v in want.items()) and not any(re.match('__(wrap|real)_(?!main$)', x[-1]) for x in nm) and
            all(x[1] <= y[0] for x, y in zip(load, load[1:])) and [s[1] for s in segs if s[0] == 0x6474e551] == [6]):
        sys.exit('the binary is not linked as it is: ' + exe)
    print('linked as it is:', exe, flush=True)
if __name__ == '__main__' and sys.argv[0].endswith('linked.py'): linked(*sys.argv[1:]) if len(sys.argv) == 4 else sys.exit('linked.py EXE FOLDER PREFIX')
