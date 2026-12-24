#!/usr/bin/env python3
"""image.py FILES DIR OUT : packs the circuit file of the ranked merges that Lean's test imageU reads.

FILES is the folder of the tower's circuit file (its circuits, wallet programs and batch format), and DIR holds the formats,
programs and verifiers that make.py compiles. OUT gets the file `image`, its BLAKE3 `digest`, and the advice files of FILES."""
import glob, os, shutil, struct, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE + '/../../../systems/proof-tower-machine-checks/image')
import levels, pack
NODES, WRAPS = ['Bs', 'M2', 'M3', 'M4'], ['W1', 'W2', 'W4']


def file(header, sections):
    header[0], header[3] = pack.MAGIC, len(sections)
    header[24:24 + len(sections)] = map(len, sections)
    return struct.pack('<128Q', *header) + b''.join(b + bytes(-len(b) % 64) for b in sections)


def record(verifier):
    """the numbers and the levels of the format, from the last 4,096 bytes of the program that verifies it"""
    t = verifier[-4096 + 64:]
    return t[448:512] + bytes(8) + t[128:448]


def main(files, made, out):
    os.makedirs(out, exist_ok=True)
    read = lambda n: pack.slurp(f'{made}/{n}')
    tag = read('tag')
    checks = [read(n + '.check') for n in NODES + WRAPS]
    assert checks[3] == read('W1.pg')   # the verifier of the last rank is the wraps' program
    inner = [0] * 128
    inner[1], inner[2], inner[4] = len(NODES), len(WRAPS), struct.unpack('<I', tag[192:196])[0]
    records = [record(c) for c in checks]
    tower = file(inner, [b''.join(records), tag[:192]] + [read(n + '.pg') for n in NODES + WRAPS[:1]] + checks[:3] + [b''] + checks[4:])
    sec = pack.read_folder(files)
    h = list(struct.unpack('<128Q', pack.header(pack.read_params(sec[8].decode()), sec)))
    h[7], h[10], h[12], h[13], h[14] = 2, 0, 0, 0, 0
    # section 9 is advice: the batch's certificates as in the tower's file, then 30 numbers for each format
    certificates = sec[9][-8 * 37:]
    for n, r in zip(NODES + WRAPS, records):
        u = struct.unpack('<98I', r)
        c = levels.certify(n, u[2], u[21], u[23], levels.records(u, 26, u[22]), 8 if n in NODES else 7)
        certificates += struct.pack('<30Q', *levels.block(c))
    sec[0:4] = b'', b'', tower, sec[3][:1024]
    sec[9], sec[10] = certificates, b''
    pack.spill(out + '/image', m := file(h, sec))
    open(out + '/digest', 'w').write(pack.blake3(m).hex() + '\n')
    for f in glob.glob(files + '/adv.*'):
        shutil.copy(f, out)
    print(f'image of {len(m) / 1e6:.1f} MB')


if __name__ == '__main__':
    main(*sys.argv[1:])
