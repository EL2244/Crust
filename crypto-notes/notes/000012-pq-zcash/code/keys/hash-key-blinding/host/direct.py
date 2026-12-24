#!/usr/bin/env python3
"""direct.py IMAGE COUNT OUT : records of the authority side for the variant with no link (Section 8), on keys from a fixed seed.
The group word is the end of the chain. No spend proof opens it here. OUT.rec holds honest records. OUT.forged holds three with valid key proofs,
where the chain starts elsewhere, or the first or the second message is not the hash of the txid."""
import hashlib, os, random, struct, subprocess as sp, sys
HERE = os.path.dirname(os.path.abspath(__file__))
image, count, out = os.path.abspath(sys.argv[1]), int(sys.argv[2]), os.path.abspath(sys.argv[3])
os.chdir(HERE + '/../row'); sys.path.insert(0, '.')
import compiler, prove, relation, rowfile
relation.CHAIN = rowfile.chain_id(); word = random.Random(1).randbytes
def record(fault=None):
    keys = [(word(64), word(32)) for n in range(2)]; txid, psi, j = word(32), word(32), word(2)
    v = [word(32) if fault == 'start' else struct.pack('<8I', *relation.cv0(44))]
    for n, (a, alpha) in enumerate(keys): v.append(compiler.b3c(prove.U(v[n]), prove.U(alpha + prove.keymap(a)), 64, 10 * n))
    s = [word(32) if fault == n else hashlib.sha3_256(relation.pre(204) + v[2] + txid + j + bytes([n + 1])).digest() for n in range(2)]
    proofs = [sp.run([HERE + '/bin/rowtool', 'prove', f'{image}/row{n}'], check=True, capture_output=True,
                     input=s[n] + v[n] + v[n + 1] + psi + struct.pack('<16Q', *prove.inputs(a, alpha)) + word(160)).stdout for n, (a, alpha) in enumerate(keys)]
    return s[0] + v[2] + txid + j + bytes(6) + s[1] + v[0] + v[1] + psi + b''.join(proofs)
records = [record() for _ in range(count)]
open(out + '.rec', 'wb').write(b''.join(records))
open(out + '.forged', 'wb').write(b''.join(record(f) for f in ('start', 0, 1)))
print('authority side of the upload:', len(records[0]) - 168, 'bytes')
