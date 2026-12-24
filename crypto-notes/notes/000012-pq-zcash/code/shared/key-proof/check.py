# Runs the Python verifier of keys/hash-key-blinding/row on vectors.txt, with this format's constant and chain.
import os, sys
here = os.path.dirname(os.path.abspath(__file__))
os.chdir(here + '/../../keys/hash-key-blinding/row'); sys.path.insert(0, '.')
import relation, compiler, verify_blake3 as v, struct
key = {l[:9].strip(): bytes.fromhex(l[9:].strip()) for l in open(here + '/keys.out')}
relation.cid = lambda *a: key['format']
k, c = [struct.unpack('<8I', compiler.b3c(relation.IVW, struct.unpack('<16I', relation.pre(t, 1, key['chain'])), 64, 1)) for t in (201, 202)]
old = [relation.cv0(t) for t in (201, 202)]
pk = lambda k, c: {i: (k[i] + k[i + 4]) % 2**32 | (c[i] + c[i + 4]) % 2**32 << 32 for i in range(4)} | {i: k[i] | c[i] << 32 for i in range(4, 8)}
swap = dict(zip(pk(*old).values(), pk(k, c).values()))
P = v.load('blind'); P['consts'] = [swap.get(x, x) for x in P['consts']]
for i, line in enumerate(open(here + '/vectors.txt'), 1):
    a0, a1, alpha, f, mu0, mu1, omega, u, proof = map(bytes.fromhex, line.split())
    run = lambda f, u: v.verify('blind', [6, 28, 5, 41, 5, 8, 4], u, f, proof)
    r = run(f, u), run(omega, u), run(f, omega)
    print('vector %d, %d bytes: accepted %s; refused on another message at: %s; on another key at: %s' % (i, len(proof), *r))
    assert r[0] is True and r[1] is not True and r[2] is not True
