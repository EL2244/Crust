# Compares the crate with independent code: the padding code and the wrappers of ../../uniform-ciphertext, the Python D87,
# and NIST's ACVP vectors for ML-KEM-1024 as the fips203 crate ships them. Usage: cross.py KEM_IO FIPS203_DIR [write]
# "write" stores the known answers of the self-test, as the independent code computes them.
import sys, os, json, random, struct, subprocess, hashlib
here = os.path.dirname(os.path.abspath(__file__))
sys.path.append(here + '/../../uniform-ciphertext')
import reference as R, wrappers as W
def ask(lines): return subprocess.run(sys.argv[1], input='\n'.join(lines) + '\n', text=True, capture_output=True, check=True).stdout.splitlines()
def say(what, got, want): print('%-64s %d of %d' % (what, sum(a == b for a, b in zip(got, want, strict=True)), len(want)))
text = lambda *names: b''.join(open(here + '/src/%s.txt' % n, 'rb').read() for n in names)
stream = lambda n, k: hashlib.shake_256(n.to_bytes(8, 'little')).digest(k)

groups = lambda d: [g for g in json.load(open(sys.argv[2] + '/tests/nist_vectors/%s/internalProjection.json' % d))['testGroups'] if g['parameterSet'] == 'ML-KEM-1024']
T = [t for g in groups('ML-KEM-keyGen-FIPS203') for t in g['tests']]
say('ACVP key generation', ask(['keygen ' + t['d'] + t['z'] for t in T]), [t['ek'].lower() for t in T])
G = groups('ML-KEM-encapDecap-FIPS203')
T = [t for g in G if g['function'] == 'encapsulation' for t in g['tests']]
say('ACVP encapsulation', ask(['encaps %s %s' % (t['ek'], t['m']) for t in T]), [(t['k'] + ' ' + t['c']).lower() for t in T])
T = [(t.get('dk') or g['dk'], t) for g in G if g['function'] == 'decapsulation' for t in g['tests']]
say('ACVP decapsulation', ask(['decaps %s %s' % (dk, t['c']) for dk, t in T]), [t['k'].lower() for _, t in T])

rb = random.Random(1).randbytes
flat = lambda n: [bytes([b]) * n for b in (0, 255, 0x55, 0xaa, 1, 0x80)]
both = lambda l, v, z: (struct.pack('<1024H', *l) + bytes(v) + z.to_bytes(32, 'little')).hex() + ' ' + R.inv(l, v, z).hex()
X = flat(1688) + [rb(1688) for _ in range(494)]
say('Unc and its inverse, against Python integers', ask(['unc ' + x.hex() for x in X]), [both(*R.unc(x)) for x in X])
C = [(c, k) for c in flat(1568) for k in flat(184)] + [(rb(1568), rb(184)) for _ in range(464)]
say('Lift and the inverse, against Python integers', ask(['lift %s %s' % (c.hex(), k.hex()) for c, k in C]), [both(*R.lift(c, k)) for c, k in C])

def bla(letter, tag, key, x, n):   # as in wrappers.py, with this workspace's network byte
    p = letter.encode() + tag.encode().ljust(14, b'\0') + b'\x74'
    return b''.join(hashlib.blake2b(x, key=key, salt=struct.pack('<QQ', i, n), person=p).digest() for i in range(-(-n // 64)))[:n]
W.KS.hash = staticmethod(bla)
def answer(id, seed, addr, enc, note, fill):
    h = hashlib.sha3_256(id)
    for n in range(32):
        dt, x = stream(n // 8, 32), stream(100 + n, 112); d, mu, ad, pk = x[:16], seed(x[16:48]), x[48:80], x[80:]
        sg, ek = addr(dt, d); h.update(sg + ek + enc(d, sg, ek, mu, ad) + b''.join(note(mu, ad, d, pk)) + fill(pk))
    return h.hexdigest()
note_mk = lambda mu, ad, d, pk: (mu, W.kec('G', 'note', b'', mu + ad + d + pk, 32))
def wrapper(s):
    s.id = s.H('dk.id', bytes([s.byte()]), text('ks', 'pad') if type(s) is W.KS else text('mk', 'pad', 'mks') if s.padded else text('mk'))
    def note_ks(mu, ad, d, pk): n = s.F(mu, 'ks.n', ad); return n, s.F(n, 'ks.k', ad, d, pk)
    return '%02x %s' % (s.byte(), answer(s.id, lambda x: x, lambda dt, d: s.addr(dt, d)[1:], lambda d, sg, ek, mu, ad: s.enc((d, sg, ek), mu, ad),
                                         note_ks if type(s) is W.KS else note_mk, s.fill))
h = hashlib.sha3_256()
for n in range(16):
    sd = stream(n, 64); ek = W.keygen(sd); k, ct = W.encaps(ek, stream(100 + n, 32)); bad = bytearray(ct); bad[104 * n] ^= 1 << n % 8
    h.update(ek + ct + k + W.decaps(sd, ct) + W.decaps(sd, bytes(bad)))
known = ['ml-kem ' + h.hexdigest()] + [wrapper(W.MK(p, g)) for p in (0, 1) for g in (1, 8, 64)] + [wrapper(W.KS(p, g)) for p in (0, 1) for g in (1, 2, 4, 8)]
os.chdir(here + '/../../../delivery/lwe-diversified-addresses'); D = {'__file__': os.path.abspath('d87.py')}
exec(open('d87.py').read().split('given, good')[0], D)   # its definitions, without its run
def addr_d87(dt, d): sg = W.kec('F', 'sg', dt, D['ID'] + d, 32); return sg, D['addr'](W.kec('F', 'kem', dt, D['ID'], 32), d, sg, D['table'](d, sg))
known.append('37 ' + answer(D['ID'], lambda x: x[:30] + bytes([x[30] & 127, 0]), addr_d87,
    lambda d, sg, ek, mu, ad: D['enc'](d, sg, ek, mu, ad, D['table'](d, sg)), note_mk, lambda r: W.kec('F', 'fill.bytes', r, b'', 2384)))
say('known answers of 15 instances and of ML-KEM', ask(['answer']), known)
if 'write' in sys.argv: open(here + '/src/known.txt', 'w').write('\n'.join(known) + '\n')
say('the same, as stored for the self-test', open(here + '/src/known.txt').read().splitlines(), known)
