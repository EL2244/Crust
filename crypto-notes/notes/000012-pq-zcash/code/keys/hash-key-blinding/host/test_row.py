# The host's prover and verifier against the reference: equal bytes, a flipped bit refused at every 8th byte of the statement and every 13th of the proof, and a forgery for each check. Fixed seeds. Run after build.sh.
import os, sys, struct, tempfile, subprocess as sp, random
os.chdir(os.path.dirname(os.path.abspath(__file__)) + '/../row'); sys.path.insert(0, '.')
import relation, rowfile, prove, verify_keccak as VK
relation.CHAIN = rowfile.chain_id(); rnd = random.Random(1); tool = '../host/bin/rowtool'
def case():
    a, al, v, s, psi, key = (rnd.randbytes(n) for n in (64, 32, 32, 32, 32, 160))
    return s + v + prove.blind(al, prove.keymap(a), v) + psi, prove.inputs(a, al), key
ok = lambda f, head, pf, least=0, tool=tool: sp.run([tool, 'verify', f, str(least)], input=head + pf).returncode == 0
for f, shape in (('prog/ledger.row', rowfile.SHAPE), ('prog/ledger-134.row', rowfile.SHAPE_134)):
    cid = rowfile.cid(open(f, 'rb').read()); head, x, key = case()
    pf = sp.run([tool, 'prove', f], input=head + struct.pack('<16Q', *x) + key, capture_output=True).stdout
    ref = prove.prove(prove.Keccak, 'chain-ledger', shape, cid, head[32:96], head[:32], head[96:], x, lambda i: VK.K_(key, b'', 5, 0, i))
    print(f, len(pf), 'bytes; equal to the reference:', pf == ref, '; accepted:', VK.verify('chain-ledger', shape, head[32:96], head[:32], pf, head[96:], cid), ok(f, head, pf), ok(f, head, pf, 1))
    flip = lambda b, i: b[:i] + bytes([b[i] ^ 1 << rnd.randrange(8)]) + b[i + 1:]
    print('  accepted after one flipped bit: statement', sum(ok(f, flip(head, i), pf) for i in range(0, 128, 8)), 'of 16, proof', sum(ok(f, head, flip(pf, i)) for i in range(0, len(pf), 13)), 'of', len(range(0, len(pf), 13)))
    prove.Keccak.first = 2000; late = prove.prove(prove.Keccak, 'chain-ledger', shape, cid, head[32:96], head[:32], head[96:], x, lambda i: VK.K_(key, b'', 5, 0, i)); prove.Keccak.first = 0
    print('  with later nonces, accepted by a validator:', ok(f, head, late), '; as a reply:', ok(f, head, late, 1))
    x[3] ^= 1; bad = sp.run([tool, 'prove', f], input=head + struct.pack('<16Q', *x) + key, capture_output=True).stdout
    print('  accepted with a wrong key:', ok(f, head, bad))
# One forgery for each check of row_verify. It must be refused, and accepted once that check is cut out of row.h.
head, x, key = case()
def forge(bits=lambda i, g: g, alter=None, first=0, x=x):   # bits: the grinding of message i; alter: the message whose first byte changes before it is hashed
    sent = []
    class Cheat(prove.Keccak):
        def send(s, m, g): i = len(sent); sent.append(bytes([m[0] ^ (i == alter)]) + m[1:]); return prove.Keccak.send(s, sent[i], bits(i, g))
    Cheat.first = first; p = prove.prove(Cheat, 'chain-ledger', shape, cid, head[32:96], head[:32], head[96:], x, lambda i: VK.K_(key, b'', 5, 0, i)); at = 32
    for m in sent: p = p[:at] + m + p[at + len(m):]; at += len(m) + 4
    return p
good = forge(); grind = 'if (T->O[20] & ((1ULL << g) - 1)) T->bad = 1;'
with tempfile.TemporaryDirectory() as tmp:
    for what, p, least, check, cut in (
            ('one more byte', good + b'\0', 0, 'if (len != R->bytes) return 0;', ''), ('no grinding for the first challenge', forge(lambda i, g: g * (i > 0)), 0, grind, ''),
            ('no grinding for the columns', forge(lambda i, g: g * (i < 35)), 0, grind, ''), ('later nonces', forge(first=256), 1, 'grind(T, T->q + o, len - o, g, 0, c) >= 0', '0'),
            ('a false secret', forge(x=[x[0] ^ 1] + x[1:]), 0, '!fz(v)', '0'), ('another g', forge(alter=0), 0, '!fz(q)', '0'), ('another low coefficient of R', forge(alter=35), 0, '!fz(t)', '0'),
            ('another sibling', good[:-1] + bytes([good[-1] ^ 1]), 0, '!memcmp(D, pf, 32)', '1')):
        s = open('../host/row.h').read(); assert s.count(check) == 1; open(tmp + '/row.h', 'w').write(s.replace(check, cut)); open(tmp + '/t.c', 'w').write(open('../host/rowtool.c').read())
        sp.run(['gcc', '-O1', '-march=native', '-fno-strict-aliasing', '-w', '-I../../../shared/binary-kernels', '-I../../../shared/flat-proof', tmp + '/t.c', '-o', tmp + '/t'], check=True)
        print('%-36s accepted: %s; without its check: %s' % (what, ok(f, head, p, least), ok(f, head, p, least, tmp + '/t')))
# the host's Sign against the device's prover
sys.path.insert(0, os.path.abspath('../device')); os.chdir('../host/bin'); import build, ctypes
lib = ctypes.CDLL('./row_api.so'); lib.row_open(b'../../row/prog/ledger.row'); device = build.Host('shake'); same = 0
for _ in range(20):
    seed, s, o, d, id, aux = (rnd.randbytes(n) for n in (32, 32, 32, 32, 80, 128)); reply = ctypes.create_string_buffer(15664)
    lib.row_sign(struct.pack('<8I', *relation.cv0(relation.TK)), seed, id, d, o, aux + s, reply); same += reply.raw == device.sign(seed, s, o, d, aux, id)
print("replies equal to those of the device's prover:", same, 'of 20')
