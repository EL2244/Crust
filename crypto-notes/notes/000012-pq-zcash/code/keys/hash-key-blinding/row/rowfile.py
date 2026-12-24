# The row file that the Lean check reads (section 10 of the circuit files), and the format constant that it names (cidR in ProfileTest.lean).
# Words: d, t, w, m, rho, gq + 2^32 (x - 4), profile, first input word; the program; the chain identifier; the last word of the constant.
import json, struct, hashlib, sys, os, blake3, relation

SHAPE = [5, 34, 5, 41, 5, 9, 4]        # round error 2^-132
SHAPE_134 = [5, 34, 5, 41, 5, 11, 6]   # round error 2^-134, for two levels
MAX_MONEY = 2100000000000000

def chain_id(net=1):   # the test ledger: epochs of 2^12 blocks, trees of depth 25 and 32
    return blake3.blake3(b'pq-hash\0' + struct.pack('<3Q', 2, 0, net) + bytes(32) + struct.pack('<8Q', 0, 12, 25, 32, MAX_MONEY, 0, 0, 0)).digest()

def program_words(P):
    t = iter(P['terms']); a = [P['NW'], P['NPI'], len(P['consts']), *P['consts'], len(P['kinds'])]
    for k in P['kinds']: a += [len(k)] + sum(k, [])
    a.append(len(P['hd']))
    for h in P['hd']: a += [h] + sum((next(t) for _ in range(h)), [])
    return a

def row_file(name, shape, chain=bytes(32), profile=0, last=0):
    P = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'prog/%s.json' % name))); d, t, w, m, rho, gq, x = shape
    a = [d, t, w, m, rho, gq + (x - 4 << 32), profile, P['NW'] - P['NI']] + program_words(P)
    return struct.pack('<%dQ' % len(a), *a) + chain + struct.pack('<Q', last)

def calls(kind, words, state):   # one SHAKE128 call for each 16 words
    for j in range(0, len(words), 16):
        block = struct.pack('<16Q', *(words[j:j + 16] + [0] * 16)[:16])
        state = hashlib.shake_128(state + block + struct.pack('<IBH', j // 16, kind, 0)).digest(32)
    return state

def cid(b):
    h = list(struct.unpack('<%dQ' % (len(b) // 8), b)); n = len(h) - 13; p = lambda a, c: (a + (c << 32)) % 2**64
    shape = [p(0x67725057, h[0]), p(h[1], h[2]), p(h[3], h[4]), p(1, h[5]), p(4 + (h[5] >> 32), 3), p(2, 1), p(0, 1), p(h[6], h[12 + n])] + h[8 + n:12 + n]
    return calls(7, shape, calls(8, h[8:8 + n], bytes(32)))

if __name__ == '__main__':
    os.chdir(os.path.dirname(os.path.abspath(__file__))); chain = chain_id(); print('chain', chain.hex())
    relation.CHAIN = chain; relation.st('chain-ledger'); relation.st('close-ledger'); relation.st('blind-ledger')
    for out, name, shape, kw in (('chain', 'chain', SHAPE, {}), ('ledger', 'chain-ledger', SHAPE, dict(chain=chain)), ('ledger-134', 'chain-ledger', SHAPE_134, dict(chain=chain)),
                                 ('first', 'chain-ledger', SHAPE_134, dict(chain=chain, profile=1)), ('last', 'close-ledger', SHAPE_134, dict(chain=chain, profile=1, last=1))):
        b = row_file(name, shape, **kw); open('prog/%s.row' % out, 'wb').write(b); print(out, len(b), 'bytes, format constant', cid(b).hex())
