#!/usr/bin/env python3
"""layout.py DIR [records]: hypothesis H4 on the calls that verifiers make on honest proofs.

For each format we read the walk back from the last challenge and test that every call has the class that names it: the
chain of messages from the format digest, squeeze calls, columns and nodes with their tree, height and index, and the
digests of statements. The union of all traces must be clean. Mutants change one tag. With a file of wallet proofs, the
calls of the last are tested as tagged one-block calls of SHAKE128."""
import hashlib, os, struct, subprocess, sys
import registry
from registry import HERE, TREE
from close import *
from slots import Slot, NO
import atexit, shutil, tempfile
TMP = tempfile.mkdtemp(); atexit.register(shutil.rmtree, TMP)
ABSORB, DRAW, SQUEEZE, COLUMN, NODE, DIGEST = range(1, 7)
IV = struct.pack('<8I', 0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
xor = lambda a, b: bytes(x ^ y for x, y in zip(a, b))


def trace(args, proof):
    open(TMP + '/layout.in', 'wb').write(proof)
    subprocess.run([HERE + '/bin/step-hooks', *args], input=f't {TMP}/layout.in {TMP}/layout.out\n', text=True, capture_output=True, check=True)
    b = open(TMP + '/layout.out', 'rb').read()
    return [(*struct.unpack('<4I', b[i:i + 16]), b[i + 16:i + 48], b[i + 48:i + 112], b[i + 112:i + 144]) for i in range(0, len(b), 176)]


def walk(calls, fd, rank):
    """the first fault, or None"""
    by, sent, rounds, state, after = {}, {}, 0, fd, {}
    for c in calls:
        if c[1:4] != (0x7170, 64, 27) or not 1 <= c[0] & 255 <= 6 or c[0] >> 16 != rank:
            return 'a call outside the classes'
        if by.setdefault(c[6], c) != c:
            return 'two calls with one digest'
    kind = lambda c: c[0] & 255
    for c in calls:   # the chain, in the order of the rounds
        if kind(c) in (ABSORB, DRAW):
            if c[4] != state or (c[0] >> 8 & 255) != (state == fd):
                return 'the chain of messages is broken'
            for i in range(0, 64, 16):
                sent.setdefault(c[5][i:i + 16], rounds)
            state = c[6]
            if kind(c) == DRAW:
                if struct.unpack('<I', c[5][52:56])[0] != rounds or c[5][60:] != bytes(4):
                    return 'a round out of order'
                after[rounds] = state
                rounds += 1
    cls = {}   # digest -> (tree, height, index), from keys alone; a column has height 0 and is named by its last block
    for c in calls:
        tag = struct.unpack('<8I', xor(c[4], fd))
        keyed = tag[:6] == (0,) * 6
        if kind(c) == SQUEEZE and not (keyed and c[5] == after.get(tag[6], b'') + bytes(32)):
            return 'a squeeze call off the chain'
        if kind(c) == NODE:
            if not keyed or tag[6] >> 8 == 0 or c[0] >> 8 & 255:
                return 'a node without its tag'
            cls[c[6]] = tag[6] & 255, tag[6] >> 8, tag[7]
        if kind(c) == COLUMN:
            block, up = c[0] >> 8 & 255, by.get(c[4])
            if block == 0 and keyed and tag[6] < 256:
                cls[c[6]] = tag[6], 0, tag[7]
            elif block and up and kind(up) == COLUMN and up[0] + 256 == c[0]:
                cls[c[6]] = cls.pop(c[4], None) or cls[c[6]]
            else:
                return 'a column block out of place'
        if kind(c) == DIGEST:
            up = by.get(c[4])
            if not (up and kind(up) == DIGEST or c[4][:28] == IV[:28]):
                return 'a digest that does not start at the IV'
    named = set()
    for c in calls:
        if kind(c) == NODE:
            t, h, i = cls[c[6]]
            for j in 0, 1:
                x = c[5][32 * j:32 * j + 32]
                if x in by and cls.get(x) != (t, h - 1, 2 * i + j):
                    return 'a child of another class'
                named.add(x)
    for x, (t, h, i) in cls.items():
        if x not in named and not (x[:16] in sent and x[16:] in sent):
            return 'a call that no root reaches'
    ends = [c[6] for c in calls if kind(c) == DIGEST and not any(d[4] == c[6] for d in calls if kind(d) == DIGEST)]
    if len(ends) != 1 or ends[0][:16] not in sent:
        return 'the statement is not absorbed'


def keccak_calls(P, rec):
    """the inputs of the wallet verifier's calls; an output is read from SHAKE128, so lanes 21 to 24 are not known"""
    lane, calls = {NO: 0}, []
    for t, d, a, b, c in P.ops:
        if t == 0:
            lane[d] = int.from_bytes(rec[a:a + c], 'little') ^ lane[b]
        if t == 1:
            lane[d] = c ^ lane[a] ^ lane[b]
        if t == 2:
            x = struct.pack('<25Q', *(lane[50 * d + 2 * i] for i in range(25)))
            calls.append((x, y := hashlib.shake_128(x[:167]).digest(168)))
            lane.update({50 * d + 2 * i + 1: v for i, v in enumerate(struct.unpack('<21Q', y))})
        if t == 3 and lane[a] >> c & 1:
            for i in range(0, 8, 2):
                lane[d + i], lane[b + i] = lane[b + i], lane[d + i]
        if t == 4:
            assert lane[a] == int.from_bytes(rec[b:b + 8], 'little')
        if t == 5:
            lane[d] = c ^ lane[a] >> (b & 63) & (1 << (b >> 8)) - 1
    return calls


records = sys.argv[2:] and open(sys.argv[2], 'rb').read()
os.chdir(sys.argv[1])
P, last = Provers(keep=False), {}
prove = P.prove
P.prove = lambda n, runs, secret='': last.setdefault(n, prove(n, runs, secret))
small, large = open('small.batch', 'rb').read(), open('large.batch', 'rb').read()
m = 1 << P.g['cut16']
for part in ('small', [small]), ('large', [large]), ('large', [large] * (m + 1)), ('merged', [merge16(P, [large])]):
    for n in 'cut16', 'universal', 'block':
        last.pop(n, 0) if n != 'cut16' or part[1][1:] else 0
    b = close(P, [part], b'')
st = ctypes.create_string_buffer(bytes(64) + b[:160], 224)
N.n_statement(st, b'', ctypes.c_long(0))
last['block'] = st.raw + b[160:]
P.prove('cover', [last['block']])
fd = lambda f: bytes.fromhex(registry.sh(HERE + '/bin/step', 'f', f).stdout.strip())
traces = {n: (trace([n + '.fm', n + '.check'], last[n]), fd(n + '.fm'), TREE[n][1]) for n in TREE}
traces['large'] = trace(['merge16.fm'], large), fd('large.kf'), 1
traces['small'] = [c for c in trace(['cut4.fm'], bytes(48) + small) if c[0] >> 16 == 1], fd('small.kf'), 1
every = {}
for n, (calls, f, rank) in traces.items():
    print(f'{n}: {len(calls)} calls, fault {walk(calls, f, rank)}')
    for c in calls:
        every.setdefault(c[6], set()).add(c[:6])
targets = {bytes(32), IV} | {f for _, f, _ in traces.values()}
print(f'all traces: {len(every)} digests; shared {sum(len(v) > 1 for v in every.values())}; on a target '
      f'{sum(d in targets or any(d in (c[4], c[5][:32], c[5][32:]) for c in v) for d, v in every.items())}')
calls, f, rank = traces['block']
for name, k, edit in (('rank', ABSORB, lambda c: (c[0] ^ 1 << 16, *c[1:])), ('kind', NODE, lambda c: (c[0] - 1, *c[1:])),
                      ('index of a node', NODE, lambda c: (*c[:4], xor(c[4], bytes(28) + b'\1\0\0\0'), *c[5:])),
                      ('height of a node', NODE, lambda c: (*c[:4], xor(c[4], bytes(25) + b'\x10' + bytes(6)), *c[5:])),
                      ('position of a column', COLUMN, lambda c: (*c[:4], xor(c[4], bytes(28) + b'\1\0\0\0'), *c[5:])),
                      ('number of a round', DRAW, lambda c: (*c[:5], xor(c[5], bytes(52) + b'\1' + bytes(11)), c[6])),
                      ('round of a squeeze call', SQUEEZE, lambda c: (*c[:4], xor(c[4], bytes(24) + b'\1' + bytes(7)), *c[5:]))):
    i = next(i for i, c in enumerate(calls) if c[0] & 255 == k)
    print(f'mutant, {name}: {walk(calls[:i] + [edit(calls[i])] + calls[i + 1:], f, rank)}')
if records:
    W = Slot('prog')
    calls = keccak_calls(W, records[-W.bytes:])
    tags = {}
    for x, y in calls:
        tags.setdefault(x[160:167], set()).add(x)
    print(f'wallet proof: {len(calls)} calls; padded as SHAKE128 of 167 bytes {all(x[167] == 0x9f and x[168:] == bytes(32) for x, y in calls)}; '
          f'kinds {sorted({x[164] for x, y in calls})}; tags with two inputs {sum(len(v) > 1 for v in tags.values())}; '
          f'shared digests {len({x for x, y in calls}) - len({y[:32] for x, y in calls})}')
