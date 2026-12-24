#!/usr/bin/env python3
"""The bound form of the joined Glaze: a second program, written from section 3 of specs/glaze-joined-forms.md.

Run: python3 glaze_joined_bound.py VECTORS   forms strings, nodes, gates, coins and seals again, and runs controls, each
with one changed byte. It exits 0 if all lines agree and all controls fail. The plain calls are those of glaze_joined.py.
"""
import hashlib, sys
from glaze_joined import D, H, R, cut, get, le, num, string, vectors

xor = lambda *x: bytes(__import__('functools').reduce(lambda a, b: a ^ b, v) for v in zip(*x))
node = lambda k, d, x=b'', y=b'', z=b'': D('bound-node', bytes([k]), d, x, y, z)
SET = range(5)
class Group:
    def __init__(s, g, keys): s.g, s.keys = g, [cut(x, 32) for x in cut(keys, 160)]
    def gate(s, t, i, j):
        lk = H('bound-link', s.keys[i][j], s.g, le(min(i, j), 2), le(max(i, j), 2)).read(32)
        return H('bound-gate', lk, t, le(i, 2), le(j, 2)).read(32)
    def gates(s, t, i): return b''.join(s.gate(t, i, j) for j in SET if j != i)
    def key(s, t, i): return xor(*(s.gate(t, j, i) for j in SET if j != i))
    def seal(s, t, i, x): return xor(x, H('bound-seal', s.g, b''.join(le(j, 2) for j in SET), t, le(i, 2), s.key(t, i)).read(len(x)))
    def draw(s, i, bd, task, count, fresh): return cut(H('bound-string', s.keys[i][i], s.g, le(i, 2), bd, task, le(count, 8), fresh).read(128), 64)
    def hedge(s, i, step, request, fresh): return D('hedge', s.keys[i][i], s.g, le(i, 2), bytes([step]), request, fresh)
context = lambda sid, i, b: sid + le(i, 2) + le(b, 4)
def bound(sid, request, level):
    rest = request[12 + 320:]
    if level == 228: rest = R('sum-tree', *(D('sum-leaf', sid, le(0, 4), le(k, 2), x) for k, x in enumerate(cut(rest, 2816)))).read(64)
    return D('bound', R('pads-listed', *map(string, cut(request[12:332], 64))).read(64), rest)

def checks(X, level):
    G, dg = Group(X['g'], X['keys']), lambda b: hashlib.shake_256(b).digest(32)
    yield 'strings', X['strings'] == b''.join(G.draw(i, b'\5' * 32, X['task'], 3, bytes([16 + i]) * 64)[1] for i in SET)
    t0 = node(0, G.g, X['task'], X['strings'])
    yield 'first gates', X['gates on the first node'] == dg(b''.join(G.gates(t0, i) for i in SET))
    r = X['request 1 to party 2']; size = num(r[:4]); parts, common, private = r[4:324], r[324:324 + size], r[324 + size:]
    yield 'parts', parts == b''.join(D('bound-part', le(i, 2), private) for i in SET)
    yield 'gates on node 1', X['gates of party 2 on node 1'] == G.gates(node(1, t0, le(1, 4), D('bound-common', common), parts), 2)
    dealer, sid, reveal = X['bytes of the dealer'], X['sid'], X['request for Reveal']; head = reveal[:12]
    trunk, v = D('test-trunk', dealer), [G.draw(i, bytes(32), b'', 0, dealer)[0] for i in SET]
    coins = lambda i, t, x=b'': D('bound-coins', v[i], t, x)
    tR = node(2, trunk, le(0, 4) + X['mu'] + bound(sid, reveal, level)); replies = cut(X['replies to Reveal'], 192)
    seeds = [G.seal(tR, i, replies[i][128:]) for i in SET]
    yield 'gates of Reveal', [x[:128] for x in replies] == [G.gates(tR, i) for i in SET]
    yield 'seeds open their commitments', cut(reveal[12:332], 64) == [D('pad-commit', context(sid, i, 0), seeds[i]) for i in SET]
    yield 'seeds follow from the coins', seeds == [
        H('commit', c, G.hedge(i, 2, c + head, coins(i, trunk, le(0, 4) + b'\7' * 32))).read(64) for i in SET for c in [context(sid, i, 0)]]
    each = cut(X['requests for Score'], 172); plain = head + each[0][44:]
    yield 'requests for Score', each == [head + G.key(tR, i) + plain[12:] for i in SET]
    tS = node(3, tR, plain); replies = cut(X['replies to Score'], 139); call = X['request for Prove to party 2']; k = num(call[44:46])
    yield 'gates of Score', [x[:128] for x in replies] == [G.gates(tS, i) for i in SET]
    yield 'request for Prove', call[:44] == head + G.key(tS, 2) and call[-348:-28] == b''.join(seeds)
    yield 'scores', [get(G.seal(tS, i, replies[i][128:]), 2, top=None)[k % 2] for i in SET] == get(call[-28:], 5, top=None)
    tP = node(4, tS, head + call[44:]); reply = X['reply to Prove of party 1, the first 256 bytes']; answer = X['request for Answer to party 2, the first 256 bytes']
    opened = G.seal(tP, 1, reply[128:])
    yield 'gates of Prove', reply[:128] == G.gates(tP, 1)
    yield 'request for Answer', answer[:44] == head + G.key(tP, 2) and answer[66:88] == opened[:22] and answer[156:] == opened[22:122]

LEFT = ('replies to Prove', 'replies to Commit on block 1 of two', 'signature of the block', 'signature of a run', 'transcript of a run')
def main(path):
    V, bad = vectors(path), 0
    for level in (192, 228):
        X = {n.split(': ', 1)[1]: bytes.fromhex(x) for n, x in V.items() if n.startswith(f'{level}: ')}
        for name, ok in checks(X, level): print('pass' if ok else 'FAIL', level, name); bad += not ok
        for name in X:
            last = {'replies to Score': 128 + 6 * X['request for Prove to party 2'][44], 'reply to Prove of party 1, the first 256 bytes': 248}
            for at in () if name in LEFT else (40 % len(X[name]), last.get(name, len(X[name]) - 2)):
                changed = {**X, name: X[name][:at] + bytes([X[name][at] ^ 1]) + X[name][at + 1:]}
                ok = not all(x for _, x in checks(changed, level)); print('pass' if ok else 'FAIL', level, f'control, {name} at {at}'); bad += not ok
    ok = all(n[:5] in ('192: ', '228: ') for n in V) and all(f'{level}: {n}' in V for level in (192, 228) for n in LEFT)
    print('pass' if ok else 'FAIL', 'each line names a level, and each level holds the lines that are left out'); bad += not ok
    print('left out:', ', '.join(LEFT)); print(bad, 'failed'); return int(bad > 0)

if __name__ == '__main__': sys.exit(main(sys.argv[1]))
