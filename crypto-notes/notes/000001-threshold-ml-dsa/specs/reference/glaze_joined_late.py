#!/usr/bin/env python3
"""The late form of the joined Glaze: a second program, written from section 4 of specs/glaze-joined-forms.md.

Run: python3 glaze_joined_late.py VECTORS   runs GridCheck, forms a veil, and makes the tests of Prove and Answer on one call,
with controls, most of which change one byte. It exits 0 if all lines agree and all controls fail. The plain steps are those of glaze_joined.py.
"""
import hashlib, sys
import numpy as np
import glaze_joined as J
from glaze_joined import C, D, H, P, R, Bits, Refused, cut, get, le, need, num, put, q, string

def grid_check(r, x, scale): need(all(abs(int(v)) < 2**27 for p in x for v in p), 'a long entry'); return J.key_check(r, x, scale)
def veil(keys, i, sid, b, k, rows):
    out = np.zeros(256 * rows, dtype=np.int64)
    for j in range(len(keys)):
        if j != i:
            d, v = H('veil', keys[j], sid, le(b, 4), le(k, 2), le(min(i, j), 2), le(max(i, j), 2)), []
            while len(v) < len(out):
                if (x := num(d.read(3)) % 2**23) < q: v.append(x)
            out += np.array(v) * (1 if j > i else -1)
    return out
def sent_radius(proof):
    w = Bits(proof); w.bytes(48); w.fps(952 + 267); w.bytes(32); w.fps(70); w.take(70, 26); return w.fps(133)[129]
def answer(r, F, A, X, turn=3):
    """The tests of Prove and Answer on the reply of party 1 for attempt 1 of block 1, which is attempt 3 of the pool."""
    sid, last, toss = cut(X['sid, last and toss'], 64); reveal, first = X['request for Reveal'], X['plain request for Answer, its first bytes']
    bound = D('bound', D('pads-listed', *cut(reveal[12:332], 64)), reveal[332:]); ls, reply = first[12:122], first[124:]
    Y = {'sid': sid, 'last': last, 'toss': toss, 'set': range(5), 'block': 1, 'message': b'm', 'pk': r.pk, 't0': r.t0,
         'bound': bound, 'challenges': X['plain request for Score'][12:], 'prove': X['plain request for Prove']}
    J.LV.sec = 112
    b, k, content, pick, scores = J.open_call(r, F, A, Y); ctx = J.context(sid, 1, b); link, tie = cut(X['link and tie of party 1'], 22)
    need(first[:12] == reveal[:12] == Y['prove'][:12] and k == 1, 'head or length')
    need([sum(v) % P for v in zip(*[get(x, 4) for x in cut(ls, 22)])] == get(link, 4), 'the link')
    st = dict(row=r, ctx=ctx, a=3, c=C.ball(pick[1], r.tau), shifts=J.shifts(toss, 1, 3), o=get(scores, 5)[1], l=get(ls[22:44], 4), t=get(tie, 4),
              upsilon=J.upsilon(toss, 1))
    st['lambda'] = J.lambdas(toss); st['binding'] = D('statement', content, le(1, 2), le(k, 2), pick[1], put([st['o']] + st['l'] + st['t']), r.record)
    salt, path, proof = reply[48:112], reply[112:160], reply[160:]
    leaf = H('radius-leaf', ctx, le(k, 2), salt, le(sent_radius(proof), 8)).read(48)
    need(J.up(leaf, k, [path], J.leaf_node(ctx + b'\1')) == cut(Y['prove'][2894:2894 + 560], 112)[1][64:], 'the radius')
    work, passed = J.work, []
    def counted(*x): d = work(*x); passed.append(x[1]); return d
    J.work = counted
    try: J.verify_block(st, J.once(J.rotation, toss, 1, turn), proof)
    except Refused as e: need(str(e) == 'too short' and passed[-2:] == ['points', 'positions'], str(e))  # the proof is cut after both tests of work
    finally: J.work = work
    d = R('block-coins', string(ctx), string(X['seed of its block'])); d.read(27); d.fp()
    need(9 * 2**10 < (sent_radius(proof) + d.fp()) % P < 24 * 2**10, 'the mask of the radius')

LEFT = '''centres on it, replies to Commit, replies to Reveal, replies to Score, replies to Answer, signature of the block: secret draws
signatures and transcripts of runs: the engine and secret draws. No test reads the path of the leaf, the opened columns,
the length before the reply, the head of the request for Score or the challenge of the other attempt.'''
class Lines(dict):  # it keeps the names that were read
    seen = set()
    def __getitem__(s, n): s.seen.add(n); return super().__getitem__(n)
def main(path):
    X = Lines({n: bytes.fromhex(x) for n, x in J.vectors(path).items()}); bad = []
    dg = lambda b: hashlib.shake_256(b).digest(32)
    def say(name, ok): print('pass' if ok else 'FAIL', name, flush=True); bad.extend([] if ok else [name])
    def holds(*x, **more):
        try: answer(*x, **more); return True
        except Refused: return False
    d = H('test-rest'); x = [[sum(d.below(2 * m + 1) - m for _ in range(4)) for _ in range(256)] for m in [630] * 7 + [400] * 8]
    kappa = lambda x, scale: dg(np.array(grid_check(J.Row(223, (3, 192)), x, scale) or [], '<i4').tobytes())
    say('GridCheck', kappa(x, 768) == X['kappa of the rest on the grid at row 223'])
    say('control, scale', kappa(x, 770) != X['kappa of the rest on the grid at row 223'])
    def verdict(x):
        try: return bool(grid_check(J.Row(223, (3, 192)), x, 768))
        except Refused as e: return str(e)
    say('control, an entry under the bar, at the bar and at -2^63', [verdict([[v, *x[0][1:]], *x[1:]]) for v in (2**27 - 1, 2**27, -2**27, -2**63)] == [False] + ['a long entry'] * 3)
    a = b = [10**8]
    for _ in range(8): a, b = a + b, a + [-v for v in b]  # the products a a* and b b* cancel off the constant coefficient
    say('control, a rest under the bar whose sums pass 2^63', verdict([a, b] * 3 + [[0] * 256] * 9) is False)
    mask = lambda keys, k: dg(veil(cut(keys, 32), 2, b'\3' * 64, 5, k, 8).astype('<i8').tobytes())
    say('veil', mask(X['keys of party 2'], 1) == X['its veil for block 5, attempt 1'])
    say('control, veil', mask(X['keys of party 2'], 0) != X['its veil for block 5, attempt 1'])
    r = J.Row(207, (3, 192)); A = J.matrix(r, b'\1' * 32); F = J.File(open(J.HERE + '/glaze-centred-reduced.bin', 'rb').read(), A)
    pieces, _, keys, _ = J.deal(r, bytes(32)); s = np.array(pieces).sum(0); t = (np.array(J.times(A, s[:7])) + s[7:]) % q
    r.pk = b'\1' * 32 + put(((t + 4095) >> 13).ravel().tolist(), 10); r.t0 = put((8191 - (t + 4095) % 8192).ravel().tolist(), 13)
    say('the deal', dg(r.pk) == X['public key'] and X['keys of party 2'] == b''.join(keys[min(2, j), max(2, j)] for j in range(5)))
    say('the call, the radius and the work of the proof hold', holds(r, F, A, X)); say('control, the rotation of the block', not holds(r, F, A, X, turn=1))
    flip = lambda n, at: {**X, n: X[n][:at] + bytes([X[n][at] ^ 1]) + X[n][at + 1:]}
    first = 'plain request for Answer, its first bytes'
    for n, at in ((first, 172), (first, 235), (first, 236), (first, 283), (first, 9000), (first, 12000), ('plain request for Prove', 2894 + 112), ('plain request for Prove', 2894 + 223),
                  ('plain request for Prove', 2894 + 64), ('request for Reveal', 100), ('sid, last and toss', 130), ('seed of its block', 0), ('link and tie of party 1', 30)):
        say(f'control, {n} at {at}', not holds(r, F, A, flip(n, at)))
    out = {*LEFT.split(':')[0].split(', '), *(f'{a} of a run at row {n}, level {v}' for a in ('signature', 'transcript') for n, v in ((207, 192), (207, 228), (223, 192)))}
    say('each other line is named as left out', set(X) - X.seen == out); print('left out:', LEFT); print(len(bad), 'failed'); return int(bool(bad))

if __name__ == '__main__': sys.exit(main(sys.argv[1]))
