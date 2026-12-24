#!/usr/bin/env python3
"""Glaze with a tossed proof: a second program, written from specs/glaze-tossed.md.

Run: python3 glaze_tossed.py VECTORS   forms the four strings and the key, sn, roots, early secrets, toss, ties and links of
the call, verifies the call from its bytes, and runs controls. It exits 0 if all its tests pass and each control ends as it names: the one
with no change is accepted, and the others are refused. It prints what it leaves out. All that the tossed form keeps comes from glaze_joined.py, with the orders inside the commitment,
which follow code/glaze/proof/src/pcs.rs there. T2 is section 2 of the text, and J5 is section 5 of specs/glaze-joined.md.
"""
import hashlib, math, sys
from unittest.mock import ANY
import numpy as np
import glaze_joined as J
from glaze_joined import C, D, H, P, PP, R, Bits, Refused, context, cut, el, ev, get, inv, le, need, num, put, q, string

FORM, B, ME = (4, 192), 2, 2  # kind and level (T1); the blocks of the pool; the party that tests
HT = lambda name, *parts: J.Raw('glaze-tossed/' + name, b''.join(map(string, parts)))
HT48 = lambda name, ctx, *raw: J.Raw('glaze-tossed/' + name, string(ctx) + b''.join(raw)).read(48)  # str ctx, and no lengths after it (J5)
node = lambda ctx, half, secret: HT48('node', ctx, half, HT48('call-commit', ctx, secret))
T, T48 = HT, HT48  # the names under which other programs take them

# ---- T2: 55 rows of 15 places, 76 columns in 4 layers of 19, 9 tests, 5 points, 10 positions among 2^13 leaves
place = lambda i: i if i < 135 else i - 1
point = lambda p: pow(7, 1000003, P) * pow(J.W17, 16 * (p % 32 * 256 + p // 32), P) % P  # shift and order as in glaze_joined.py, for a cap of 256
all_points = lambda: np.array([point(p) for p in range(2**13)], np.uint64)
gamma = lambda early, ctx: cut(HT('coefficients', early, ctx).fps(720), 80)
FIRST = (('leaf', 267, 44), ('salt', 32, 8), ('masked y', 70, 44), ('z', 70, 26), ('later', 133, 44), ('bits', 215, 1), ('Q', 260, 44),
         ('counter', 1, 32), ('values', 355, 44), ('masked values', 200, 44))
asked = lambda places: sum(2 * len({p >> h + 1 for p in places}) - len({p >> h for p in places}) for h in range(13))  # nodes that an opening sends
second = lambda places: (('test', 261, 44), ('columns', 600, 44), ('nodes', 48 * asked(places), 8))
size = lambda fields: (sum(n * bits for _, n, bits in fields) + 7) // 8
def read(b, fields):  # one part: a stream of bits of its own, with its unused bits last
    need(len(b) == size(fields), 'length'); w = Bits(b)
    out = {name: w.take(n, bits, P if bits == 44 else None) for name, n, bits in fields}; w.end(); return out
def commit(ctx, seed, held):
    """The draws of T2, where held and u go by the places of J5. Gives the root, and the 80 rows of the layers with the 9 masks after them."""
    d = R('block-coins', string(ctx), string(seed)); b = num(d.read(27)); u = {**held, **{603 + i: b >> i & 1 for i in range(215)}}
    u.update({p: d.fp() for p in range(132, 833) if p not in u}); at = {place(p): v for p, v in u.items() if p != 135 and p < 826}
    cols = [d.fps(20)] + J.interpolate([[at[15 * i + c] for c in range(15)] + d.fps(5) for i in range(55)]); masks = []
    for _ in range(5): m = d.fps(53); m[0] -= sum(ev(m, x) for x in range(1, 16)) * inv(15); masks.append(m)
    for m in masks:
        four = [m[15 * c:15 * c + 15] + [0] * 5 for c in range(3)] + [[0] * 12 + m[45:]]
        for c in (1, 2, 3):
            for i in range(5): x = d.fp(); four[c - 1][15 + i] += x; four[c][i + 12 * (c == 3)] -= x
        cols += four
    lines = J.interpolate([[cols[19 * k + c][i] % P for c in range(19)] + d.fps(10) for k in range(4) for i in range(20)]) + [d.fps(29) for _ in range(9)]
    x = J.once(all_points); x2, x1, x0, acc, c = x >> 30, x >> 15 & 32767, x & 32767, np.zeros((89, 2**13), np.uint64), np.array(lines, np.uint64)
    for i in range(28, -1, -1): acc = (((acc * x2 % P << 15) + acc * x1) % P * 32768 + acc * x0 + c[:, i:i + 1]) % P
    return J.root_of([J.tree_leaf(ctx, p, v.tobytes()) for p, v in enumerate(acc.T.astype('<u8'))], J.tree_node, b''), lines
def verify(st, O, root, gm, places, one, two):
    """Root, gamma and positions come from memory. Gives the block digest, the leaf digest and m."""
    r, ctx, f, s = st['row'], st['ctx'], read(one, FIRST), read(two, second(places)); block = J.block_digest(ctx, root, s['test'])
    leaf, salt, y, later, bits, Q = f['leaf'], bytes(f['salt']), f['masked y'], f['later'], f['bits'], cut(f['Q'], 52)
    z = [v - 2**25 for v in f['z']]; need(sum(v * v for v in z) <= J.LV.bound, 'z is too long')
    t = J.Transcript('proof'); t.bytes('context', ctx); t.bytes('block', block); t.bytes('binding', st['binding']); t.number('attempt', st['a'])
    t.fps('row', [r.m0, r.m1, r.b, r.C, r.slack, r.N1]); t.bytes('challenge', bytes(v % 256 for v in st['c']))
    t.bytes('rotation', O.astype('<i2').tobytes()); t.bytes('shifts', bytes(st['shifts']))
    for j in range(4): t.fps('lambda', st['lambda'][j]); t.fps('upsilon', st['upsilon'][j])
    t.fps('tie', st['t']); t.fps('score', [st['o']]); t.fps('link', st['l']); t.fps('leaf', leaf); t.bytes('salt', salt)
    t.fps('masked y', y); dG = t.stream('matrix'); t.fps('z', z); t.fps('later', later); t.bytes('bits', bytes(bits)); dc = t.stream('combinations')
    for Qk in Q: t.fps('polynomial', Qk)
    d = J.work(t, 'points', f['counter'][0], 8); points = J.distinct(5, lambda: v if (v := d.fp()) >= 2**20 else None)
    # The constraints of J5 on the places of T2, and the first column of each mask at each point.
    system = J.block_system(st, O, J.test_matrix(dG), z, bits); sums = [system(dc) for _ in range(5)]; values = []
    assert all(place(o) - place(p) in (0, 135) for p, o in sums[0][1])
    for Qk, (_, _, right) in zip(Q, sums): Qk.insert(0, (right - sum(ev([0] + Qk, x) for x in range(1, 16))) * inv(15) % P)
    for e, v in zip(points, cut(f['values'], 71)):
        L, far, row = J.basis(15, e), J.basis(20, e), v[1:56]; values.append(v[:56]); at = lambda p: row[place(p) // 15]; w = lambda p: L[place(p) % 15]
        for p, x in zip(J.LEAF + [*range(533, 603)] + J.LATER, leaf + y + later): row[place(p) // 15] += x * far[place(p) % 15]
        for Qk, (a, b, _), c in zip(Q, sums, cut(v[56:], 3)):
            total = sum(x * w(p) * at(p) for p, x in a.items()) + sum(x * w(p) * at(p) * at(o) for (p, o), x in b.items())
            values[-1] += [(ev(Qk, e) - total - c[0] * pow(e, 15, P) - c[1] * pow(e, 30, P) - c[2] * pow(e, 45 - 12, P)) % P] + c
    # The opening: five rows of each layer follow from the values at the points, and the masks from the test.
    back = J.solve([[pow(e, 15 + j, P) for j in range(5)] for e in points]); masked = cut(f['masked values'], 10); leaves = []
    for p, col in zip(places, cut(s['columns'], 60)):
        x = point(p); L = J.basis(29, x); rows = []
        for k, top in enumerate(cut(col, 15)):
            side = [sum(a * b for a, b in zip(L, values[i][19 * k:19 * k + 19] + masked[4 * i + k])) - ev(top, e) for i, e in enumerate(points)]
            rows += top + [sum(a * b for a, b in zip(line, side)) % P for line in back]
        leaves.append(J.tree_leaf(ctx, p, el(rows + [ev(c, x) - sum(a * b for a, b in zip(g, rows)) for c, g in zip(cut(s['test'], 29), gm)])))
    nodes = iter(cut(bytes(s['nodes']), 48) + [b''])  # climb goes up 14 levels, one more than this tree has, so an empty node comes last
    need(J.climb(places, leaves, lambda: next(nodes)) == J.tree_node(root, b''), 'the opening misses the root')
    return block, R('leaf', string(ctx), le(st['a'], 8), salt, el(leaf)).read(48), HT48('first', ctx, block, st['binding'], one)

# ---- T3 and T4: the tests of one party on public bytes X; K is what the party keeps, and X['own ...'] what it has sent
def roots(bytes64, sid, i):  # early secret, secret of Toss, seed of the key block, nu, seeds of blocks
    d = HT('roots', bytes64, sid, le(i, 2)); return d.read(32), d.read(32), d.read(32), [d.below(P) for _ in range(4)], cut(d.read(32 * B), 32)
call_secret = lambda ctx, seed: HT('call-secret', ctx, seed).read(32)
def pool(X):  # Early, List, Toss and Link, without the proofs on key blocks
    S, sid, n = X['set'], X['sid'], len(X['set'])
    need([len(X[v]) for v in ('roots', 'early', 'list', 'secrets')] == [n * (48 * B + 64), 32 * n, n * (48 * B + 112), 32 * n], 'length')
    ro, li = cut(X['roots'], 48 * B + 64), cut(X['list'], 48 * B + 112); need(ro[S.index(ME)] == X['own roots'], 'the own place')
    need(all(HT('early-commit', sid, le(i, 2), s).read(64) == x[-64:] for i, s, x in zip(S, cut(X['early'], 32), ro)), 'the early commitment')
    need(li[S.index(ME)] == X['own list'], 'the own place')
    need(all(D('toss-commit', sid, le(i, 2), s) == x[-64:] for i, s, x in zip(S, cut(X['secrets'], 32), li)), 'the commitment of Toss')
    return {'early': HT('early', X['g'], X['sn'], X['dg0'], X['early']).read(64), 'toss': D('toss', X['g'], X['sn'], X['dg'], X['secrets']),
            'roots': [cut(x[:48 * B], 48) for x in ro], 'nodes': [cut(x[:48 * B], 48) for x in li], 'ties': cut(X['ties'], 22)}
def fix(r, F, A, X, K):  # the tests of Prove (J7)
    b, k, content, pick, scores = J.open_call(r, F, A, {**X, 'toss': K['toss']}); at = X['set'].index(ME)
    need(cut(X['prove'][:-len(scores)][-32 * r.size:], 32)[at] == X['own seed'] and get(scores, r.size)[at] == get(X['own scores'], r.Kb)[k], 'the own place')
    return {**K, 'k': k, 'content': content, 'ctilde': pick[1], 'scores': scores}
def body(X, name, n): need(X[name][:12] == X['sid'][:8] + le(X['block'], 4), 'head'); need(len(X[name]) == 12 + n, 'length'); return X[name][12:]
def call(r, X, K):
    n = r.size; rq = body(X, 'call', 70 * n); ls, ms, at = cut(rq[:22 * n], 22), cut(rq[22 * n:], 48), X['set'].index(ME)
    need(ls[at] + ms[at] == X['own l and m'], 'the own place'); quartet = (X['block'] * r.Kb + K['k']) // 4
    need([sum(v) % P for v in zip(*[get(x, 4) for x in ls])] == get(X['links'][22 * quartet:][:22], 4), 'the link')
    return {**K, 'l': ls, 'm': ms, 'view': HT('view', K['content'], le(K['k'], 2), K['scores'], rq[:22 * n], rq[22 * n:]).read(64)}
def ten(stream): words = list(dict.fromkeys(get(stream, 64, 13, None))); need(len(words) >= 10, 'fewer than ten words'); return sorted(words[:10])
positions = lambda sid, b, view, rs, j: ten(HT('positions', sid, le(b, 4), view, rs, le(j, 2)).read(104))
def opens(r, X, K):
    S, sid, b = X['set'], X['sid'], X['block']; pairs = [(x[:32], x[32:]) for x in cut(body(X, 'open', 80 * r.size), 80)]
    for i, (secret, half), nodes in zip(S, pairs, K['nodes']):
        need(node(context(sid, i, b), half, secret) == nodes[b], 'the kept node')
    read_for = [S[(S.index(ME) - n) % len(S)] for n in range(r.T)]  # the party and the T - 1 members before it
    return {**K, 'halves': [h for _, h in pairs], 'positions': {j: positions(sid, b, K['view'], b''.join(s for s, _ in pairs), j) for j in read_for}}
def answer(r, X, K, j, kept=None):
    """The tests on the reply of member j. A control names another member as kept, whose root, gamma, positions, m and half serve."""
    S, sid, b, k, toss, d = X['set'], X['sid'], X['block'], K['k'], K['toss'], (r.Kb - 1).bit_length(); at = S.index(j); a = b * r.Kb + k
    kept = j if kept is None else kept; ka = S.index(kept); path, one, two = X['reply'][:48 * d], X['reply'][48 * d:][:7358], X['reply'][48 * d + 7358:]
    need(0 < r.m0 < 2**7 and 0 <= r.m1 < 2**11 and 0 < r.b <= 45200 and abs(r.C) < 2**40 and 0 < r.slack < 2**32 and 0 < r.N1 <= 1120700, 'the row')
    st = dict(row=r, ctx=context(sid, j, b), a=a, c=C.ball(K['ctilde'], r.tau), shifts=J.shifts(toss, j, a), o=get(K['scores'], r.size)[at],
              l=get(K['l'][at], 4), t=get(K['ties'][at], 4), upsilon=J.upsilon(toss, j), **{'lambda': J.lambdas(toss)})
    st['binding'] = D('statement', K['content'], le(j, 2), le(k, 2), K['ctilde'], put([st['o']] + st['l'] + st['t']), r.record)
    block, leaf, m = verify(st, J.once(J.rotation, toss, j, b), K['roots'][ka][b], gamma(K['early'], context(sid, kept, b)), K['positions'][kept], one, two)
    need(m == K['m'][ka], 'the string m'); need(HT48('half', st['ctx'], block, J.up(leaf, k, cut(path, 48), J.leaf_node(st['ctx']))) == K['halves'][ka], 'the half')
    return block, HT('label', K['view']).read(64)

LEFT = '''signature of a run at row 207, transcript of a run at row 207, signature of a run at row 211, transcript of a run at row 211,
call: request for Answer to party 2, call: signature'''
UNREAD = '''The runs need the engine and secret draws, and the two digests of the call need the replies of all parties. No test reads the nodes of block 0,
the challenge and scores of attempt 0, a proof on a key block, or the 2 bytes of length before a proof at Answer. The own m of party 2
comes from the request. Off party 1, m is read only in the view, and the half only in the node. The attempt is the k of the request for Fix,
and its choice by steering score is not tested. The 64 values of the response must only be short. States, wipes, caps and times show in no byte.
No control meets the bounds on the row, a point under 2^20 or drawn twice, or the stop on fewer than ten words inside Open. A control meets some values or
bytes of its test, and not each. The call has T = N and one quartet, so it does not show which members are verified, a number apart from its place, or the
number of the quartet.'''
DEALT = bytes(32)  # the fresh bytes of the deal
SEEDS, SCORES, TWO = 2894, 3054, 48 + 7358  # where the seeds and the scores begin in the request for Fix, and the second part in the reply to Open
W, O, M, HALF, NODE, OWN, BIG = 'work', 'the opening misses the root', 'the string m', 'the half', 'the kept node', 'the own place', 'a value is too large'
flip = lambda b, bit=0: le(num(b) ^ 1 << bit, len(b))
write = lambda b, bit, n, v: le(num(b) & ~((1 << n) - 1 << bit) | v << bit, len(b))
add = lambda b, bit, v: write(b, bit, 44, ((num(b) >> bit) % 2**44 + v) % P)
swap = lambda b, n, at=0: b[:at] + b[at + n:at + 2 * n] + b[at:at + n] + b[at + 2 * n:]
def over(b, bit, n):  # P is added to the first of n values that has room for it in 44 bits, or else the first value becomes P
    return next((write(b, at, 44, v) for at in range(bit, bit + 44 * n, 44) if (v := (num(b) >> at) % 2**44 + P) < 2**44), write(b, bit, 44, P))
def main(path):
    V = J.vectors(path); seen, bad = set(), []; dg = lambda b: hashlib.shake_256(b).hexdigest(32)
    def say(name, ok): print('pass' if ok else 'FAIL', name, flush=True); bad.extend([] if ok else [name]); return ok
    def line(name, value): seen.add(name); say(name, V[name] == value)
    def c(name): seen.add('call: ' + name); return bytes.fromhex(V['call: ' + name])
    def why(f, *x):
        try: f(*x); return 'accepted'
        except Refused as e: return str(e)
    holds = lambda name, f, *x: say(f'{name} ({(got := why(f, *x))})', got == 'accepted')
    def control(name, reasons, f, *x):  # a second reason is that of a second run, with the challenges of the first part held
        for J.HOLD[:], want in zip(([], [1]), [reasons] if isinstance(reasons, str) else reasons):
            got = why(f, *x); say(f'control, {name}{", challenges held" * len(J.HOLD)} ({want}{"" if got == want else ", but " + got})', got == want)
        J.HOLD[:] = []
    line('record 203', J.Row(203, FORM).record.hex()); line('coefficients', dg(put(sum(gamma(b'\1' * 64, b'\2' * 70), []))))
    line('positions', str(positions(b'\1' * 64, 2, b'\3' * 64, b'\4' * 96, 5))); line('call secret', call_secret(b'\2' * 70, b'\5' * 32).hex())
    say('a repeated word is skipped', ten(put([9, 9, 8191, 9, 8191, *range(59)], 13)) == [*range(8), 9, 8191])
    say('the last word may be the tenth', ten(put([*range(9)] * 7 + [77], 13)) == [*range(9), 77])
    control('nine distinct words', 'fewer than ten words', ten, put([*range(9)] * 7 + [8], 13))
    none = lambda n: math.comb(2**13 - n, 10) / math.comb(2**13, 10); mean = sum(2**(13 - h) * (none(2**h) - none(2**(h + 1))) for h in range(13))
    say('the lengths of T2 and Table 1', (size(FIRST), size(second([])), asked(range(0, 8190, 819)), round(12094 + 48 * mean)) == (7358, 4736, 96, 16350))
    # The key, and what follows from the draws of Roots (T3). The bytes of Commit are those of the call in glaze_joined.py.
    raw = open(J.HERE + '/glaze-centred-reduced.bin', 'rb').read(); rho = b'\1' * 32; r = J.Row(207, FORM); A = J.matrix(r, rho); F = J.File(raw, A)
    pieces, _, keys, kappa = J.deal(r, DEALT); s = np.array(pieces).sum(0); t = (np.array(J.times(A, s[:r.l])) + s[r.l:]) % q
    pk = rho + put(((t + 4095) >> 13).ravel().tolist(), 10); g = J.G('pool-group', pk).read(64); line('call: public key', dg(pk))
    sn = bytes([207]) + D('steer-name', r.record, J.G('basis', rho, raw).read(64), bytes(64)); line('call: sn', sn.hex())
    S, sid, b = [0, 1, 2, 3, 4], b'\x0b' * 64, 1; head = sid[:8] + le(b, 4); draws = [roots(bytes([i + 1]) * 64, sid, i) for i in S]
    made = [[commit(context(sid, i, n), seed, dict(enumerate(J.hat(kappa[i]) + x[3]))) for n, seed in enumerate(x[4])] for i, x in zip(S, draws)]
    entries = [b''.join(m[0] for m in made[i]) + HT('early-commit', sid, le(i, 2), draws[i][0]).read(64) for i in S]
    line('call: entries of Roots', b''.join(entries).hex()); line('call: early secrets', b''.join(x[0] for x in draws).hex())
    seeds = [H('commit', x, J.hedge(keys, g, i, 2, x + head, b'\7' * 32)[:32]).read(32) for i in S for x in [context(sid, i, b)]]
    reveal, score, rq, v = c('request for Reveal'), c('request for Score'), c('request for Call'), c('reply to Open of party 1')
    scored, listed = cut(c('replies to Score'), 11), cut(c('entries of List'), 208)
    # The shares of the link (J6). In the test party 0 holds each E, the middle of the window, and each mu is a draw of its own stream.
    d, la = J.Raw('glaze-tossed/test-call', b''), J.lambdas(D('toss', g, sn, b'\x0d' * 64, b''.join(x[1] for x in draws)))
    ls = [[(d.below(P) + (r.level + r.window // 2) * (i == 0) * sum(x[j] for x in la)) % P for j in range(4)] for i in S]
    line('call: links', put([sum(x) % P for x in zip(*ls)]).hex()); say('each l of the request for Call follows from its shares', rq[12:122] == b''.join(map(put, ls)))
    X = {'sid': sid, 'set': S, 'block': b, 'g': g, 'sn': sn, 'dg0': b'\x0c' * 64, 'dg': b'\x0d' * 64, 'last': b'\x0e' * 64, 'message': b'm', 'pk': pk,
         't0': put((8191 - (t + 4095) % 8192).ravel().tolist(), 13), 'roots': c('entries of Roots'), 'early': c('early secrets'), 'list': b''.join(listed),
         'secrets': b''.join(x[1] for x in draws), 'ties': c('ties'), 'links': c('links'), 'bound': reveal[12:], 'challenges': score[12:],
         'prove': c('request for Fix'), 'call': rq, 'open': c('request for Open'), 'reply': v, 'own roots': entries[ME], 'own list': listed[ME],
         'own seed': seeds[ME], 'own scores': scored[ME], 'own l and m': put(ls[ME]) + cut(rq[122:], 48)[ME]}
    say('heads and lengths of Tables 1 and J6', [(x[:12], len(x)) for x in (reveal, score, X['prove'], rq, X['open'])] == [
        (head, n) for n in (76, 12 + 2 * 64, 14 + 2816 + 64 + 32 * 5 + 28, 12 + 70 * 5, 12 + 80 * 5)] and [*map(len, scored), len(X['links'])] == [11] * 5 + [22])
    say('each digest of a key block and each commitment of Toss follows from the draws', all(x[96:] == J.commit(context(sid, i, 2**32 - 1), d[2],
        J.key_places(kappa[i], d[3]), 76, 3)[0] + D('toss-commit', sid, le(i, 2), d[1]) for i, x, d in zip(S, listed, draws)))
    say('each call secret follows from its seed', [x[:32] for x in cut(X['open'][12:], 80)] == [call_secret(context(sid, i, b), draws[i][4][b]) for i in S])
    say('each seed of the pads follows from the hedge', cut(X['prove'][SEEDS:SCORES], 32) == seeds)
    # The steps of party 2 on the call, and on the proof of party 1.
    steps = lambda X: opens(r, X, call(r, X, fix(r, F, A, X, pool(X))))
    if not holds('Early, List, Link, Fix, Call and Open', steps, X): return 1
    K = steps(X); k, toss = K['k'], K['toss']; line('call: toss', toss.hex()); line('call: attempt', str(k))
    line('call: ties', b''.join(put(((np.array(J.upsilon(toss, i), dtype=object) @ J.hat(kappa[i]) + draws[i][3]) % P).tolist()) for i in S).hex())
    say('the scores stand in the request for Fix', [get(x, 2)[k] for x in scored] == get(K['scores'], 5))
    if not holds('Answer on the proof of party 1', answer, r, X, K, 1): return 1
    block, label = answer(r, X, K, 1); ctx, seed, (root, lines) = context(sid, 1, b), draws[1][4][b], made[1][b]
    test = (np.array(gamma(K['early'], ctx), dtype=object) @ np.array(lines[:80], dtype=object) + np.array(lines[80:], dtype=object)) % P
    say('the digest of the block and the salt follow from its seed', block == J.block_digest(ctx, root, test.ravel().tolist()) and
        bytes(read(v[48:TWO], FIRST)['salt']) == R('leaf-salt', string(ctx), string(seed), string(le(b * r.Kb + k, 8))).read(32))
    def short(reply, label):  # the response less its masks and c times the share is a part of a nonce, of deviation 42,500
        y = np.array(get(reply, 64, 20, PP)) - J.mul(C.ball(K['ctilde'], r.tau), pieces[ME][0])[:64]
        for j in set(S) - {ME}: y -= np.array([num(x) % PP for x in cut(H('mask', keys[min(ME, j), max(ME, j)], label).read(640), 10)]) * (1 if j > ME else -1)
        need(abs((y + PP // 2) % PP - PP // 2).max() < 2**18, 'not short')
    reply = c('reply to Answer of party 2, first 64 values'); holds('the response less its masks is short', short, reply, label)
    control('label', 'not short', short, reply, flip(label)); control('label of J7', 'not short', short, reply, D('label', K['content'], le(k, 2), K['scores'], rq[12:122]))
    control('response', 'not short', short, flip(reply, 19), label); control("response at p'", BIG, short, write(reply, 0, 20, PP), label)
    # Controls on the wire: the first and the last value of each field, values at or over P, unused bits and lengths.
    def fitted(X, K, j=1):  # a control that moves the positions cuts or fills the nodes, so that no length refuses
        n = size(second(K['positions'][j])); return answer(r, {**X, 'reply': v[:TWO] + le(num(v[TWO:]) % 2**(8 * n - 4), n)}, K, j)
    control('no change', ('accepted', 'accepted'), fitted, X, K); wire = lambda x, K=K: answer(r, {**X, 'reply': x}, K, 1); at, start = 0, {}
    wants = {'path': (HALF, HALF), 'salt': (W, M), 'counter': (W, W), **{n: (O, O) for n in ('values', 'masked values', 'columns', 'nodes')}}
    for name, n, bits in (('path', 48, 8), *FIRST, ('unused, first part', 1, 1), *second(K['positions'][1]), ('unused, second part', 4, 1)):
        for i in sorted({0, n - 1}):  # the last bit of the slack has the weight 0 on this row, so only the hashes read it
            want = 'unused bits' if name[:6] == 'unused' else (W, M) if (name, i) == ('bits', 214) else wants.get(name, (W, O))
            control(f'{name}, value {i}', want, wire, flip(v, at + i * bits))
        if bits == 44: control(f'{name}, a value over P', BIG, wire, over(v, at, n)); control(f'{name}, last value at P', BIG, wire, write(v, at + 44 * n - 44, 44, P))
        start[name] = at; at += n * bits
    for name, x in (('a byte over', v + b'\0'), ('a byte short', v[:-1]), ('a node over', v + bytes(48)), ('a node short', v[:-48])): control(name, 'length', wire, x)
    control('first part, a byte over', 'length', read, v[48:TWO + 1], FIRST); control('long z', ('z is too long',) * 2, wire, flip(v, start['z'] + 25))
    d = R('proof', J.FIRST['proof', 3], string(b'challenge'), string(b'work')).read(64); good = (n for n in range(2**24) if R('points', d, le(n, 8)).read(1) == b'\0')
    say('the counter is the least', write(v, start['counter'], 32, next(good)) == v); control('the next counter', O, wire, write(v, start['counter'], 32, next(good)))
    control('salt, with any m', (W, HALF), wire, flip(v, start['salt']), {**K, 'm': [ANY] * 5})
    for n in (0, 214, 219, 353, 355, 433): J.DROP[:] = [n]; control(f'no constraint {n}', O, wire, v); J.DROP[:] = []
    # Controls on what the party keeps, each with all else kept.
    one = lambda x, i, f=flip: [f(y) if n == i else y for n, y in enumerate(x)]; p1 = K['positions'][1]
    for name, want, x in (('roots', (W, O), one(K['roots'], 1, lambda y: one(y, b))), ('early', O, flip(K['early'])), ('m', M, one(K['m'], 1)),
                          ('positions', O, {1: sorted([p1[0] ^ 1, *p1[1:]])}), ('halves', HALF, one(K['halves'], 1)), ('l', (W, O), one(K['l'], 1)),
                          ('ties', (W, O), one(K['ties'], 1)), ('scores', (W, O), flip(K['scores'], 44)), ('content', (W, M), flip(K['content'])),
                          ('ctilde', (W, O), flip(K['ctilde'])), ('k', (W, O), 1 - k), ('toss', (W, O), flip(toss))): control('kept ' + name, want, wire, v, {**K, name: x})
    for i in S: control(f'kept node of party {i}', NODE, opens, r, X, {**K, 'nodes': one(K['nodes'], i, lambda y: one(y, b))})
    control('the record of the plain form', (W, M), answer, J.Row(207), X, K, 1); control('sid at Answer', (W, O), answer, r, {**X, 'sid': flip(sid, 511)}, K, 1)
    control('the statement of party 0', (W, O), answer, r, X, K, 0, 1); control('the proof as that of party 0', (W, O), fitted, X, K, 0)
    # Controls on each input of the steps, through all steps.
    whole = lambda name, x, more={}: fitted(Y := {**X, **more, name: x}, steps(Y)); EC, TC, BD = 'the early commitment', 'the commitment of Toss', 'the bound digest'
    some = [('sid', 0, EC), ('sid', 63, EC), ('g', 0, (W, O)), ('sn', 0, (W, O)), ('dg0', 0, O), ('dg', 0, (W, O)), ('last', 0, (W, O)), ('bound', 0, BD),
            ('message', 0, 'the pick'), ('pk', 0, 'the pick'), ('challenges', 64 * k, 'the pick'), ('links', 0, 'the link'), ('ties', 22, (W, O)),
            ('roots', 160 + 48 * b, (W, O)), ('roots', 160 * ME, OWN), ('list', 208 * ME + 96, OWN), ('prove', 0, 'head or length'), ('prove', 8, 'place'),
            ('prove', 12, BD), ('prove', 13, 'place'), ('prove', 14, BD), ('prove', SEEDS - 64, BD), *((n, at, 'head') for n in ('call', 'open') for at in (0, 8)),
            *((n, 6, OWN) for n in X if n[:3] == 'own')]
    for i in S:  # the entry of the party itself meets the test of the own place first
        own = lambda want: OWN if i == ME else want
        some += [('roots', 160 * i + 96, own(EC)), ('early', 32 * i, EC), ('list', 208 * i + 48 * b, own(NODE)), ('list', 208 * i + 144, own(TC)),
                 ('secrets', 32 * i, TC), ('prove', SEEDS + 32 * i, BD), ('prove', SCORES + 1 + 11 * i // 2, own((W, O) if i == 1 else O)),
                 ('call', 12 + 22 * i, own('the link')), ('call', 122 + 48 * i, own(O)), ('open', 12 + 80 * i, NODE), ('open', 44 + 80 * i, NODE)]
    for n, at, want in some: control(f'{n}, byte {at}', want, whole, n, flip(X[n], 8 * at))
    for n in ('roots', 'early', 'list', 'secrets', 'call', 'open'): control(f'{n}, a byte over', 'length', whole, n, X[n] + b'\0')
    for n, at, count in (('prove', SCORES, 5), ('call', 12, 4), ('links', 0, 4), ('ties', 22, 4)): control(f'{n}, at or over P', BIG, whole, n, over(X[n], 8 * at, count))
    control('two members change places at Early', EC, whole, 'roots', swap(X['roots'], 160), {'early': swap(X['early'], 32)}); fx = X['prove']
    for name, want, n, x in (('two members change places at Open', NODE, 'open', swap(X['open'], 80, 12)), ('another t0', 'the pick', 't0', bytes(len(X['t0']))),
            ('a unit moves from one l to another', O, 'call', add(add(rq, 96, 1), 96 + 3 * 176, -1)), ('prove, a byte over', 'head or length', 'prove', fx + b'\0'),
            *((f'scores that sum to {e}', 'the window', 'prove', add(fx, 8 * SCORES, e - sum(get(K['scores'], 5)))) for e in (r.level - 1, r.level + r.window)),
            ('k past the block', 'place', 'prove', write(fx, 96, 16, r.Kb)), ('scores, unused bit', 'unused bits', 'prove', flip(fx, 8 * len(fx) - 1))):
        control(name, want, whole, n, x)
    say('each other line is named as left out', set(V) - seen == set(LEFT.replace(',\n', ', ').split(', ')))
    print('left out:', LEFT, UNREAD, sep='\n'); print(len(bad), 'failed'); return int(bool(bad))

if __name__ == '__main__': sys.exit(main(sys.argv[1]))
