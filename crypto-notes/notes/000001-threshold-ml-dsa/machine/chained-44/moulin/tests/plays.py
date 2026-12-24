"""plays.py OUT [quick] [1 2 3]: plays against the printed C: cheating parties, a cheating coordinator, clones, repeated coins, rolled-back and damaged stored shares."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
import numpy as np
out = sys.argv[1]; W = World(CBack(out, inplace=True), Coord(out + '/coord.so'), seed=b'plays'); res = []
def say(name, ok, note=''): res.append(bool(ok)); print('ok  ' if ok else 'FAIL', name, note, flush=True)
W.committee(1, 3, 1, 5); fp = W.keygen(1); pk = fp[64:1376]; S = list(range(5))
def flip(n, who, off):
    def t(r, m, rep):
        if r == n and rep is None: b = bytearray(m[who]); b[off if off >= 0 else len(b) + off] ^= 1; m[who] = bytes(b)
    return t
def files(d): return sum(len(v) for p, v in W.files.items() if p[0] == d)
quick = 'quick' in sys.argv; part = lambda k: not {'1', '2', '3'} & set(sys.argv[2:]) or k in sys.argv[2:]
W.committee(4, 3, 1, 4)
batch = lambda tamper=None: W.batch(1, fp, 32, S, 2, 5, tamper)
B0 = []
def fresh():
    """a clone of one ready batch"""
    if not B0: B0.append(batch())
    b = B0[0]; return dict(b, procs=[p.copy() for p in b['procs']], left=list(b['left']), ph=list(b['ph']))
if part('1'):
    # a party adds an error to a value under the seal (48 (m - 1) bytes of tags, 48 zero bytes): no run passes its check
    f0 = files(1); got = [W.keygen(1, flip(n, 0, 48 * 5)) for n in range(3, 23, 1 + 3 * quick)]
    say('error in each round of key generation', all(isinstance(g, tuple) for g in got) and files(1) == f0, str([g[0] for g in got if isinstance(g, tuple)]))
    got = [W.keygen(1, flip(n, 1, 48 * 5 + o)) for n, o in ((24, 3), (24, 9500), (25, 3), (26, 3), (27, 3), (27, 240))]; say('error after the commit point of key generation', all(isinstance(g, tuple) for g in got), str([g[0] for g in got]))
    W.committee(3, 3, 1, 7); fp3 = W.keygen(3)
    got = [W.batch(3, fp3, 32, list(range(7)), 3, 5, tamper=flip(n, w, 48 * 7 * (n > 2) + (512 if n == 4 and w == 0 else 245760 if n == 3 and w == 0 else 0))) for n in range(2, 18, 1 + 4 * quick) for w in (0, 6) if w == 0 or n <= 11 or n in (13, 15, 17)]
    say('error in each round of a batch', all(isinstance(g, tuple) for g in got), str([g[0] for g in got if isinstance(g, tuple)]))
    f0 = files(4); got = [W.reshare(1, 4, fp, [2, 3, 4], flip(n, 0, 48 * 7 * (n > 2) + (64 if n == 6 else 0) * 6)) for n in (2, 4, 5, 6)]
    say('error in a resharing', all(isinstance(g, tuple) for g in got) and files(4) == f0, str(got))
if part('2'):
    # silence keeps its verdict: a false tag or sum in the last reply is revealed only at the next message
    def last(off):
        def t(r, m, rep):
            if r == 20 and rep: b = bytearray(rep[0]); b[off] ^= 1; rep[0] = bytes(b)
        return t
    code = lambda *c: b''.join(struct.pack('<H', x) for x in c); state = lambda p: int(p.store[0][0])
    B = batch(last(-64 * 5 - 1)); P = B['procs'][0]; say('false sum in the last reply ends the batch', W.last[0] == b'' and W.call(P, 'begin', code(0, 1024), b'\0\0m') == b'' and state(P) == 6)
    # online: items serve once, and refused requests change nothing
    B = fresh(); P = B['procs']; s = W.sign(B, b'\0\0one', free=False); same = lambda f: all((lambda u: f(p) == b'' and all((x == y).all() for x, y in zip(u, p.store)))([x.copy() for x in p.store]) for p in P)
    for name, I in (('a used nonce', code(0, 1025)), ('a used phase number', code(4, 1024)), ('an item that has not returned', code(34, 1025)), ('no nonce', code(1025)), ('no phase number', code(4, 5)),
                    ('four nonces', code(4, 5, 6, 7, 1025)), ('falling codes', code(5, 4, 1025)), ('a phase number beyond the kits', code(4, 1024 + 24)), ('an odd length', code(4, 1025) + b'\0')):
        say('request with ' + name, same(lambda p: W.call(p, 'begin', I, b'\0\0two')))
    say('request with first byte 255', same(lambda p: W.call(p, 'begin', code(4, 1025), b'\xffx')))
    say('request with an empty message is taken', all(W.call(p.copy(), 'begin', code(4, 1025), b'') for p in P))
    good = W.freed; j = W.pos; g = W.chal
    say('free of another form or phase changes nothing', all(same(lambda p: W.call(p, 'free', x)) for x in (good[0][:-1], good[0] + b'\0', b'\1' + good[0][1:], good[0][:2] + b'\xff' * 45)))
    if j < 3:
        c = [p.copy() for p in P]; W.call(c[0], 'free', good[1]); say('the key of another signer ends the process', state(c[0]) == 6 and not c[0].store[1].any())
        W.call(c[1], 'free', good[1][:1] + bytes([g ^ 1]) + good[1][2:]); say('the key at the other side ends the process', state(c[1]) == 6)
        x = bytearray(good[2]); x[44] ^= 1; W.call(c[2], 'free', bytes(x)); say('a key with one bit changed ends the process', state(c[2]) == 6)
    for p, x in zip(P, good): W.call(p, 'free', x)
    say('a second free changes nothing', all(state(p) == 4 for p in P) and all(same(lambda p: W.call(p, 'free', x)) for x in good))
    say('items up to the released place never return', all(same(lambda p: W.call(p, 'begin', code(32 + a, 1025), b'\0\0x')) for a in range(min(j + 1, 3))))
    B = fresh(); P = B['procs']; keep = {}
    def early(n, m, r):
        if n == 2 and r: keep['ok'] = same(lambda p: W.call(p, 'free', bytes(47)))
    W.sign(B, b'\0\0m', tamper=early); say('free before round 3 changes nothing', keep.get('ok'))
    def notice(n, m, r):
        if n == 1 and r: [W.call(p, 'free', bytes([1, 6]) + bytes(45)) for p in P]
    s = W.sign(B, b'\0\0m', tamper=notice); say('a notice ends the phase, and its nonces stay spent', s is None and all(state(p) == 4 for p in P) and same(lambda p: W.call(p, 'begin', code(35, 1026), b'\0\0x')))
    for n, off, what in ((1, 48 * 5, 'late coin under the seal'), (1, 0, 'view tag'), (1, -1, 'tag on the late coin'), (2, 0, 'entry'), (2, -1, 'tag')):
        B = fresh(); s = W.sign(B, b'\0\0m', tamper=flip(n, 1, off)); say('changed %s in round %d' % (what, n), s is None)
    def fsum(n, m, r):
        if n == 1 and r: x = bytearray(r[0]); x[-1] ^= 1; r[0] = bytes(x)
    B = fresh(); s = W.sign(B, b'\0\0m', tamper=fsum); say('false sum in reply 1 ends the process', s is None and state(B['procs'][0]) == 6)
    B = fresh()
    def chal(n, m, r):
        if n == 3 and r is None: x = bytearray(m[1]); x[0:1350:9] = bytes(v ^ 1 for v in x[0:1350:9]); m[1] = bytes(x)
    s = W.sign(B, b'\0\0m', tamper=chal); say('false terms of the challenge: no encrypted response opens', s == [] and W.chal == 6)
    n = ok = 0
    for t in range(1 if quick else 3):
        B = batch(); seen = set()
        while B['left'] and B['ph']: s = W.sign(B, b'\0\0r%d' % n); n += 1; ok += sum(verify(pk, b'\0\0r%d' % (n - 1), x) for x in s); seen |= set(B['left'])
    say('reuse over whole batches', ok >= n * 0.5 and max(seen | {0}) >= 32, '%d of %d phases sign' % (ok, n))
if part('3'):
    # clones: all signers but one are cloned, and the clones are asked for another message on the same items
    code = lambda *c: b''.join(struct.pack('<H', x) for x in c)
    def phases(B, procs, M, left, p, no=0):
        B2 = dict(B, procs=procs, left=list(left), ph=[p], n=no); keep = []
        return W.sign(B2, M, 3, lambda n, m, r: keep.append((n, list(m))) if r is None else None), keep
    B = fresh(); cp = [p.copy() for p in B['procs']]; base = [p.copy() for p in cp]
    phases(B, B['procs'], b'\0\0first', [0, 1, 2], 0)
    for name, left, p in (('same codes', [0, 1, 2], 0), ('same nonces, another phase number', [0, 1, 2], 1), ('same phase number, other nonces', [4, 5, 6], 0)):
        s, keep = phases(B, [x.copy() for x in cp[:4]] + B['procs'][4:], b'\0\0second', left, p); say('four of five cloned, ' + name + ': the late coin stays sealed', s is None and max(n for n, _ in keep) == 1)
    # the seal of a clone on another request does not open with the tags of the first request
    m1 = [W.call(x.copy(), 'begin', code(0, 1024), b'\0\0a') for x in base]; m2 = [W.call(x.copy(), 'begin', code(0, 1024), b'\0\0b') for x in base]
    say('seals on two requests differ throughout', all(sum(u == v for u, v in zip(a, b)) < 12 for a, b in zip(m1, m2)))
    def any_sig(tag, p): return next((s for s in (phases(B, [x.copy() for x in base], b'\0\0%s%d' % (tag, t), [0, 1, 2], p)[0] for t in range(3)) if s and W.pos == 0), None)
    say('control: all five cloned, one nonce signs two messages (the game counts this as a session with no good party)', any(any_sig(b'a', p) and any_sig(b'b', p) for p in range(8)))   # the kit decides most of the outcome
    # repeated coins at all parties but one, on another task or other nonces: messages differ
    def twice(rep):
        name = fp[:64]; inp = name + bytes([32, 2, 5, 5] + S); co = [W.rnd(64) + bytes(8) for _ in S]; outs = []
        for r in range(2):
            pm = [W.start((1, i), 'batch', 1, inp, co[i] if i in rep else None) for i in S]; tk = task(16, 32, 2, 5, 1, 1, S, name, pk, fp[1376:4448])
            h = W.r.l.coord_new(4, 1, 1, 32, 2, 5, 0, bytes(S), tk, len(tk), pk, bytes(128)); c, rp, _ = W.r.round(h, [x[1] for x in pm])
            outs.append([W.call(x[0], 'first', y) for x, y in zip(pm, rp)])
        return outs
    o = twice({0, 1, 2, 3}); say('repeated coins at four of five: no message of round 2 repeats', all(a != b for a, b in zip(*o) if a))
    o = twice(set(S)); say('repeated coins at all: the run repeats byte for byte', o[0] == o[1])
    # a resharing keeps the key; a zero page in the secret part of a stored share of the old committee stops its next batch
    fp4 = W.reshare(1, 4, fp, [2, 3, 4]); say('resharing keeps the key', fp4[64:4448] == fp[64:4448])
    x = W.files[1, 0]; i = next(k for k, y in enumerate(x) if y[0][:64] == fp[:64]); good = x[i]; x[i] = (good[0], bytes(4096) + good[1][4096:])
    g = batch(); say('a zero page in a share stops the batch (the caller must catch it before: rule D3)', isinstance(g, tuple), str(g if isinstance(g, tuple) else '')); x[i] = good
print('%d of %d plays as expected' % (sum(res), len(res))); sys.exit(not all(res))
