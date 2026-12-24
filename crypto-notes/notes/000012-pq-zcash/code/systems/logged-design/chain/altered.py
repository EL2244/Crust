"""altered.py : blocks of every form with real proofs, each followed by altered copies, for the second validator (DUMP names the folder).
BR is the branch list, ALT the number of copies a block. A copy has one bit flipped in its stubs, log or block proofs, a block proof of another
length, or false items under honest proving. LIES names one form: LD holds the block prover of seal/cheats.h (compare_proofs.sh builds it), and
its cheats are tried in turn."""
from hostile import *
ALT = ev('ALT', 30)
d = Device(Z32); A = Host(d, 4); W = Twin(); count = collections.Counter()
W.mine(mint=[A.addr(rb(9), 12) + (10**7,) for i in range(90)]); W.mine(n=22)
notes = iter(A.notes(W.F))
pay = lambda n=2: A.pay(W.F, [(d.addr(0, 1), 5, b'')], rb(32), n=n, ins=[next(notes)])[0]

def rebuilt(raw, j, at, bit):
    B = Blk(raw); c = B.col[:12]; x = bytearray(c[j]); x[at % len(x)] ^= bit; c[j] = bytes(x)
    return raw[:B.n - 32] + cdg(c) + J(leb(len(y)) + y for y in c)

def reframed(raw, f):      # the first block proof as f gives it
    B = Blk(raw); c = B.col[:12]; c[10] = J(leb(len(x)) + x for x in [f(B.seals[0])] + B.seals[1:])
    return raw[:B.n - 32] + cdg(c) + J(leb(len(y)) + y for y in c)

def nonces(x, more, bit=0): n = num(x[:2]); return le(n + more, 2) + x[2:n + 1] + bytes([x[n + 1] | bit]) + bytes(more) + x[n + 2:]
FRAMES = [lambda x: x + b'\0', lambda x: x[:-1], lambda x: x[:1], lambda x: nonces(x, 1), lambda x: nonces(x, 0, 128), lambda x: bytes(2) + x[2:], lambda x: le(1, 2) + x[2:3] + x[num(x[:2]) + 2:]]

def lies(name, *lists):
    honest = mine(W.F, lists)
    for kind, places in ('message', 999), ('kept', 3), ('table', 3), ('unground', 3), ('late', 9):
        for k in range(places):
            os.environ['CHEAT'] = '%s %d' % (kind, k); raw = mine(W.F, lists, any_=1); del os.environ['CHEAT']
            if raw == honest: break
            count[name, kind + (' refused' if tr(W, raw) else ' TAKEN')] += 1

def trial(name, *lists):
    if os.environ.get('LIES'): return name == os.environ['LIES'] and lies(name, *lists)
    raw = mine(W.F, lists); assert not tr(W, raw); count[name, 'taken'] += 1
    for f in FRAMES:
        x = reframed(raw, f)
        if x != raw: count[name, 'refused' if tr(W, x) else 'TAKEN'] += 1
    for i in range(ALT): count[name, 'refused' if tr(W, rebuilt(raw, 8 + i % 3, rnd.randrange(1 << 20), 1 << rnd.randrange(8))) else 'TAKEN'] += 1

def false():      # a body is spoiled, and the prover goes on
    R = [pay() for _ in range(3)]; b = bytearray(R[1].b[0]); b[rnd.randrange(len(b))] ^= 4; R[1].b[0] = bytes(b)
    count['false item', 'refused' if tr(W, mine(W.F, [join(R)], any_=1)) else 'TAKEN'] += 1

R = [pay() for _ in range(9)]; big = pay(7); wide = pay(20)
trial('one', join(R[:1])); trial('two', join(R[:2])); trial('five', join(R[:5])); trial('rings', join([big, wide] + R[:2])); trial('two lists', join(R[:3]), join([big]))
for i in range(4): false()
if not isQ(W.F.t):
    m = merge(W.F, join(R[:6] + [big])); one = merge(W.F, m, ty=3); gone = {R[0].f.wid, R[1].f.wid, R[2].f.wid, R[3].f.wid, R[5].f.wid}
    trial('merged', m); trial('lifted', one); trial('cut', robj(m.wire()).check(W.F).cut(lambda f: f.wid in gone)); trial('merged ring', merge(W.F, join([wide])))
    trial('mixed', join([m, R[7]]), join(R[8:])); trial('merged again', merge(W.F, join([one, R[7], R[8]])))
for k in sorted(count): print(*k, count[k])
assert not any('TAKEN' in k[1] for k in count)
