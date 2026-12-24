"""forged_blocks.py : honest block proofs put under other lists, covers, heights and branches, and false items proved by force. No block may be taken.
BR is a list of two branches. Keys and coins come from fixed seeds."""
import os
os.environ.setdefault('REAL', 'lans'); os.environ.setdefault('BR', '0:M:64,44:M:64')
from hostile import *
import itertools
d = Device(Z32); A = Host(d, 4); W = Twin(); OFF.update(('h.tail', 'h.retry')); taken = 0
W.mine(mint=[A.addr(rb(9), 12) + (10**7,) for i in range(60)]); W.mine(n=BR[1][0] - 5 - W.F.t)
notes = iter(A.notes(W.F)); S = W.F; P = lib(1)
pay = lambda n=2, w=W: A.pay(w.F, [(d.addr(0, 1), 5, b'')], rb(32), n=n, ins=[next(notes)])[0]
proof = lambda o, w=W: seal(w.F, ob(o), w.F.t)
order = lambda o, tops: Obj(o.fs, list(tops), o.x)
def report(name, blocks, w=W):
    global taken
    v = collections.Counter(tr(w, b) or 'TAKEN' for b in blocks); k = v.pop('TAKEN', 0); taken += k
    print(name + ':', len(blocks), 'blocks,', k, 'taken; refused by', *sorted(v), flush=True)
def control(name, *L, w=W, **k): r = tr(w, forge(w.F, L, **k)); assert not r, (name, r); print(name + ': valid', flush=True)

R = [pay() for _ in range(8)]; ring = pay(6); wide = pay(20)
for n in 2, 3, 4:      # thin and stacked classes
    o = ob(R[:n]); s = proof(o)
    report('%d items in another order' % n, [forge(S, [order(o, t)], fs=o.forms(), seals=[s]) for t in list(itertools.permutations(o.tops))[1:]])
    report('%d items, one exchanged' % n, [forge(S, [R[:i] + [R[7]] + R[i + 1:n]], seals=[s]) for i in range(n)])
    report('%d items, one moved to the next list' % n, [forge(S, [R[:i] + R[i + 1:n], [R[i], R[7]]], seals=[s, proof(R[7])]) for i in range(n)])
L = [R[:3], R[3:5], R[5]]; s = list(map(proof, L))
report('block proofs reordered, repeated, dropped or added', [forge(S, L, seals=[s[i] for i in p]) for k in (2, 3, 4) for p in itertools.product(range(3), repeat=k) if p != (0, 1, 2)])
report('two block proofs joined or split', [forge(S, L[:2], seals=x) for x in ([s[0] + s[1], b''], [s[0] + s[1][:1], s[1][1:]], [s[0][:-1], s[0][-1:] + s[1]])])
o = ob(ring); s = proof(o)
control('classes listed in another order', order(o, o.tops[2:] + o.tops[:2]), fs=o.forms(), seals=[s])
report('stubs of a ring exchanged', [forge(S, [Rel(r.f.but(**{k: getattr(r.f, k)[::-1]}), r.b, r.ab)], seals=[proof(r)]) for r, k in ((ring, 'aps'), (wide, 'stubs'))])
def exchanged(r):
    for i, j in itertools.combinations(range(r.f.C), 2):
        b = list(r.b); b[i], b[j] = b[j], b[i]
        if len(b[i]) == len(b[j]) and j < i + 3: yield Rel(r.f, b, r.ab)
    yield Rel(r.f, r.b, r.ab[::-1])
report('bodies of a ring exchanged, forced', [forge(S, [x]) for x in exchanged(ring)])
report('the same in stacked classes', [forge(S, [[x] + R[:3]]) for r in (ring, wide) for x in exchanged(r)])
o = ob(R[0]); I = items(P, [o.tops], (), o.ct(S))[0][0]; s = P.close(I, b'\1'); assert s and not P.verify(I, b'\1', s)
report('a pay field that is not null', [forge(S, [o], seals=[s])])

if not P.Q:
    m = merge(S, ob(R[:4])); m2 = merge(S, ob(R[4:8])); one = merge(S, m, ty=3); K = m.keys(); sm = proof(m)
    report('block proof of another cover', [forge(S, [x], seals=[y]) for x, y in ((m, proof(one)), (one, sm), (m, proof(R[:4])), (ob(R[:4]), sm), (merge(S, ob(R[3::-1])), sm))])
    report('tops in another order', [forge(S, [join([m2, m])], seals=[proof(join([m, m2]))])])
    heads = lambda o, f: Obj(o.fs, o.tops, {k: f(k) for k in o.x})
    report('heads exchanged, forced', [forge(S, [heads(m, lambda k: m.x[K[p[K.index(k)]]])]) for p in list(itertools.permutations(range(4)))[1::4]])
    report('a head from another tree, forced', [forge(S, [heads(m, lambda k: m2.x[m2.keys()[0]] if k == K[i] else m.x[k])]) for i in range(4)])
    w = merge(S, ob(wide)); Kw = w.keys(); fit = [(i, j) for i, j in itertools.combinations(range(10), 2) if len(w.x[Kw[i]]) == len(w.x[Kw[j]])]
    report('heads of one ring exchanged, forced', [forge(S, [heads(w, lambda k: w.x[{Kw[i]: Kw[j], Kw[j]: Kw[i]}.get(k, k)])]) for i, j in fit[::3]])
    control('heads moved to another block proof', m, R[7], mv=[(0, 1), (2, 1)])
    moved = Blk(forge(S, [m, R[7]], mv=[(0, 1)])).seals
    report('other heads moved', [forge(S, [m, R[7]], mv=v, seals=moved) for v in ([], [(1, 1)], [(0, 1), (1, 1)])])
    cuts = [m.check(S).cut(lambda f: f.wid in g) for k in (1, 2, 3) for g in itertools.combinations([r.f.wid for r in R[:4]], k)]; sc = list(map(proof, cuts))
    report('block proof of another cut', [forge(S, [c], seals=[sc[(i + j) % len(sc)]]) for i, c in enumerate(cuts) for j in (1, 5)])
    t = m.tops[0]; body = lambda x: Obj(m.fs, [Nd(t.ty, t.om, t.r, t.s, x, t.inf)], m.x)
    report('top with another body, forced', [forge(S, [body(x)]) for x in [m2.tops[0].body] + [flip(t.body, rnd.randrange(len(t.body)), 1 << rnd.randrange(8)) for _ in range(12)]])
    k0, k1 = K[:2]
    def false_child(ty):      # a merger goes on over a spoiled body, and the head is the true one
        r = R[1]; o = ob([R[0], Rel(r.f, [flip(r.b[0], rnd.randrange(5000, len(r.b[0])))], r.ab)]); x = node(S, o, o.tops[ty - 2:], ty); x.x[k1] = m.x[k1]; return x
    F_ = [false_child(ty) for ty in (2, 2, 3, 3)]
    report('false group under a top', [forge(S, [x]) for x in F_])
    report('false group under two merge proofs', [forge(S, [node(S, x, x.tops[:1], ty)]) for x in F_ for ty in (2, 3)])
    def cut(x, k): P.free(derive(P, x.tops[0], x.ct(S), set())[0]); return x.cut(lambda f: f.wid == k[0])
    report('false group, its neighbour cut away', [forge(S, [cut(x, k0)]) for x in F_[:2]])

old = [ob(R[:1]), ob(R[:4])] + [merge(S, ob(R[:4])) for _ in range(not P.Q)]; so = list(map(proof, old)); U = fork(W); U.mine()
for o, s in zip(old, so): control('a block proof at the next height', o, w=U, seals=[s])
U.mine(n=BR[1][0] - U.F.t); nb = lambda r: Rel(r.f.but(br=2), r.b, r.ab); P2 = lib(2)
report('payments and block proofs of the last branch', [forge(U.F, [list(map(nb, R[:n]))], seals=[s]) for n, s in zip((1, 4), so)], U)
new = [pay(w=U) for _ in range(4)]; under = lambda o: P.close(items(P2, [o.tops], (), o.ct(U.F))[0][0], b'\0', 1)
print("the last branch's prover takes new payments:", any(under(ob(new[:n])) for n in (1, 4)))
control('new payments', new, w=U)
valid(S, forge(S, R[:2])); assert len(set(P.last)) == 2      # the last state of each block proof is kept
assert not taken
