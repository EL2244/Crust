"""lying_provers.py : proofs whose digests all fit and which fail one test of Check alone. A group or approval proof of this kind must be refused as a full item of a
block proof, thin or stacked. A proof of any kind is put in each slot of a four-slot merge proof and in a one-slot merge proof. The honest
prover goes on over it, and Check of the parent must fail in the first sum of that slot and nowhere else. forged.sh builds the provers into LD."""
import os
os.environ.update(REAL='lans')
from hostile import *
d = Device(Z32); A = Host(d, 4); W = Twin(); W.mine(mint=[A.addr(rb(9), 12) + (10**7,) for i in range(9)]); W.mine(n=22); S = W.F; P = lib(1)
notes = A.notes(S); R = [A.pay(S, [(d.addr(0, 1), 5, b'')], rb(32), ins=[x])[0] for x in notes[:7]]; o = ob(R); own, rest = o.tops[:4], o.tops[4:]; missed = 0
@contextlib.contextmanager
def lying(k, v): os.environ[k] = v; yield; del os.environ[k]
def check(x):      # the tests of a merge proof's Check that fail, as bits (node/engine/check.h)
    q = derive(P, x.tops[0], x.ct(S), set())[0]; b = x.tops[0].body; e = N.nd_check(q.h, b, len(b)); P.free(q); return e
parents = lambda x, t: [check(node(S, x, rest[:c] + [t] + rest[c:], 2)) for c in range(4)] + [check(node(S, x, [t], 3))]
def line(name, lie, e, blocks, above):
    global missed
    ok = bool(e) == (lie != 'none') and all(bool(v) == bool(e) for v in blocks) and above == [bool(e) * k for k in (1, 2048, 2048, 2048, 1)][:len(above)]; missed += not ok
    print('%s, lie in %s: Check %#x' % (name, lie, e), *['; blocks'] * bool(blocks), *[v or 'valid' for v in blocks], *['; parents'] * bool(above), *map(hex, above), *['MISSED'] * (not ok), flush=True)
if not P.Q: N = C.CDLL(P.d + '/libnd_M_64.so'); N.nd_check.argtypes = [pf.vp, cp, sz]
for n in 2, 6, 10:      # a group with an approval proof; the last group of a ring, which has none, in a thin and in a stacked class
    p = A.ask(A.plan(S, [(d.addr(0, 1), 5, b'')], rb(32), ins=notes[7:], n=n))
    for lie in 'none rk g P1 P2 P3 v z'.split():
        with lying('GROUP_LIE', lie): r = A.release(p, A.prove(p, S, rb(32), any_=1))
        c = r.fill(S)[-1]; e = P.l.test_mask(c.hd, c.tab.b, c.stub, c.body); x = ob([r] + R)
        line('stage %d, group %d of %d' % (2 - P.Q, c.g, r.f.C), lie, e, [tr(W, forge(S, [L])) for L in ([r], [r] + R[:3])], [] if P.Q else parents(x, c.key))
    with lying('GROUP_LIE', 'nonce'): r = A.release(p, A.prove(p, S, rb(32), any_=1))
    c = r.fill(S)[-1]; e = P.l.test_mask(c.hd, c.tab.b, c.stub, c.body); v = [c.derive(), P.close([(0, c)], b'\0', 1), not P.Q and P.leafrec(c)]; missed += any(v) or e != 1
    print('the same without grinding: Check %#x; Derive, a block prover, a slot take it:' % e, *map(bool, v))
os.environ['STRINGS'] = LD + '/strings'
for lie, test in enumerate('none T1 T1 T1 T3 T2 T4 T4'.split()):      # the merger holds the strings that the prover hashed; a block prover unpacks the wire form
    with lying('APPROVAL_LIE', str(lie)): p = A.plan(S, [(d.addr(0, 1), 5, b'')], rb(32), ins=notes[7:]); r = zrel(A, p, S)
    c = r.fill(S)[0]; line('stage %d, approval proof' % (2 - P.Q), test, not c.ok(), [tr(W, forge(S, [L])) for L in ([r], [r] + R[:3])], [] if P.Q else parents(ob([r] + R), c.key))
del os.environ['STRINGS']
for ty in () if P.Q else (2, 3):
    f = P.nt[ty][0]
    for lie in ['none', 'g', 'omega', "P'", 'v', "g'"] + ["P'2", "J'", "J''"] * (f > 1) + ['%s %d' % (a, c) for a in ('P1', 'P2', 'J') for c in range(f)]:
        with lying('MERGE_LIE', lie): x = node(S, o, own[:f], ty)
        line('merge proof of %d slots' % f, lie, check(x), [], parents(x, x.tops[0]))
assert not missed
