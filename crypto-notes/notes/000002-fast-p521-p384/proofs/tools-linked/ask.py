#!/usr/bin/env python3
"""ask.py [BASE..] < questions: for each change that no state showed, whether the two meanings are equal in all states (z3).
BASE: the addresses at which hw can place its memory, for the questions of mode placed."""
import os, sys, re, z3, collections
from multiprocessing import get_context; Pool = get_context('spawn').Pool
VL = '/proc/sys/abi/sve_default_vector_length'
B = '(_ BitVec 64)'
def doubles(name, exact):
    """fma and fmaOk of Isa/Word.lean: by the theory of floating point, or as unknown functions of c and of a and b in either order (the order shows for two NaNs alone, where the model faults).
    fmaOk does not depend on the sign of a zero c."""
    ok, np, nc = re.fullmatch(r'\|Op.fma(Ok)? (\w+) (\w+)\|', name).groups(); head = '(define-fun %s ((a %s) (b %s) (c %s)) %s ' % (name, B, B, B, B)
    if not exact: u = name[:-1] + ' *|'; return '(declare-fun %s (%s %s %s) %s)' % (u, B, B, B, B) + head + '(let ((c %s)) (ite (bvult a b) (%s a b c) (%s b a c))))' % ('(ite (= (bvadd c c) (bvsub c c)) (bvsub c c) c)' if ok else 'c', u, u)
    f = lambda x, neg='false': '(fp.neg %s)' % f(x) if neg == 'true' else '((_ to_fp 11 53) %s)' % x
    r = lambda mode: '(fp.fma %s %s %s %s)' % (mode, f('a', np), f('b'), f('c', nc))
    plain = lambda x: '(or (fp.isZero %s) (fp.isNormal %s))' % (x, x)
    if not ok: return head + '(fp.to_ieee_bv %s))' % r('RNE')
    return head + '(ite (and %s %s %s (or (fp.isNormal %s) (and (fp.isZero %s) (fp.isZero %s)))) #x%016x #x%016x))' % (*map(plain, map(f, 'abc')), r('RNE'), r('RTP'), r('RTN'), 1, 0)
def ask(l):
    r = solve(l, False)
    if r[0] != 'sat' or '|Op.fma' not in l: return r
    r = solve(l, True, zeros=True)      # quick where the change does not concern the doubles
    return r if r[0] == 'sat' else solve(l, True)
def solve(l, exact, zeros=False):
    head, q = l.rstrip('\n').split('\t')
    d = ''.join('(declare-const %s (_ BitVec 64))' % v for v in set(re.findall(r'\b[rm]\d+\b', q)))
    d += ''.join(doubles(f, exact) if f.startswith('|Op.fma') else '(declare-fun %s (%s %s %s) %s)' % (f, B, B, B, B) for f in set(re.findall(r'\|[^|]*\|', q)))
    d += ''.join('(assert (bvule %s #x%016x))' % (v, (0xffffffff if 'KEPT' in os.environ and os.uname().machine == 'aarch64' else 0xffff) if v == 'r20' else 1) for v in set(re.findall(r'\br(?:1[6-9]|20)\b', q)))
    if zeros: d += ''.join('(assert (= %s #x%016x))' % (v, 0) for v in set(re.findall(r'\b(?:m\d|r\d\d\d|r[4-9]\d|r3[2-9])\b', q)))
    if 'r286' in q and os.uname().machine == 'aarch64': d += '(assert (bvule r286 #x0000000000000001))'      # DIT
    for v, k in zip(('r20', 'r287'), os.environ.get('KEPT', '').split()[2::2]):      # the bits of FPCR and FPSR that the core keeps
        if re.search(r'\b%s\b' % v, q): d += '(assert (= (bvand %s #x%016x) #x%016x))' % (v, ~int(k, 16) & 2 ** 64 - 1, 0)
    if os.path.exists(VL):      # a predicate has a bit for each byte of a vector
        d += ''.join('(assert (bvule r%d #x%016x))' % (l, 2 ** int(open(VL).read()) - 1) for l in range(36, 160, 8) if re.search(r'\br%d\b' % l, q))
    if 'page' in q: d += '(declare-const page (_ BitVec 64))(assert (or %s))' % ' '.join('(= page #x%016x)' % (int(b, 16) + 0x1000) for b in sys.argv[1:])
    s = z3.Solver(); s.set('timeout', 20000); s.from_string(d + q); r = str(s.check())
    if r == 'unknown':      # once more with products as unknown functions, squares not negative: what is impossible then is impossible
        t, done = z3.Solver(), {}
        def free(e):
            if e.get_id() not in done:
                c = [free(x) for x in e.children()]
                done[e.get_id()] = z3.Function('mul%d' % e.size(), *[e.sort()] * 3)(*c) if z3.is_app_of(e, z3.Z3_OP_BMUL) and len(c) == 2 else e.decl()(*c) if c else e
                if z3.is_app_of(e, z3.Z3_OP_BMUL) and len(c) == 2 and c[0].eq(c[1]) and e.size() == 128: t.add(z3.Implies(c[0] == z3.SignExt(64, z3.Extract(63, 0, c[0])), done[e.get_id()] >= 0))
            return done[e.get_id()]
        t.set('timeout', 20000); t.add(*map(free, s.assertions()))
        if t.check() == z3.unsat: r = 'unsat'
    if r == 'unknown': s.set('timeout', 600000); r = str(s.check())
    return r, head, ' '.join('%s=%x' % (v.name(), s.model()[v].as_long()) for v in s.model().decls() if v.arity() == 0) if r == 'sat' else ''
if __name__ == '__main__':
    n = collections.Counter()
    Q = list(sys.stdin)
    for r, h, m in Pool(int(os.environ.get('J', 8))).imap_unordered(ask, Q, 4) if Q else []:
        n[r] += 1
        if r != 'unsat': print(r + ' ' + h, m, sep='\t')
    print('ASKED', dict(n))
