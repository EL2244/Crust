"""single_terms.py : cases for single terms of the block rules that the suites leave untouched. Ideal proofs; keys and coins come from fixed seeds."""
import os, subprocess, sys
os.environ.update(REAL='', BR='0:M:64,30:M:64:UID=9')
from hostile import *
d = Device(Z32); A = Host(d, 4); W = Twin(); OFF.update(('h.tail', 'h.retry', 'h.deep')); me = d.tkey(4); near = me[:-1] + bytes([me[-1] ^ 1])
W.add(forge(W.F, [], mint=[A.addr(rb(9), 12) + (10**7,) for i in range(4)], out=[(me, 10**6)] * 12 + [(near, 10**6)])); W.mine(n=8); S = W.F; coins = A.coins(S)
plan = lambda tin, **k: A.plan(S, [], rb(32), ins=[], tin=tin, **k); moved = lambda r, **k: Rel(r.f.but(**k), r.b, r.ab)
def verdict(*L, without=(), **k):
    with off(*without): return tr(W, forge(S, L, **k))
case = {}
signed = [A.pay(S, [], rb(32), ins=[], tin=[c])[0] for c in coins[:10]]
case['ten signed deposits in a block'] = verdict(signed) == ''
f = signed[0].f.but(exp=0); e = A.evid(plan(coins[:1]), d.sig(4, f.m))
with off('tr.exp', 'vseal'): b = forge(S, [moved(signed[0], exp=0, ts=e)], seals=[b'x']); taken = not tr(W, b)
with off('vseal'): case['a signed deposit needs an expiry'] = taken and tr(W, b) == 'tr.exp'
q = next(q for q, c in S.ut.items() if c[0] == near)
with off('tr.aw'): b = forge(S, [zrel(A, plan([(4, q, 10**6)], rt=1), S)])
case['an address is compared to its last byte'] = tr(W, b) == 'tr.aw'
r = A.pay(S, [], rb(32), ins=[], tin=coins[10:11], rt=1, n=4)[0]
with off('tr.a0', 'vseal'): b = forge(S, [moved(r, a=r.f.a[::-1])], seals=[b'x'])
with off('vseal'): case['a ring deposit opens the name of group 0'] = tr(W, b) == 'tr.a0'
t = lambda i, x: hl('tq', x, i << 40 | len(x), 32); a, k, p = rb(32), rb(64), rb(64)
case['transparent addresses by hand'] = xR(a, k) == t(0, a + PID + k) and xS(a, p) == t(4, a + t(1, b'\1' + p))
W.mine(n=BR[1][0] - 1 - S.t); last = Blk(W.mine()); first = Blk(W.mine())
case['a header is hashed under its own branch'] = [B.hd for B in (last, first)] == [hl('hc', BD[i] + B.raw[:B.n], 13 << 40 | 32 + B.n, 32) for i, B in enumerate((last, first))]
r = A.pay(W.F, [], rb(32), ins=[], tin=coins[:2], rt=1)[0]
case['the core names its branch'] = r.f.core[12:44] == BD[1]
case['each transparent input is charged, by its branch'] = ftm(r.f) == 350 + 150 + 2 * 9
case['no first stage after the second'] = subprocess.run([sys.executable, '-c', 'import ledger'], env=dict(os.environ, BR='0:M:64,9:Q:64'), capture_output=True).returncode > 0
print(len(case), 'single terms,', [k for k, v in case.items() if not v] or 'all hold'); assert all(case.values())
