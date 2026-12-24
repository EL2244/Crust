#!/usr/bin/env python3
# Truncates our note commitment cm to 2 bytes, so that brute force finds a second opening of a leaf, at a higher value.
# That opening passes the relation, but Val refuses its word Omega and hit() finds the collision. Honest inputs give no hit.
import ledger as L
L.OM=2;L.cf=lambda cm:cm+bytes(61)+b'\1';L.leaf=lambda cm,b:cm+b.to_bytes(61,'little')+b'\1'
def hit(s,b,w):
    H,_=L.hist(s,b['l']);T={}
    for t,x,pt,_w in s.all:
        if t<b['l']:
            for j,o in enumerate(pt['op']): T.setdefault(L.cmp(o,x['a'],j),(o,x['a'],j))
    for i in w['in']:
        if i['re']:
            q=(L.opf(*L.ow_(i['rc'],L.pkf(i['kd'],i['bl'],i['nk'])),i['v']),i['a'],i['j'])
            if T.get(L.cmp(*q),q)!=q: return True
    return False
r=[]
for _ in range(6):
    s,A,N=L.setup();f=L.form(s,L.pay(A,N));ok=(L.val(s,f[0],f[1],L.omega(f[2])),hit(s,f[0],f[2]))
    T=L.Acct();rc=L.R(32);op=L.opf(*L.ow_(rc,T.ad(1)[2]),999);a=1
    while L.cf(L.cmp(op,a,1))!=N[0]['c']: a+=2
    g=L.form(s,L.plan(T,[L.note(T,1,rc,999,a,1)],[],vbal=990));r.append((ok,s.blk([g]),L.val(s,g[0],g[1],L.omega(g[2])),hit(s,g[0],g[2]),s.pool<0))
print('honest (Val, Hit); twin mined, Val, Hit, pool < 0:',set(r))
