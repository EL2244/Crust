# Accept on bytes: hostile payers, one reading (bodies = rows), widths, request fuzz, full paths
import random
from negatives import *
class Row(View):   # only the chunks that need() names
    def __init__(s,b,r): super().__init__(b,r); s.ok=None; s.ok={k for o,n in need(s) for k in range(o//256,(o+n-1)//256+1)}
    def mem(s,o,n): assert s.ok is None or all(k in s.ok for k in range(o//256,(o+n-1)//256+1)); return s._m[o:o+n]
def rows(a,C,off=()):   # a reader that keeps only cells whose whole tag passes
    R=Rec(a,off)
    for h,b in enumerate(C.bl):
        ls=R.listed(h); o=[]
        for i,y in enumerate(b['bodies']):
            k=[Row(y,r) for r in range(len(y.A)) for c in [cut(View(y,r))] if c and (c[4]==tag(31,a.chg,c[0],c[3][0]<<8|c[3][1],y.A[r]) or (c[5]==tag(33,F(8,a.ik,c[3])[:16],c[0],0,y.A[r]) if c[1] else any(c[3]==tag(29,x,c[0],0,y.A[r]) for x in ls)))]
            if k: o.append((i,k))
        R.block(h,o,b['outs'])
    return R
print('# hostile payer edits one memo bit or field and signs with no Check: credited?, bodies = rows?')
def ed(f):
    def h(st,q):
        if st=='memo': f(q['memo'])
    return h
def evil(w,pays,**k): R,n=view(w,w.e); p=plan(w.e,w.C,w.C.base(),n[:1],pays,b'z',**k); sign(p); D=w.C.fork(len(w.C.bl)); assert D.add([form(p,al(p))])==[None]; return D
for ledger in(1,2):
    w=world(ledger); n0=len(view(w,w.b)[0].notes); cr=set(); dif=0
    for o in list(range(0,224))+list(range(224,1792,7)):
        def f(m): m[o]^=1<<o%8
        D=evil(w,[fat(w)],edit=ed(f)); R=Rec(w.b).scan(D,0,len(D.bl)); dif+=R.state()!=rows(w.b,D).state()
        if len(R.notes)>n0: cr.add(o)
    l=sorted(cr); print('ledger',ledger,'448 flips, differ',dif,'still credited at bytes',[(a,b) for a,b in zip([x for x in l if x-1 not in cr],[x for x in l if x+1 not in cr])],'(1 unused type bit, o, record, ch copy)')
    s5,s9=w.b.addr(5),w.b.addr(99); hy=s5[0][:81]+s9[0][81:97]+xor(xor(s9[0][97:104],B(99,7)),B(5,7))+s5[0][104:]
    for nm,pay,hk_,of in(('v < v_0',fat(w,v=1),None,'v0'),('viewer-made string on a foreign pk',fat(w,s=w.b.addr(5,w.e.own(N(1))[2])[0]),None,'fp'),('one word longer',fat(w),ed(lambda m:m.extend(Z)),None),('one word shorter',fat(w),ed(lambda m:m.__delitem__(slice(-32,None))),None)):
        D=evil(w,[pay],edit=hk_); print('  %-36s credited %d; test off: %s'%(nm,len(Rec(w.b).scan(D,0,len(D.bl)).notes)-n0,len(Rec(w.b,[of]).scan(D,0,len(D.bl)).notes)-n0 if of else '-'))
    # label of address 99 with t moved to address 5 (needs both j): passes only without the label test
    R,n=view(w,w.e); p=plan(w.e,w.C,w.C.base(),n[:1],[fat(w,i=0)],b'q'); m=bytearray(p.head['memo']); A=p.head['A'][0]; dt=(1|(p.expiry>>6)<<32,256); m[2:10]=s9[3][0]; m[18:26]=tag(33,s9[0][81:97],dt,0,A); m[120:127]=hy[97:104]; p.head['memo']=bytes(m); sign(p); D=w.C.fork(len(w.C.bl)); D.add([form(p,al(p))])
    print('  %-36s credited %d; test off: %d'%('label of another index, t moved',len(Rec(w.b).scan(D,0,len(D.bl)).notes)-n0,len(Rec(w.b,['label']).scan(D,0,len(D.bl)).notes)-n0))
# an ik holder pays under the rejection key
import hashlib
w=world(1); n0=len(view(w,w.b)[0].notes); e0=d.enc; d.enc=lambda ek,m:(lambda c:(c,hashlib.shake_256(F(5,w.b.ik,N(5,0,0,1))+c).digest(32)))(bytes(1568)); D=evil(w,[fat(w)]); d.enc=e0
print('  entry under the rejection key: credited',len(Rec(w.b).scan(D,0,len(D.bl)).notes)-n0,'test off:',len(Rec(w.b,['rej']).scan(D,0,len(D.bl)).notes)-n0)
print('# widths: c, fat, body bytes, most chunks a thin / fat row, request, calls, compressions (plain, cached)')
w=world(1)
for c,f in((1,0),(1,1),(2,0),(2,2),(3,0),(8,0),(9,1),(22,0),(22,22),(33,5),(64,0),(64,64)):
    R,n=view(w,w.a); ps=[fat(w,s=w.b.addr(1000+i)[0],v=40000) for i in range(f)]+[thin(w,R,v=40000) for i in range(c-f)]; p=plan(w.a,w.C,w.C.base(),n[:1],ps,b'w'); r=press(p); y=form(p,al(p)); assert r['memo']==y[0].memo
    D=w.C.fork(len(w.C.bl)); assert D.add([y])==[None]; k=[Row(y[0],i) for i in range(c)]; assert len(rows(w.b,D).notes)==1+c and rows(w.a,D).state()==view(w,w.a,D)[0].state()
    print(c,f,len(y[0].bytes()),max([len(v.ok) for v in k if not shape(v)[0]] or [0]),max([len(v.ok) for v in k if shape(v)[0]] or [0]),len(p.rq),r['cnt'])
print('# request fuzz: one byte changed; pressed ones that keep txid / change it')
random.seed(1)
for ledger in(1,2):
    w=world(ledger); R,n=view(w,w.a); p=plan(w.a,w.C,w.C.base(),n[:4],[thin(w,R),fat(w)],b'u'); r0=check(w.a,p.rq); st={}; same=[]
    for i in range(len(p.rq)):
        q=bytearray(p.rq); q[i]^=1<<random.randrange(8); r=check(w.a,bytes(q)); k=r if isinstance(r,str) else 'same' if r['txid']==r0['txid'] else 'other'; st[k]=st.get(k,0)+1
        if k=='same': same.append(i); assert r['lines']==r0['lines'] and r['kept']==r0['kept']
    for i in range(20000): q=bytearray(p.rq[:random.randrange(len(p.rq))]); check(w.a,bytes(q)+random.randbytes(random.randrange(300)))
    print('ledger',ledger,len(p.rq),st,'unread bytes',same[:40])
print('# full paths: 750 foreign bundles in the parent block, parent at height 2^19 - 26, base 2^19 + 4,071 (ledger 1) or 4,072 (ledger 2) (upper siblings filled)')
for ledger in(1,2):
    w=world(ledger); setup(lgL=19); [x.re() for x in(w.a,w.b,w.e)]; C=Chain(); o=pubout(w.a,0,10**8,b'f'); h0=2**19-64; C.bl=[dict(bodies=[],outs=[],head=Z)]*h0; C.full=[[H(18,N(v),Z)]*(h0>>v) for v in range(33)]
    for v in range(32): C.full[v+1]=[H(18,C.full[v][0],C.full[v][0])]*(h0>>v+1) if h0>>v+1 else []
    C.add(outs=[o],mints=[H(1,Z)]); run(C,18); ha=Host(w.a,h0); s=w.b.addr(77)[0]
    junk=lambda t:[Body(n=4,vbal=0,branch=1,expiry=9,x=0,id=Z,lane=Z,A=[H(1,N(t,i))],memo=bytes(128),e=0,pairs=[(H(2,N(t,i,k)),Z) for k in range(4)],fee=0,cmchg=H(3,N(t,i)),pin=None,sec=b'') for i in range(750)]
    for to,pub in(([],o[0]),([(s,50000,b'a')],None),([(s,50000,b'b')],None)):
        p=ha.send(C,to,b'k'+bytes([len(ha.plans)]),pub=pub); r=press(p); assert C.add([form(p,al(p))],raw=junk(len(C.bl)))[0] is None
        for _ in range(18): C.add(raw=junk(len(C.bl)) if len(C.bl)%8==7 else [],mints=[H(1,N(len(C.bl)))])
        print('ledger',ledger,['deposit','fat','thin'][len(ha.plans)-1],'inputs',len(p.ins),'request',len(p.rq),'evidence',len(p.pays[0].get('ev',b'')) if p.pays else 0,'calls, comp, cached, kem',r['cnt'])
        if len(ha.plans)==2: run(C,4096)
c0=list(cnt); w.b.show(5); print('show: calls, comp, cached, kem',[y-x for x,y in zip(c0,cnt)])
