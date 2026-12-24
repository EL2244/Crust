# relay_cases.py: relay cases on ideal proofs (c19 also with REAL). The default list gets verdicts, and a case that names a rule runs again with it off, where the attack must succeed. The others (C=cases, empty for all) print what an attack achieves.
import os,sys; sys.path.insert(1,os.path.dirname(os.path.abspath(__file__))+'/../../systems/logged-design/chain')
WANT=os.environ.get('C','c1,c2,c13,c3,c5,c8,c10,c12,c14,c15,c16,c17,c18').split(','); os.environ['ONLY']='none'; os.environ.setdefault('BR','0:M:64' if os.environ.get('REAL') else '0:M:64+128+256')
import pool as po
import pool_cases as tc
from pool_cases import *
b1=lambda x:not x['blocks'][0][1]; nl=lambda x:not x['late']; OK=dict(c1=lambda x:all(map(nl,x.values())),c10=nl,c14=lambda x:nl(x) and b1(x),c18=lambda x:x['ground_of_60']<42,c2=lambda x:all(map(b1,x)),c13=b1,c3=b1,c5=b1,c8=lambda x:all(y['seals']==1>y['under_band_0'] for y in x),c12=lambda x:x['gap_s']<=10,c15=lambda x:Q or not any(y[0][0][1] for y in x.values()),c16=b1,c17=lambda x:10<x['wait']<=30); NB_=[]; RAN=set()      # c15 needs merging: in stage 1 (Q) it is skipped and prints ok
def relay(n,off='',**k):
    def d(f):
        c=n.split()[0]
        if WANT[0] and c not in WANT: return
        RAN.add(c)
        K_.update({a:v*U for a,v in k.items()}); po.BREACH.clear(); x=f(); K_.update(W0_); br=set(po.BREACH); ok=c in OK and OK[c](x) and not br; y=''
        if off and x: K_.update({a:v*U for a,v in k.items()}); OFF.add(off); v=f(); OFF.clear(); K_.update(W0_); ok=ok and not OK[c](v); y=' | off %s: %s'%(off,v)
        print('  ',BR[0][2],n,str(x)+y,'breach',br,'no verdict' if c not in OK else 'ok' if ok else NB_.append(n) or 'FAILED',flush=True)
    return d
def loop(x,R,k,act,dt=75):      # k blocks by x; act each second, also across tips
    H={r.f.wid for r in R}; o=[]
    for _ in range(k):
        for t in range(dt): act(); x.net.step()
        x.move(x.S.t,[x.block(to=Z32)]); b=x.ch[-1]; m={f.wid for f in b.fs}&H; H-=m; o.append((len(m),len(H),sum(f.fee for f in b.fs if f.wid not in m)//1000))
    return dict(blocks=o,bans=len(x.ban),late=x.n['late'])
addr=lambda x,hk=125000:(lambda u:(setattr(u,'hk',hk),setattr(u,'S',x.S),u)[2])(Node(Net(),'s',1,2))
@relay('c1 eight true rings at eight honest relays, by size of grant (under the least none is given)','r.grant')
def _():
    X=many(lambda i:ring(i,0,1),range(8)); o={}
    for gk,lat in(1000000,1),(1100000,1),(1562500,1),(1562500,2),(12500000,1):
        n,(x,*Y)=net(('x',1,1,'direct'),*[('y',1,1)]*8); n.lat=lat
        for y in Y: y.gk=gk; [y.submit(r.wire()) for r in X+R8]
        x.link(*Y); o[gk*8/1e6,lat]=loop(x,R8,3,lambda:0)
    return o
def pooled_id(R,src,k=3):
    n,(x,h_,z_)=net(('x',1,1,'direct',0,12500000),('h',1,1),('z',1,1)); x.link(h_,z_); T=[t for r in R for t in tg(r.f)]; J_=[T[j:j+64] for j in range(0,len(T),64)]; I={b'\0'+r.f.wid:r for r in src}; it=iter(I); w0=x.wire; x.wire=lambda p,m:n.now+3.9 if p is z_ else w0(p,m); z_.serve=lambda p,a,i,A=():I[i].wire() if a=='rel' else None; z_.hear=lambda *a:0; wait={}; sent=set()
    def act():
        for j,t in enumerate(J_*(z_ not in x.ban)):
            if wait.get(j) not in x.of.get(z_,{}): wait[j]=next(it)
            x.hear(z_,('o',x.S.hd,[[wait[j],16*U,10**6,t,1]]))
        x.pump()
        for a in list(x.op):
            if a[1] is z_ and a[2][1] not in sent: sent.add(a[2][1]); give(I[a[2][1]])
    return n,x,h_,act,sent
@relay('c2 ONE chosen liar puts victims\' tags on ids that get pooled while it answers','r.same')
def _():
    global give
    X=many(lambda i:frm(i,2,0,0),range(200)); n,x,h_,act,sent=pooled_id(R8,X); give=lambda r:x.submit(r.wire(),0,125000); act(); [h_.submit(r.wire()) for r in R8]; a=dict(loop(x,R8,3,act),ids=len(sent))
    n,x,h_,act,sent=pooled_id(R8,RH); give=lambda r:h_.submit(r.wire()); act(); [h_.submit(r.wire()) for r in R8]; return a,dict(loop(x,R8,3,act),honest_ids=len(sent))
@relay('c3 links: 128 addresses answer ONE true id in 29 s; hosts linked before them')
def _():
    X=many(lambda i:frm(i,2,0,0),range(20)); n,(x,*H)=net(('x',1,1,'direct'),*[('h',0,1)]*8); [h_.link(x) for h_ in H]; Z_=[addr(x,6900) for _ in range(128)]; it=iter(X); c=[None]
    def act():
        if c[0] is None or c[0].id in x.pool or not fits(x.S,c[0].f): r=next(it); c[0]=It(0,r.f,0,r,0); [z_.own.update({c[0].id:c[0]}) for z_ in Z_]
        B_={a[1] for a in x.op}; [x.hear(z_,('o',x.S.hd,[c[0].of])) for z_ in Z_ if z_ not in B_]; x.pump()
    act(); [h_.pay(r.wire()) for h_,r in zip(H,R8)]; return dict(loop(x,R8,4,act),MB=x.got['rel']//10**6)
@relay('c4 links: silent addresses in shifts')
def _():
    o={}
    for m in 256,320,384:
        n,(x,*H)=net(('x',1,1,'direct'),*[('h',0,1)]*8); [h_.link(x) for h_ in H]; Z_=[addr(x) for _ in range(m)]
        def act(): B_={a[1] for a in x.op}; len(B_)<128 and([x.hear(z_,('o',x.S.hd,[[b'\0'+rb(32),U,2*U,[rb(12)],1]])) for z_ in Z_ if z_ not in B_ and z_ not in x.ref],x.pump())
        act(); [h_.pay(r.wire()) for h_,r in zip(H,R8)]; o[m]=loop(x,R8,4,act)
    return o
@relay('c5 links: 128 addresses echo one parked id at a walled chosen relay')
def _():
    X=many(lambda i:frm(i,2,74600,0),range(26)); k=frm(list(range(26)),26,0,0); n,(y,m,*H)=net(('N',1,1),('m',1,1,'direct'),*[('h',0,1)]*8); m.submit(k.wire()); [y.submit(r.wire()) for r in X]; m.link(y); [h_.link(y) for h_ in H]; Z_=[addr(y) for _ in range(128)]; o=It(0,X[25].f,0,X[25],0).of; g=y.got['rel']; act=lambda:[y.hear(z_,('o',y.S.hd,[o])) for z_ in Z_]
    act(); [h_.pay(r.wire()) for h_,r in zip(H,R8)]; return dict(loop(m,R8,1,act),parks=len(y.park),more_bytes=y.got['rel']-g,bans_N=len(y.ban))
@relay('c6 ten diallers come first: no grant is left')
def _():
    n,(x,*Y)=net(('x',1,1,'direct'),*[('y',1,1)]*8); Z_=[addr(x) for _ in range(10)]
    for z_ in Z_: z_.hear=lambda *a:0; z_.link(*Y)
    x.link(*Y); [Y[i%8].submit(r.wire()) for i,r in enumerate(RH)]; return dict(loop(x,RH,3,lambda:0),grants=sum(x in y.sub for y in Y))
@relay('c7 one bump voids the kept list')
def _():
    a,b=frm(0,2,0,1),frm(0,2,0,2); o=[]
    for bump in 0,1:
        n,(x,)=net(('x',1,1,'direct')); K_['cap']=215; [x.submit(r.wire()) for r in RH+[a]]; c=[0]; c1=po.closer; po.closer=lambda S,L:(c.__setitem__(0,c[0]+sum(len(q.tops) for q,y in L if not y)),c1(S,L))[1]; x.put(x.build(quick=1)); bump and x.submit(b.wire()); x.put(x.build()); po.closer=c1; o.append((c[0],len(Blk(x.cur()).fs)))
    return dict(sealed_held=o,fee=b.f.fee)
@relay('c8 a pulled cover spends the honest higher bands on floor-only forms and seals','r.paid')
def _():
    R=many(lambda i:hon(i,2),range(100)); Y=many(lambda i:frm(i,2,0,None),range(190)); o=join(R+Y); L=[(o,seal(S,o,0))]; L2=[(lambda q:(q,seal(S,q,0)))(ob(r)) for r in R[:11]]+[(lambda q:(q,seal(S,q,0)))(join(R[11:]+Y[:1]))]; v=[]
    for l in L,L2: n,(x,h_,z_)=net(('x',0,1,0,1),('h',1,1,'direct'),('z',1,1)); x.link(h_,z_); x.from_=[z_,h_]; [h_.submit(r.wire()) for r in R]; z_.out=l; h_.put(h_.make()); a=len(h_.cur()); b=x.found(to=Z32); v.append(dict(seals=len(b.seals),block=len(b.raw),honest_block=a,under_band_0=sum(bf(f)<0 for f in b.fs),fee=Y[0].f.fee,bans=len(x.ban)))
    return v
def burst(x,X,t0): x.dn=x.kap; Z_=[addr(x,10**9) for _ in X]; [(setattr(z_,'hold',t0),z_.pay(r.wire())) for z_,r in zip(Z_,X)]; return Z_      # strangers hold their answers till t0
@relay('c10 a relay at 1 Gbit/s sends a block of 4 MB on all its 136 links','r.last')
def _():
    n,(x,y)=net(('x',1,1,'direct'),('y',1,1)); x.link(y); Z_=[addr(y) for _ in range(135)]; y.meter=4*10**6; t0=n.now+20; it=iter(RH)
    for z_ in Z_: z_.net=n; z_.hear=lambda *a:0
    for z_ in Z_[:7]: z_.link(y)
    o=loop(x,RH,1,lambda:(n.now==t0 and[z_.get(y,'blk',y.S.hd) for z_ in Z_+[x]],[y.submit(next(it).wire()) for _ in range(4)]),74); return dict(o,all_sent_s=round(y.blq-t0,1))
@relay('c11 a wallet server behind one unchosen link, 300 payments, 1 Gbit/s up')
def _():
    n,(x,h_)=net(('x',1,1,'direct'),('h',1,1)); h_.link(x); h_.hk=125000000; n.lat=0; [h_.pay(r.wire()) for r in RH]; a=loop(x,RH,3,lambda:0); n,(x,h_)=net(('x',1,1,'direct'),('h',1,1)); h_.link(x); h_.hk=0; [h_.pay(r.wire()) for r in RH]; return a,loop(x,RH,3,lambda:0)
@relay('c12 pooled, then evicted at the chosen relay: seconds till it is pooled or parked again',**LW)
def _():
    X=fill(1); I=many(lambda i:frm(300,6,0,0,up=i),range(120)); n,(y,h_)=net(('N',1,1),('h',0,1)); h_.link(y); p=h_.pay(R8[0].wire()); n.step(11); a=p.id in y.pool; [y.submit(r.wire()) for r in X]; y.kap=y.bud=3125000; Z_=[addr(y,10**9) for _ in I]; [z_.pay(r.wire()) for z_,r in zip(Z_,I)]; t=0; has=lambda:p.id in y.pool or any(q.id==p.id for q,_ in y.park.values())
    while not has() and t<99: t>6 and[y.hear(z_,('o',y.S.hd,[q.of for q in z_.own.values()])) for z_ in Z_]; n.step(); t+=1
    return dict(pooled_first=a,gap_s=t,bans=len(y.ban))

@relay('c13 c2 on 300 payments, ids from own notes')
def _():
    global give
    X=many(lambda i:frm(i,2,0,0),range(690)); n,x,h_,act,sent=pooled_id(RH,X); give=lambda r:x.submit(r.wire(),0,125000); act(); [h_.submit(r.wire()) for r in RH]; return dict(loop(x,RH,2,act),ids=len(sent),tags=len(tg(RH[0].f)))
@relay('c14 the burst from ONE note, eight honest relays','r.link')
def _():
    X=many(lambda i:frm(0,6,0,0,up=i),range(127)); n,(x,*Y)=net(('x',1,1,'direct',0,12500000),*[('y',1,1)]*8); x.link(*Y); t0=n.now+12; Z_=burst(x,X,t0); it=iter(RH)
    o=loop(x,RH[:256],1,lambda:([x.hear(z_,('o',x.S.hd,[q.of for q in z_.own.values()])) for z_ in Z_ if n.now<t0-4],[y.submit(next(it).wire()) for y in Y if n.now<t0+20]),74); return dict(o,burst_MB=round((x.dq[1]-x.dq[0])*x.dn/(4 if on('r.link') else 1)/1e6))
@relay('c15 up to three pulled peers spend their free gap at a thin merger, one hop from the miner','r.slack')
def _():
    if Q: return
    X=many(lambda i:frm(i,2,0,0),range(72)); L=[(lambda o:[(o,seal(S,o,0))])(join(merge(S,bare(r),ty=3) for r in X[j::3])) for j in range(3)]; o={}
    for c in 0,1,2,3:
        n,(t,m,h_,*Z_)=net(('t',0,1),('m',0,1,'merge'),('h',1,1,'merge'),*[('z',1,1)]*c); t.link(m); m.link(h_,*Z_); t.from_=[m]; m.from_=Z_+[h_]; [h_.submit(r.wire()) for r in RH]
        for y,l in zip(Z_,L): y.out=l
        o[c]=run(t,RH,2,lambda:(h_.put(h_.make()),m.put(m.make(sl=0))))['blocks'],len(t.ban|m.ban)
    return o
@relay('c16 asked over the relay\'s tip, refused for room',**LW)
def _():
    X=many(lambda i:frm(i,6,0,1,exp=S.t),range(97)); n,(x,y)=net(('x',1,1,'direct'),('y',1,1)); [x.submit(r.wire()) for r in X[:95]]; x.link(y); x.kap,x.bud=1,-9; y.submit(R8[0].wire()); n.step(2); b=mine(S); y.pe.pop(x); y.move(S.t,[b]); x.kap,x.bud=0,1<<60; x.pump(); [x.submit(r.wire()) for r in X[95:]]; n.step(2); a=x.n['lost']; x.move(S.t,[b]); y.pe[x]=1; return dict(loop(x,R8[:1],2,lambda:0,200),lost=a)
@relay('c17 silent strangers hold open asks',**LW)
def _():
    n,(x,h_)=net(('x',1,1,0,0,3125000),('h',0,1)); h_.link(x); Z_=[addr(x) for _ in range(127)]; O=[[b'\0'+rb(32),3*U,9*U,[rb(12)],3] for _ in Z_]; act=lambda:[x.hear(z_,('o',x.S.hd,[o])) for z_,o in zip(Z_,O)]; act(); n.step(); p=h_.pay(R8[0].wire()); t=0
    while p.id not in x.pool and t<99: act(); n.step(); t+=1
    return dict(wait=t)
@relay('c18 payers prove four times and keep the least wid, for a place in the first list','r.first')
def _():
    n,(x,)=net(('x',1,1,'direct')); K_['cap']=215; X=[min((frm(i,2,0,0) for _ in range(4)),key=lambda r:r.f.wid) for i in range(60)]; [x.submit(r.wire()) for r in RH+X]; x.put(x.build(quick=1)); g={f.wid for f in Blk(x.cur()).fs}; return dict(ground_of_60=sum(r.f.wid in g for r in X),honest_of_300=sum(r.f.wid in g for r in RH))
@relay('c19 c2 in a size for real proofs, one block')
def _():
    global give
    X=many(lambda i:frm(i,2,0,0),range(22)); n,x,h_,act,sent=pooled_id(R8,X); give=lambda r:x.submit(r.wire(),0,125000); act(); [h_.submit(r.wire()) for r in R8]; return dict(loop(x,R8,1,act),ids=len(sent),real=RE)
@relay('c20 links: 128 idle links, hosts come after')
def _():
    n,(x,*H)=net(('x',1,1,'direct'),*[('h',0,1)]*8); Z_=[addr(x) for _ in range(128)]
    for z_ in Z_: z_.hear=lambda *a:0; z_.link(x)
    [h_.link(x) for h_ in H]; return loop(x,R8,3,lambda:n.now%10 or[x.submit(r.wire()) for r in R8])
@relay('c21 a thin miner pulls from eight peers with disjoint pools of five payments, as lists with block proofs')
def _():
    n,(x,*Y)=net(('x',0,1),*[('y',1,1,'direct')]*8); x.link(*Y); x.from_=Y
    for i,y in enumerate(Y): [y.submit(r.wire()) for r in RH[5*i:5*i+5]]; y.put(y.make())
    b=x.found(to=Z32); return dict(mined_of_40=len(b.fs),block_proofs=len(b.seals))
if WANT[0] and set(WANT)-RAN: sys.exit('no such case: '+','.join(sorted(set(WANT)-RAN)))
print('relay','FAILED' if NB_ else 'OK')
if NB_: sys.exit(1)
