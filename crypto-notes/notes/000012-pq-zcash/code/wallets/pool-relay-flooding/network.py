# network.py [case..] : multi-party runs on pool.py. env SEED, RATE (payments a minute), NB (blocks), REAL, K.
import os,subprocess,sys; sys.path.insert(1,os.path.dirname(os.path.abspath(__file__))+'/../../systems/logged-design/chain')
CASES='base few half doom stop direct lists self reorg withheld junk flood shards views branch'.split()
if not set(sys.argv[1:])<=set(CASES): sys.exit('cases: '+' '.join(CASES))
if len(sys.argv)!=2:
    bad=0
    for c in sys.argv[1:] or CASES: bad+=subprocess.call([sys.executable,sys.argv[0],c])!=0
    print('cases',len(sys.argv[1:] or CASES),'failed',bad); sys.exit(bad)
case=sys.argv[1]; K=os.environ.get('K','64')
for k,v in dict(STRICT=1,LIFE=0,E=32,LAG=2,LA=16,DL=6,BACK=3,LF=16,THR=3,BR='0:Q:%s,%d:M:%s'%(K,24,K) if case=='branch' else '0:%s:%s'%('Q' if case=='lists' else os.environ.get('PF','M'),K)).items(): os.environ.setdefault(k,str(v))
from pool import *
import random
rn=random.Random(ev('SEED',1)); RATE,NB=ev('RATE',40),ev('NB',14); K_.update(W=U*dict(flood=12,views=20).get(case,256),ws=U*dict(flood=4).get(case,18),lane=18*U); LW=16*U; net=Net(); C_=collections.Counter(); fr=lambda:rn.randbytes(32)
RATE=RATE*dict(reorg=3,branch=5).get(case,10)//10 if pf.REAL else RATE
F1,F2,M1,T1,M2,A,B,Cn=[Node(net,*x) for x in(('F1',1,1),('F2',1,1),('M1',1,0,'merge'),('T1',0),('M2',0,0,'merge'),('A',1,0,'merge'),('B',0,0,0,1),('C',0))]      # wallets sit on F1, F2; M2, C never take a body
pair=lambda a,*o:(a.link(*o),[x.link(a) for x in o]); pair(F1,F2,M1,A,T1); pair(F2,M1,B); pair(M1,T1,M2); pair(T1,M2,B,Cn); pair(M2,Cn); pair(A,T1); B.from_=[M1,M2,F2]; Cn.from_=[M1,M2]; M2.from_=[M1]; share={A:1,B:1,Cn:1}; mergers=[[M1,30,0],[M2,30,15]]
class Wal:
    def __init__(s,i,nd): s.d=Device(G('seed',i)); s.h=Host(s.d,4); s.nd=nd; s.ad=[s.d.addr(4,u) for u in range(4)]; s.pe=[]; s.use=set(); s.av=0,[]
    def notes(s,k):
        S=s.nd.S
        if s.av[0]!=S.hd: s.av=S.hd,s.h.notes(S,max(S.t-BACK,T0))
        o=[x for x in s.av[1] if x['c'] not in s.use and x['v']>10**6][:k]; s.use.update(x['c'] for x in o); return o
    def plan(s,ins,n=2,**k): C_['press']+=1; return s.h.ask(s.h.plan(s.nd.S,[(rn.choice(rn.choice(Ws).ad),rn.randrange(1,999),b'x') for _ in range(n-1)],fr(),ins=ins,n=n,cap=40,**k))
    def job(s,p,fee=None): x=fr(); return lambda:s.h.release(p,s.h.prove(p,s.nd.S,x,fee=fee),s.nd.S).wire()
Ws=[Wal(i,(F1,F2)[i&1]) for i in range(4)]; go=lambda js:pmap(lambda j:j(),js,None if pf.REAL else 1)
def pay(k,how='r',ws=None,up=lambda:rn.choice([0,0,0,0,1,2]),n=None):
    J_=[]
    for _ in range(k):
        w=rn.choice(ws or Ws); m=n or rn.choice([2]*12+[3,4,6]); i=w.notes(rn.choice([1,m]))
        if i: p=w.plan(i,m); J_.append((w,dict(p=p,ins=i,t0=net.now,how=how,up=up())))
    send(J_); return J_
def send(J_):
    fl=lambda w,e:(lambda f:ask(max(LW*(e['how']=='s'),size(f.n,f.R,f.br,pb(max(w.nd.S.t-BACK,T0)))+128*f.C,U*f.C),e['up']))(e['p'].f)      # up: the band
    for(w,e),r in zip(J_,go([w.job(e['p'],fl(w,e)) for w,e in J_])):
        e['raw']=r; e['f']=rrel(r).f; C_['proofs']+=1; C_['up']+=len(r); e in w.pe or w.pe.append(e)
        if e['how']=='s': o=bare(rrel(r)); o=o if o.P.Q else merge(w.nd.S,o,ty=2+(len(o.tops)<2)); e['raw']=swire(o,seal(w.nd.S,o,0)); C_['up']+=len(e['raw'])-len(r); C_['self']=len(e['raw'])
        if e['how']!='n': post(w.nd,e)
def post(n,e): n.submit(e['raw'],e['how']=='s'); net.run(); return e['f'].wid in n.live
def tend():      # held releases are re-sent, re-proved with no press, or planned anew
    J_=[]
    for w in Ws:
        S=w.nd.S; mined={f.m:b.t for b in w.nd.ch[-LA-DL-9:] for f in b.fs}; lv={x['c'] for x in w.h.notes(S)}; deep={x['c'] for x in w.h.notes(S,S.t-BACK,0)}
        for e in list(w.pe):
            t=mined.get(e['f'].m); e['at']=t is not None and e.get('at') or t is not None and net.now
            if t is not None or not all(x['c'] in lv for x in e['ins']):
                e['gone']=e.get('gone') or S.t
                if e['gone']+DL<S.t: w.pe.remove(e); C_['mined' if t else 'void']+=1; C_['wait']+=t and e['at']-e['t0'] or 0
                continue
            e['gone']=0
            if e['how']=='n' or e['f'].wid in w.nd.live or any(x in w.nd.tg for x in tg(e['f'])) or not all(x['c'] in deep for x in e['ins']): continue
            if fits(S,e['f']) and all(c.derive() for c in contents(S,e['f'])): C_['resent']+=post(w.nd,e); continue
            if e['p'].f.br!=brat(S.t)[1] or S.t-BACK>e['p'].q['lm']: e['p']=w.plan(e['ins'],e['p'].f.n); C_['replanned']+=1
            else: C_['reproved, no press']+=1
            J_.append((w,e))
    send(J_)
def blk(m=None,**k):
    m=m or rn.choices(list(share),list(share.values()))[0]; b=m.found(to=G('to',m.name),**k); C_['by '+m.name]+=len(b.fs); tend(); return b
Node.least=4
def work(m): m.put(m.make(sl=isQ(m.S.t)))      # stage 1: a closer that serves sealed lists
def run(nb,rate_,act=lambda:0,keep=lambda:{}):
    while nb>0:
        net.step(5); pay(sum(rn.random()<rate_/12/40 for _ in range(40))); act()
        for m in mergers:
            if net.now>=m[2]: work(m[0]); m[2]=net.now+m[1]
        if rn.random()<1/15: blk(**keep()); nb-=1
def drain(n=40):
    while n and any(w.pe for w in Ws): run(1,0); n-=1
    assert not any(w.pe for w in Ws),('unmined',[len(w.pe) for w in Ws])
def ck(s,ok): C_['checks']+=1; print('  ',s,'ok' if ok else 'FAILED'); assert ok
per=400; nm=ev('NM',RATE*NB*3)
for j in range(0,nm,per): A.found(mint=[Ws[i%4].d.addr(4,le(i,12))+(10**8,) for i in range(j,j+per)])
for _ in range(MD+BACK): A.found()
one=lambda:0; live=lambda:[(w,e) for w in Ws for e in w.pe if e['f'].wid in w.nd.live]; flip=lambda b,i:b[:i]+bytes([b[i]^4])+b[i+1:]
def hostile(to,lie): x=Node(net,'X',1); [x.move(x.S.t,[b.raw]) for b in F1.ch]; x.lie=lie; pair(x,*to); return x
def private(x,k): J_=pay(k,'n',up=one,n=2); [x.submit(e['raw']) for w,e in J_]; net.q.clear(); return J_,merge(x.S,join(rrel(e['raw']) for w,e in J_))      # forms that only x holds
def free(J_):
    for w,e in J_: e['how']='r'
dead=lambda b:sum(type(y) is tuple and y[0]=='D' for l in b.Ls for x in l if type(x) is Nd for n in x.nodes() for y in n.s)
if case in('base','lists'): run(NB,RATE); drain(); pay(12); work(M1); work(M2); Cn.from_=[M2]; ck('a thin miner behind a thin node mines all',len(blk(Cn).fs)==12)
if case=='few': mergers=[]; A.mode='few'; share={A:1}; run(NB,RATE); ck('one tree a block, no dead slot',all(len(b.Ls)==1 and len(b.Ls[0])<=FEW and not dead(b) for b in A.ch if b.fs))
if case=='half':      # 30% of blocks take a random half
    run(NB,RATE,keep=lambda:dict(keep=lambda f,k=fr():G('k',k,f.m)[0]&1) if rn.random()<.3 else {}); drain(); mergers=[]; pay(40,up=one); work(M1); x=hostile([],None); J_,o=private(x,24); x.out=[(o,None)]; M2.from_=[M1,x]; M2.make(sl=0); M2.from_=[]; free(J_); tend()
    blk(A,keep=lambda f:f.m[0]&1); work(M2); Cn.from_=[M2]; Cn.pul.clear(); n=len(A.pool); b=blk(Cn); ck('thin re-merge after a rival half: %d forms, one top, %d dead slots'%(n,dead(b)),len(b.fs)==n>9 and len(b.Ls[0])==1)
if case=='doom':
    def act():
        for w,e in live():
            if rn.random()<.01 and e['up']<3:
                k=rn.choice(['bump','low','respend']); p=w.plan(e['ins'],e['f'].n) if k=='respend' else e['p']; f=e['f']; r=w.h.release(p,w.h.prove(p,w.nd.S,fr(),l=f.l,fee=ask(wf(f),e['up']+1)-(k=='low'))).wire(); ok=rn.choice([F1,F2]).submit(r); net.run(); C_[k]+=1; assert ok==(k!='low'),k
                if ok: e.update(p=p,raw=r,f=rrel(r).f,up=e['up']+1)
    run(NB,RATE,act); drain(); run(max(0,LA-NB-DL),0)
    for k,d in('r.band',0),('r.tip r.offer',1): (w,e),=pay(1,'rn'[d],up=one,n=2); r=w.job(e['p'],e['f'].fee-d)(); a=w.nd.submit(r); OFF.update(k.split()); ck(k+' refuses; taken once off',not a and w.nd.submit(r)); net.run(); blk(A); OFF.clear(); e['how']='r'
    (w,e),=pay(1,'n',up=one,n=2); l=w.nd.S.t-LA+1; r=w.h.release(e['p'],w.h.prove(e['p'],w.nd.S,fr(),l=l,fee=ask(size(2,1,1,pb(l))+128,0))); w.nd.submit(r.wire()); net.run(); ck('a form in its last block is relayed, then dropped',r.f.wid in A.live and not blk(A,keep=lambda f:0).fs and not A.pool); e['how']='r'
    if not pf.REAL: (w,e),=pay(1,up=one,n=34); ck('17 groups are not gossiped; by hand they are mined',not A.pool and A.give(e['raw']) and len(blk(A).fs)==1)
if case=='stop': mergers=[]; share={B:1,Cn:1}; pay0=pay; pay=lambda k:pay0(k,n=rn.choice([2,2,3,4])); pay(6); run(NB,RATE/8); drain(); ck('lane alone closes',C_['by C']==0<B.n['lane'])
if case=='direct': mergers=[]; A.mode='direct'; share={A:1,Cn:2}; run(NB,RATE/2); ck('no node made',not any(type(x) is Nd for b in A.ch if b.fs for l in b.Ls for x in l))
if case=='self': mergers=[]; share={Cn:1}; pay(2,'s',up=one,n=2); ck('a lone seal on two groups is relayed',pay(1,'s',up=one,n=4)[0][1]['f'].wid in Cn.live); run(NB,0,lambda:rn.random()<.1 and pay(1,'s',up=one,n=2)); LW=0; (w,e),=pay(1,'s',up=one,n=2); a=post(w.nd,e); OFF.update(['r.tip','r.offer']); ck('an unpaid lone seal is not relayed; taken once off',not a and post(w.nd,e)); blk(Cn); OFF.clear(); ck('a thin miner took self-closed forms',C_['by C']>3 and not Cn.got['cov'])
if case=='reorg':
    for d in range(1,DL+2):
        run(1,RATE); net.cut={'F1','A'}; a,b=(A,B) if d&1 else(B,A)
        for m in[a,b]*d+[b]: share={m:1}; run(1,RATE/3*(d<=DL))
        net.cut=None; [n.again() for n in net.N]; net.run(); share={A:1,B:1,Cn:1}
        if d>DL: ck('depth %d refused'%d,a.S.hd!=b.S.hd and a.n['no depth']+F1.n['no depth']>0); break
        ck('reorg of depth %d: %d forms back'%(d,F1.n['back']+F2.n['back']),len({n.S.hd for n in net.N})==1 and a.n['reorg %d'%d]); tend()
        if d==DL: drain()
if case=='withheld':
    for j in 0,1,2: x=hostile([],lambda k,b:(lambda v:enc(v[:j]+[v[j][1:]]+v[j+1:]))(dec(b)[0]) if k=='cov' else b); J_,o=private(x,8) if j<1 else(J_,o); x.out=[(o,None)]; Cn.from_=[x]; ck('a withheld %s bans, nothing is taken'%('form','head','top')[j],not Blk(Cn.block()).fs and x in Cn.ban)
    x=hostile([],None); x.out=[(o,None)]; Cn.from_=[x]; ck('served whole, it is mined with no body out',len(blk(Cn).fs)==8); x=hostile([F2],lambda k,b:None if k=='rel' else b); J_,o=private(x,3); x.tick(); net.run(); a=x in F2.ref; net.step(DUE[1]); ck('a withheld release holds its tags 4 s, then its peer is muted',not a and x in F2.ref and not F2.ban and not F2.pool)
    B.from_=[x,F2]; L_=pay(2,up=one,n=2); net.step(60); ck('the lane mutes who lists and does not serve; the other share is served',len(blk(B).fs)==2 and B.n['late']==1); free(J_); tend(); Cn.from_=[M1]; run(3,RATE)
if case=='junk':
    for k,j,i in('cov',2,-3),('cov',1,40),('cov',0,30),('have',2,-40),('have',2,70),('have',1,20),('',0,0):
        x=hostile([],lambda a,b:(lambda v:enc(v[:j]+[flip(v[j],i) if type(v[j]) is bytes else[flip(y,i) for y in v[j][:1]]+v[j][1:]]+v[j+1:]))(dec(b)[0]) if a==k else b); J_,o=private(x,16) if i==-3 else(J_,o); x.out=[(o,None)]; Cn.from_=[x]; n=len(Blk(Cn.block()).fs); ck('junk %s %d %d: taken %d, ban %d'%(k,j,i,n,x in Cn.ban),(n,x in Cn.ban|Cn.ref)==((0,1) if k else(16,0)))
    free(J_); tend(); blk(A); x=hostile([],None); J_,o=private(x,16); R=[rrel(e['raw']) for w,e in J_]; p=J_[0][1]['p']; st,ab=lib(1).approve(fr(),fr(),p.k[0],p.f.m,0); R[0]=Rel(R[0].f.but(aps=[st]),R[0].b,[ab]); ck("a stranger's approval is refused bare, and poisons nothing",not F1.submit(R[0].wire()) and F1.submit(J_[0][1]['raw']))
    try: y=merge(x.S,join(R),any_=1); y.x[R[0].f.wid,0]=o.x[J_[0][1]['f'].wid,0]; x.out=[(y,None)]; Cn.from_=[x]; ck('and inside an object',not Blk(Cn.block()).fs and x in Cn.ban)
    except Bad: print('   (the node prover refuses false children)')
    r=R[1]; ck('a spoilt body poisons nothing',not F2.submit(Rel(r.f,[flip(r.b[0],99)],r.ab).wire()) and F2.submit(r.wire())); x=hostile([],None); x.out=[(merge(x.S,join(R[1:]),batch=1),None)]; Cn.from_=[x]; ck('solo roots are pulled',len(blk(Cn).fs)==15); free(J_); tend(); Cn.from_=[M1]; run(3,RATE)
if case=='flood': pay(60,up=one,n=2); pay(40,up=lambda:1,n=2); e=next(e for w in Ws for e in w.pe if e['f'].wid not in F1.live); ck('six blocks of weight; the evicted wait for room',F1.n['trim']>0 and len(F1.pool)<=72 and not F1.submit(e['raw'])); drain(80)
if case=='shards':      # thin closers unite what several mergers hold; two cuts of one node take two blocks
    X=[hostile([],None) for _ in range(3)]; O=[private(x,8)[1] for x in X]; [setattr(x,'out',[(o,None)]) for x,o in zip(X,O)]; Cn.from_=X; b=blk(Cn); ck('three shards, one seal',len(b.fs)==24 and len(b.seals)==1 and len(b.Ls[0])==3)
    X=[hostile([F1],None) for _ in range(2)]; J_,o=private(X[0],16); [X[0].leave(y) for y in list(X[0].pool.values())]; w=list(o.fs); X[0].out,X[1].out=[[(only(o,set(w[j::2])),None)] for j in(0,1)]; Cn.from_=X; ck('two cuts of one tree: 8, then 8',[len(blk(Cn).fs) for _ in X]==[8,8])
if case=='views':      # what a block shows of a pool; rule on, then off
    mergers=[]; A.mode='few'; share={A:1}
    for off in 0,1:
        K_['W']*=9; J_=pay(8,'s',up=one,n=2); OFF.update(['r.slo']*off); w=[f.wid for f in Blk(A.block()).fs]; OFF.clear(); ck('lone seals by wid, rule %s'%('on','off')[off],len(w)==8 and(w==sorted(w))!=off); drain(); K_['W']//=9
        pay(40,up=one,n=2); OFF.update(['r.coin']*off); w=[f.wid for f in Blk(A.block()).fs]; OFF.clear(); ck('backlog is no wid prefix, rule %s'%('on','off')[off],w==sorted(w) and 9<len(w)<40 and(w==sorted(A.live)[:len(w)])==off); drain()
if case=='branch':
    share={A:1}; t=BR[1][0]; run(t-A.S.t-2,RATE/4); blk(A); J_=pay(20,up=one); old=[e['raw'] for w,e in J_]; n=len(F1.pool); b=A.found(keep=lambda f:f.m[0]&1); ck('the last block admits %d, mines %d; pools die at t0'%(n,len(b.fs)),n>=20 and b.fs and not any(x.pool for x in net.N) and not any(map(F1.submit,old))); tend(); work(M1); share={A:1,B:1,Cn:1}; run(NB//2,RATE); ck('new plans, merged',C_['replanned']==n-len(b.fs) and M1.n['merged']>0)
if case!='reorg': drain(); hon=[n for n in net.N if n.name!='X']; assert len({(n.S.hd,n.S.pool,n.S.anchor(n.S.t)) for n in hon})==1
assert not any(x in n.ban for n in net.N[:8] for x in net.N[:8]) and not any(n.n['halved'] for n in net.N); S=F1.S; assert sum(Host(w.d,4).bal(S) for w in Ws)==S.pool and not any(n.ln or any(not x.k for x in n.pool.values()) for n in(M2,Cn,T1))
fs=[f for b in F1.ch for f in b.fs]; n=max(len(fs),1); col=[sum(len(b.col[i]) for b in F1.ch if b.fs) for i in range(11)]; r=lambda x:round(x/n)
print(case,'OK blocks %d, forms %d, groups %d, wait %d s; kept a form: bare form %d, stubs %d, log %d, seals %d, parts %d; up %d;'%(len(F1.ch),len(fs),grp(fs),C_.pop('wait',0)/max(C_['mined'],1),r(sum(col[1:5])+col[7]),r(col[8]),r(col[9]),r(col[10]),r(col[5]+col[6]),r(C_.pop('up',0))),dict(C_))
for x in net.N[:8]: print('    ',x.name,'B in a form',{k:r(v) for k,v in x.got.items() if v},{k:v for k,v in x.n.items() if v})
