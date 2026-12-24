# random honest and hostile-schedule runs on bytes: clones, rollbacks, restores, drops, forks, bumps, epoch edges.  schedules.py LEDGER BETA BLIND RUNS [control]
import random,sys,collections
from negatives import *
T=collections.Counter(); pads={}; F0=d.pad
def lp(y,u,k,a):
    if u!=18 and any(y) and LOG[0]: pads.setdefault((u,k,a),set()).add(bytes(y))
    return F0(y,u,k,a)
LOG=[0]; d.pad=lp
def one(seed,ledger,beta,blind):
    r=random.Random(seed); setup(ledger=ledger,lgL=7,lgE=6,lag=15,beta=beta); SIG.clear(); A=[Acct(b'w%d'%i+B(seed,4)) for i in range(3)]; C=Chain(); hs=[[Host(a)] for a in A]; ad=[(i,A[i].addr(r.getrandbits(56))[0]) for i in range(3) for _ in range(2)]
    o=[pubout(a,k,10**7,B(seed,4)) for a in A for k in range(4)]; C.add(outs=o,mints=[H(1,Z)]); run(C,19); waiting=[]; lines={}; seen={}; old=[]
    for t in range(260):
        x=r.random(); i=r.randrange(3)
        if x<.30:
            h=r.choice(hs[i]) if blind else hs[i][0]; R=h.rec(C,max((len(C.bl)-3)//8*8,C.base())); cs=[c for c,y in R.coins.items() if c not in R.spent and y[0]<C.base()]
            to=[(s,r.randrange(40000,90000),b'%d'%t) for j,s in r.sample(ad,r.choice([0,1,1,1,2,3]))]; pu=r.choice(cs) if cs and r.random()<.5 else None; LOG[0]=1; p=h.send(C,[] if pu else to,B(r.getrandbits(64),8),pub=pu,R=R); LOG[0]=0
            if isinstance(p,str): T[p]+=1; continue
            q=press(p); assert isinstance(q,dict),q; assert q['memo']==p.head['memo']; T['press']+=1; T['redraw']+=p.redraw; lines[q['txid']]=(i,q,p); h.lost=False
            for y in p.pays:   # L_D's type, from the script alone
                T['TYPE']+=('s' in y)==any(lines[z.txid()][0]==i and lines[z.txid()][2].ins and p.expiry<=g+128 and y['fp'] in [l[0] for l in lines[z.txid()][1]['lines']] for g in range(p.b) for z in C.bl[g]['bodies'])
            y=form(p,al(p))[0]
            for k in range(len(y.A)):
                c=cut(View(y,k)); T['fat' if c[1] else 'thin or none']+=1
                for nm,v in(('u' if c[1] else 'n',c[3][:5]),('o',c[4][:5]),('d',c[5][:5])):
                    if v and (nm,v) in seen: T['REPEAT released '+nm+(' SAME payer' if i in seen[nm,v] else ' two payers')]+=1
                    seen.setdefault((nm,v),set()).add(i)
            if r.random()<.8: waiting.append(p)
        elif x<.36 and blind: hs[i].append(r.choice([r.choice(hs[i]).copy(),Host(A[i])])); T['copy']+=1
        elif x<.36: C.add()
        elif x<.385: old.append(C); C=C.fork(max(20,len(C.bl)-r.choice([1,3,9,17,30]))); C.add(mints=[H(1,N(t))]); T['fork']+=1
        elif x<.41 and old: C=old.pop()
        else:
            f=[form(p,r.choice([al(p),len(C.bl),max(len(C.bl)-r.randrange(30),0)]),r.choice([10000,20000,40000])) for p in waiting if r.random()<.4]; C.add(f,mints=[H(1,N(t,1))]*(r.random()<.7))
    for D in old[-2:]+[C]:
        Rs=[Rec(a).scan(D,0,len(D.bl)) for a in A]; fp={F(14,s[1:33],hrof(s)):j for j,s in ad}; ch=collections.defaultdict(list); bal=[4*10**7]*3
        for h,b in enumerate(D.bl):
            for y in b['bodies']:
                i,q,p=lines[y.txid()]; T['mined']+=1; bal[i]-=y.fee
                if y.cmchg not in Rs[i].notes: T['LOST FEE NOTE']+=1
                for f,v,tx in q['lines']:
                    bal[i]-=v; bal[fp[f]]+=v
                    if not any(n['h']==h and (n['v'],n['text'])==(v,tx) for n in Rs[fp[f]].notes.values()): T['STRAND']+=1
                for k in range(len(y.A)): c=cut(View(y,k)); ch['u' if c[1] else 'n',c[3][:5],i].append((h,p)); ch['o',c[4][:5],i].append((h,p)); T['mined fat']+=c[1]
        for (nm,_,i),k in ch.items():
            if len(k)>1: T['REPEAT mined same payer '+nm+(' ORDERED' if k[0][0]<k[1][1].b else ' concurrent'+(', a coin only' if not(k[0][1].ins and k[1][1].ins) else ''))]+=1
        for i,R in enumerate(Rs): T['BALANCE']+=bal[i]!=sum(n['v'] for c,n in R.notes.items() if c not in R.spent)+sum(y[1] for c,y in R.coins.items() if c not in R.spent)
ledger,beta,blind,n=map(int,sys.argv[1:5]); T['STRAND']+=0; T['LOST FEE NOTE']+=0
if len(sys.argv)>5:   # control: the base is not bound (class 0, or rho on X = 0), the device's test off
    p0,q0=d.plan,press; d.plan=lambda *a,**k:p0(*a,**k,edit=hk(x=0) if ledger==2 else hk(X2=Z)); press=lambda p:q0(p,['CLS','RHO']); print('CONTROL',end=' ')
for s in range(n): one(s+1000*ledger,ledger,beta,blind)
T['PAD REUSED']=sum(len(v)>1 for v in pads.values()); T['pads']=len(pads); print('ledger',ledger,'beta',beta,'blind',blind,'runs',n,dict(sorted((k,v) for k,v in T.items() if v or k.isupper())))
