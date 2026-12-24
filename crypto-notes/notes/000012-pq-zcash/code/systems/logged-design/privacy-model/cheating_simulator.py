# F alone under a cheating Sim: two users, equal leak, other closed data; random readings and reports; ends of the run and credits of payable addresses must agree
# python3 cheating_simulator.py N [tests of F to leave out]
import sys,random,collections,terms,ideal
from public import *
ideal.VAR|=set(sys.argv[2:])
def one(sd):
    r=random.Random(sd);terms.reset();C('zero');cf=[(1,[j],1,(0,0,0,0)) for j in range(3)];mk={('A',j,u):dict(bl=0,nk=0,sa=j==2) for j in range(3) for u in range(J)};mk.update({('K',j,0,i):0 for j in range(3) for i in(0,1)})
    W=[ideal.Ideal(cf,mk) for _ in(0,1)];PL=[];ct=collections.Counter()
    for F in W: F.Show(2,1);F.hd['h','r']=('H',2,0)
    for p in range(4):
        k=('P',p);op=r.random()<.5;n=r.choice((3,4,5));t=r.choice((1,2));rm=[r.random()<.3 for _ in range(n)];vs=[r.choice((0,0,3)) for _ in range(n)];PL.append((k,n,rm));sh=r.randrange(3)
        for w,F in enumerate(W):
            v=lambda q:vs[q] if op or rm[q] else r.choice((0,2,5));Ou=[(('A',2,1),vs[q],C(w)) if rm[q] else None if not v(q) and not vs[q] and r.random()<.5 else(('A',r.randrange(2),r.randrange(J)),v(q),C(w)) for q in range(1,n)]
            real=op or sh or r.random()<.5      # an unshared closed input or a dummy: one symbol either way
            F.P[k]=dict(j=0,t=t if op else 1+w,I=dict(w=5 if op or rm[0] else 5+w,cap=3,lm=9,par=0),ins=[('in',sh if sh else k) if real else None],O=Ou,open=op);F.inL.add(k);F.sym(*k);F.rp[k]={0,1} if p%2 or not op else{0};[F.sym('R',k,q) for q in range(n)]
    tips=[0]
    for b in range(1,25):
        par=r.choice(tips);k,n,rm=r.choice(PL);kind=r.choice('abcc');fee=r.choice((1,2));f=dict(n=n,fee=fee,l=0);own=['p%d.%d.%d'%(k[1],q,fee*(not q)) for q in range(n)];cs=own if kind!='c' else[r.choice(('c%d'%r.randrange(30),own[q])) for q in range(n)]
        F=W[0];rd=dict(k=kind,y=F.S[k],cr={});mi=[('m%d'%r.randrange(3),0,('h','r',4,'a%d'%r.randrange(3),0),None)]*(r.random()<.2)
        for q in range(1,n):
            k2,n2,rm2=r.choice(PL);q2=r.randrange(n2)
            if r.random()<.2: rd['cr'][q]=(F.S['D',('A',2,1)],('Y',F.S['R',k2,q2]) if rm2[q2] else('S','r%d'%r.randrange(2)),r.choice((0,3)),r.choice((('S','a0'),('Y',F.S[k2],q//2))),C(9))
        o=[]
        for F in W:
            c=Ch(F.ch[par]);c.lv+=mi+[(y,0,f,q) for q,y in enumerate(cs)];ideal.post=lambda *a:c;F.sim.Read=lambda *a:[rd];sv=dict(F.first)
            try: F.Post(b,par,[],[]);o.append([x[:3] for x in F.Scan(2,b)])
            except ideal.Refuse as e: o.append('end');F.first=sv;ct[str(e)]+=1
        if o[0]!=o[1]: return 1,ct
        if o[0]!='end': tips.append(b)
    return 0,ct
R=[one(i) for i in range(int(sys.argv[1]))];print(sys.argv[2:],sum(x[0] for x in R),'of',len(R),dict(sum((x[1] for x in R),collections.Counter())))
