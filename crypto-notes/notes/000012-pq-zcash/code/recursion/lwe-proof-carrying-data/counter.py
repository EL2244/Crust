# Toy of the hidden counter with ideal cells and a mechanical key-order check.
# Key names, in the notation of Section 7: 'al' is the wheel key K_j^0, 'Y' is K_j^1, 'X' is K_{j,a}^2,
# 'th' is K_{j,a}^3 and 'top' is K_top^3, where a is an arc. The count n of Section 7 is called b here.
# Output columns:
#   n: cases tried, of which badII are Bad in System 2 and wraps are wraps (wraps also counts cases with u=0).
#   lemma, lat: failures of Lemma A6 (the parse and the count; Lat' gives Lat).
#   DI, DII: failures of the descent condition (D) in Systems 1 and 2.
#   Controls, which count failures of (D) under an altered definition:
#     c_nowr (System 1 ignores wr), c_nomax (the height may be 0), c_latold (Lat is Cur or Old),
#     c_topalways, c_topnever (the top bit of System 2's height is always or never set).
#   Two variants that are not controls, and do not fail:
#     c_latle writes n<=u for n<u in Lat, which is the same test, since n=u already gives Cur;
#     c_u0 tries u=0, which Lemma A6 leaves out.
import itertools, random
from multiprocessing import Pool
def rk(t,L): return L+1 if t==0 else (t&-t).bit_length()
def minus(t): return t&(t-1)
def adm(s,t,L):
    hi=(s>>(rk(t,L)-1))<<(rk(t,L)-1)
    return hi & ~minus(t)==0
# arcs reachable by a move
def trans(q):
    S=set();F=set()
    for p in range(q):
        for e in range(-q//8,q//8+1):
            n=p+3*q//8+e; S.add((4*p//q,4*(n%q)//q,n>=q))
    for e in range(-q//8,q//8+1): F.add(4*((q//8+e)%q)//q)
    return S,F
def key(lam,name,j=0,a=0):
    if name=='al': return 1+5*j
    if name=='Y': return 2+5*j
    if name=='X': return 2+5*j+a
    if name=='th': return 1+5*lam+3*j+(a-1)
    if name=='top': return 1+8*lam
class Order(Exception): pass
class Wrong(Exception): pass
def dec(k,c,cur):
    if not k<cur: raise Order((k,cur))
    if c[0]!=k: raise Wrong((k,c[0]))
    return c[1]
def level(lam,St,j,cur,want_next=True,want_reg=False):
    a=dec(key(lam,'al',j),St[0],cur)
    if not (want_next or want_reg): return a,None,None,None
    on,R,body=dec(key(lam,'Y',j),St[1],cur)
    if on==1 and a>=1:
        nx=dec(key(lam,'X',j,a),body,cur) if want_next else None
        rg=dec(key(lam,'th',j,a),R,cur) if want_reg else None
        return a,1,nx,rg
    return a,0,body,None
def down(lam,sig,j,cur):
    St=sig
    for i in range(j): St=level(lam,St,i,cur)[2]
    return St
def parse(lam,sig,cur,regs_upto):
    St=sig;A=[];ON=[];RG=[];SS=[sig]
    for j in range(lam):
        a,on,nx,rg=level(lam,St,j,cur,True,j<regs_upto)
        A.append(a);ON.append(on);RG.append(rg);St=nx;SS.append(St)
    b=sum((1<<j) for j in range(lam) if A[j]>=2)
    return A,ON,RG,b,St,SS
def build(lam,lv,wr,old):
    St=(wr,(key(lam,'top'),old))
    for j in reversed(range(lam)):
        a,on,rg=lv[j]
        if on and a>=1: F=(key(lam,'Y',j),(1,(key(lam,'th',j,a),rg),(key(lam,'X',j,a),St)))
        else: F=(key(lam,'Y',j),(on,('junk',),St))
        St=((key(lam,'al',j),a),F)
    return St
def first(P,xs):
    for x in xs:
        if x is not None and x in P: return x
    return 0
def inc(lam,sig,newa,P,J):
    top=key(lam,'top')
    if J: A,ON,RG,b,_,_=parse(lam,sig,top,lam); Rtop=(top,first(P,[b]+RG))
    else: Rtop=(top,0)
    new=None
    for j in reversed(range(lam)):
        ka=key(lam,'al',j)
        if J: down(lam,sig,j,ka)          # the input's zeta_j must be reachable by keys before the wheel key of level j
        ze=(ka,newa[j]); N={};R={}
        for a in (1,2,3):
            kx=key(lam,'X',j,a); kt=key(lam,'th',j,a); N[a]=(kx,0); R[a]=(kt,0)
            if J:
                St=down(lam,sig,j,kx); ap=level(lam,St,j,kx,False)[0]
                if ap<a:
                    N[a]=(kx,level(lam,St,j,kx)[2])
                    A,ON,RG,b,_,_=parse(lam,sig,kt,j+1); R[a]=(kt,first(P,[b]+RG[:j+1]))
        ky=key(lam,'Y',j); an=dec(ka,ze,ky)
        nxt=new if j<lam-1 else (1 if J else 0,Rtop)
        if J and an>level(lam,down(lam,sig,j,ky),j,ky,False)[0]: F=(ky,(1,R[an],N[an]))
        else: F=(ky,(0,0,nxt))
        new=(ze,F)
    return new
def view(lam,sig,P):
    big=10**6; A,ON,RG,b,St,SS=parse(lam,sig,big,lam)
    cur=(b in P) or any(r is not None and r in P for r in RG)
    old=dec(key(lam,'top'),St[1],big) in P
    to=sum(1<<(3*j+A[j]) for j in range(lam) if ON[j])
    return dict(A=A,ON=ON,b=b,wr=St[0],cur=cur,old=old,to=to,SS=SS)
NAMES=['n','lemma','lat','DI','DII','badII','wraps','c_nowr','c_nomax','c_latold','c_topalways','c_topnever','c_latle','c_u0']
def check(lam,v0,v1,newa,u,P,C):
    L=3*lam+2; top=1<<(L-1); ts=(1<<lam)-1
    i=next((j for j in range(lam) if newa[j]>v0['A'][j]),lam)
    ok=all(v1['ON'][j]==0 and v0['A'][j]>=2>v1['A'][j] and v1['A'][j]==newa[j] for j in range(i))
    if i<lam: ok&= v1['ON'][i]==1 and v1['A'][i]==newa[i] and v1['SS'][i+1]==v0['SS'][i+1]
    else: ok&= v0['b']==ts and v1['b']==0 and v1['wr']==1; C['wraps']+=1
    ok&= v1['b']<=v0['b']+1
    lat=lambda v:v['cur'] or (v['old'] and v['b']<u)
    def D(bad,ht):
        f=0
        for v in (v0,v1):
            if bad(v) and not 1<=ht(v)<(1<<L): f=1
        if bad(v1) and not(bad(v0) and adm(ht(v0),ht(v1),L)): f=1
        return f
    b2=lambda la:(lambda v:(not la(v)) and (v['wr']==1 or v['b']>u))
    h2=lambda v:max(1,top*(v['b']<u)+v['to'])
    if u==0:
        C['c_u0']+= D(b2(lat),h2) or (lat(v0) and not lat(v1)); return
    C['n']+=1; C['lemma']+=not ok; C['lat']+= lat(v0) and not lat(v1)
    C['DI']+=D(lambda v:v['wr']==0,lambda v:top+v['to'])
    C['DII']+=D(b2(lat),h2); C['badII']+=b2(lat)(v1)
    C['c_nowr']+=D(lambda v:True,lambda v:top+v['to'])
    C['c_nomax']+=D(b2(lat),lambda v:top*(v['b']<u)+v['to'])
    C['c_latold']+=D(b2(lambda v:v['cur'] or v['old']),h2)
    C['c_topalways']+=D(b2(lat),lambda v:top+v['to'])
    C['c_topnever']+=D(b2(lat),lambda v:max(1,v['to']))
    C['c_latle']+=D(b2(lambda v:v['cur'] or (v['old'] and v['b']<=u)),h2)
TR=sorted({(a,b) for a,b,_ in trans(16)[0]})
def job(arg):
    lam,P,us,sample,seed=arg; C=dict.fromkeys(NAMES,0); rnd=random.Random(seed)
    non=[x for x in range(1<<lam) if x not in P]; vals=[max(P)]+non[-1:]
    per=[(a,n,on,rg) for (a,n) in TR for on in (0,1) for rg in (vals if on and a>=1 else vals[:1])]
    it=itertools.product(per,repeat=lam) if not sample else ([rnd.choice(per) if rnd.random()<.5 else rnd.choice([p for p in per if p[1]<=p[0]]) for _ in range(lam)] for _ in range(sample))
    for lv in it:
        newa=[x[1] for x in lv]
        for wr in (0,1):
            for old in vals:
                s0=build(lam,[(x[0],x[2],x[3]) for x in lv],wr,old)
                s1=inc(lam,s0,newa,P,1); v0=view(lam,s0,P); v1=view(lam,s1,P)
                for u in us: check(lam,v0,v1,newa,u,P,C)
    return lam,C
if __name__=='__main__':
    for q in (8,16,32,64,256):
        S,F=trans(q); print('q',q,sorted(S),sorted(F),'rise iff no pass:',all((b>a)==(not w) for a,b,w in S),'pass: >=2 -> <2:',all(a>=2>b for a,b,w in S if w))
    fr=0;frbad=0
    for lam in (1,2,3,4):
        for na in itertools.product((0,1),repeat=lam):
            for P in ({1},{0,1}):
                v=view(lam,inc(lam,None,list(na),P,0),P); fr+=1; frbad+= not(v['b']==0 and v['wr']==0 and v['to']==0)
    print('fresh',fr,'fail',frbad)
    jobs=[]
    for lam in (1,2):
        for m in range(1,1<<(1<<lam)):
            P=frozenset(x for x in range(1<<lam) if m>>x&1); jobs.append((lam,P,sorted(P),0,0))
    for u in range(1,8):
        jobs.append((3,frozenset({u}),[u],0,0)); jobs.append((3,frozenset({0,u}),[0,u],0,0))
    r=random.Random(1)
    for k in range(6):
        P=frozenset(r.sample(range(8),3)); jobs.append((3,P,sorted(P),0,0))
    for u in range(1,16):
        jobs.append((4,frozenset({u}),[u],4000,u)); P=frozenset({u,r.randrange(16)}); jobs.append((4,P,sorted(P),3000,100+u))
    tot={}
    with Pool() as p:
        for lam,C in p.imap_unordered(job,jobs):
            t=tot.setdefault(lam,dict.fromkeys(NAMES,0))
            for k in C: t[k]+=int(C[k])
    for lam in sorted(tot): print(lam,tot[lam])
