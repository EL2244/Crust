# Constants of the extraction bound and sizes of twin proofs. Shapes: Z hiding, S closing, W and D wide.
# Inputs: the shapes come from self-verifying-proof-format, and checks/counts.py derives the step counts.
# The counts of blocks, pairs and bytes come from census.out.
# hs, up, hv, bd cache history; pay, val spend; null, sgx, rl collect signatures; mg, mv, wr, wc merge and cut; dn, imp, seal change the shape of a proof (imp takes the result of wide merging back to the hiding shape).
import sys; sys.dont_write_bytecode=True
from math import log2, sqrt, ceil, comb
import numpy as np
SH={'Z':"12,52,1,1,8,1,496,6,13,48,21,5,13,16,16/102,862,4",'S':"11,52,1,0,0,1,496,6,14,36,21,4,14,14,20/113,895,4",
    'W':"17,106,1,0,0,1,960,7,11,237,16,4,10,91,14,4,9,32,14/98,1252,5",'D':"14,106,1,0,0,1,640,7,12,63,17,5,11,21,16/99,935,5"}
STEPS={'Z':(78,[2,45]),'S':(72,[2,41]),'W':(130,[2,84,90]),'D':(113,[2,78])}   # steps, and the steps that absorb a cap
def parse(s):
    a,p=s.split('/'); a=list(map(int,a.split(','))); return dict(nb=a[0],rows=a[1],zk=a[3],k=a[6],lv=[a[i:i+4] for i in range(7,len(a),4)],tail=list(map(int,p.split(','))))
lc=lambda n,k: sum(log2((n-i)/(k-i)) for i in range(k))
def bits(s):
    lv=s['lv']; m=lambda l: s['nb']+8-sum(x[0] for x in lv[:l+1]); J=len(lv)-1; o=[]
    for l,(k,d,t,g) in enumerate(lv):
        n=t<<d; D=(s['k']<<(m(l)-m(J)))-1; rho=D/n
        if l==J:
            R,A,mm=s['tail']; r=R-1; w=3<<k; k2=s['k']+(3<<mm)-1
            o.append(min(g-t*log2((max(A,k2+r)-1)/n), R*(64-log2(w))+lc(A-R,s['k']+r)-lc(n,s['k']+2*r+1))); continue
        b=0
        for e in range(2,11):
            M=1<<e; a=ceil(sqrt(rho)*(1+.5/M)*n); L=n*(a-D)/(a*a-n*D)
            f=2.**(max(31,3*(s['nb']-5)) if lv[0][0]==7 else 31) if l==0 else L*2.**m(l-1)
            b=max(b,min(g-t*log2((a-1)/n),192-log2(8/3*n*(M+.5)**3/rho+L*f)))
        o.append(b)
    return min(o)
P={k:parse(v) for k,v in SH.items()}
print('# shapes: bits, cells of one check (steps + leaves + nodes + roots + header + key), prover calls lg')
KV={};PC={}
for k,s in P.items():
    KV[k]=STEPS[k][0]+sum(t*d+1 for _,d,t,_ in s['lv'])+2
    PC[k]=sum(2*(t<<d)+2**g for _,d,t,g in s['lv'])+STEPS[k][0]
    print(k,'%.3f'%bits(s),KV[k],'%.1f'%log2(PC[k]))
# ---- class graph of proof nodes and folds; an edge holds the number of values that a pair of calls bars
def graph():
    E={}
    def e(a,b,w): E[frozenset((a,b))]=max(w,E.get(frozenset((a,b)),0))
    for k,s in P.items():
        n,rs=STEPS[k]; dm=max(x[1] for x in s['lv'])
        for i in range(1,dm): e((k,'h',i),(k,'h',i-1),2)
        for i in range(2,n+1): e((k,'s',i),(k,'s',i-1),1)
        for l,(_,d,t,_) in enumerate(s['lv']):
            r=(k,'r',l); e((k,'s',rs[l]),r,1); e(r,(k,'h',d-1),t); e((k,'s',rs[l]),(k,'h',d-1),t)
    for name,ch,a,zk in FOLD:
        nb=ceil((11*a+19*zk)/124)
        for j in range(2,nb+55): e((name,j),(name,j-1),1)
        for j in range(nb):
            w=sum(1 for c in range(a) if 124*j<=8*c<124*(j+1))
            if w: e((name,j+1),(ch,'s',STEPS[ch][0]),w)
        if zk: e((name,1),'fc',1); e((name,1),'fp',1)
    return E
FOLD=[('up','Z',2,1),('bd','Z',1,1),('mg','Z',2,1),('mv','Z',1,1),('sgx','Z',1,1),('val','Z',1,1),('rl','Z',1,1),('wr','Z',64,0),('wc','W',8,0),('dn','W',1,0),('imp','D',1,1),('seal','Z',1,0)]
def fmax(E):
    adj={}
    for k in E:
        a,b=tuple(k); adj.setdefault(a,set()).add(b); adj.setdefault(b,set()).add(a)
    best=(0.5,None); V=sorted(adj,key=str)
    def val(c):
        n=len(c); A=np.array([[1. if i==j else E[frozenset((c[i],c[j]))] for j in range(n)] for i in range(n)])
        x=np.linalg.lstsq(A,np.ones(n),rcond=None)[0]
        if x.sum()<=0 or (x<-1e-12).any(): return 0
        x=x/x.sum(); return x@A@x/2
    def grow(c,cand):
        nonlocal best
        if len(c)>1:
            v=val(c)
            if v>best[0]+1e-12: best=(v,c)
        for i,u in enumerate(cand): grow(c+[u],[y for y in cand[i+1:] if y in adj[u]])
    grow([],V)
    # replicator check on the same edges
    ix={v:i for i,v in enumerate(V)}; A=np.eye(len(V))
    for k,w in E.items():
        a,b=tuple(k); A[ix[a],ix[b]]=A[ix[b],ix[a]]=w
    rng=np.random.default_rng(1); r=0
    for _ in range(20):
        x=rng.random(len(V))**8; x/=x.sum()
        for _ in range(400): y=A@x; x=x*y/(x@y)
        r=max(r,x@A@x/2)
    return round(float(best[0]),6),best[1],round(float(r),6)
print('# fold error lg %.1f'%(log2(191)-192))
# ---- sizes: id -> (blocks, gates, bytes of gate words)
I={l.split()[0]:(int(l.split()[1]),int(l.split()[4]),int(l.split()[5])) for l in open('census.out').read().split('\n')[1:17]}
def tot(d,u):
    n=sum(d.values())+d.get('pay',0); g=sum(I[k][1]*m for k,m in d.items())+u*d.get('pay',0); b=sum(I[k][2]*m for k,m in d.items())+72*u*d.get('pay',0)
    return n,g,b
one={'pay':1,'rl':1}; blk={'pay':910,'rl':910,'wr':15,'wc':2,'dn':2,'imp':2,'mg':3,'mv':5,'seal':1}
print('# twin sizes: nodes, listed calls, bytes; u = live history rows a payment')
for u in (0,16383):
    for nm,d in (('payment',one),('block 910',blk)):
        n,g,b=tot(d,u); print(u,nm,'%.3g (2^%.1f)'%(n,log2(n)),'%.3g (2^%.1f)'%(g,log2(g)),'%.3g'%b)

# pair form on node rows and on fold rows
def sub(E,f): return {k:w for k,w in E.items() if f(tuple(k))}
E=graph(); isn=lambda v: len(v)==3     # node classes are triples
print('nodes',fmax(sub(E,lambda k: isn(k[0]) and isn(k[1])))[::2],'fold',fmax(sub(E,lambda k: not(isn(k[0]) and isn(k[1]))))[::2])
print('added coins a round: public rows',12*979,'pairs of tables',255*comb(979,2),'lg over the field %.1f %.1f'%(log2(12*979)-192,log2(255*comb(979,2))-192))
print('committed record, hiding shape, MB: table, mask row, salts',52*15872*8/1e6,15872*24/1e6,79159*64/1e6)
print('keys at most',80*(1023+32)+3,'< 2^17; signed id blocks',1663+2+23)
from light_gates import light
print('light payment: pairs',light('pay').pairs+light('rl').pairs,'MB %.2f'%((light('pay').bytes+light('rl').bytes)/1e6))
# the terms of kappa(Q) in Section 5 of proof-cycle-twins; quadratic: node proofs, fold, two history formats, headers, records, ledger
e=2.**-132;p=2.**-256
print('sum of terms: linear / eps %.4f, quadratic %.2f, constant lg %.2f'%((e+191*2.**-192+2*2.**-140+4*p)/e,59.5+4.25+1+.5+.5+.5,log2(2.**33+1)-256))
print('circuits chosen after calls, Q/81 sets: lg of the factor of Q^2 p %.2f'%log2(2**33/81**2+2**17/81))
# kappa(Q) without its term for the keys; the attacker's q own calls buy q sets, so Q = 81q
kappa=lambda Q: Q*(e+191*2.**-192+2*2.**-140+4*p)+66.25*Q*Q*p+p
late=lambda q: q*(2**17*81*q+2**33*q)*p+kappa(81*q)
lo,hi=0.,128.
for _ in range(60):
    mid=(lo+hi)/2
    if late(2.**mid)<.5: lo=mid
    else: hi=mid
print('circuits chosen after calls: bound 1/2 at lg own calls %.1f; fixed circuits: bound at 2^124 calls %.2f'%(lo,kappa(2.**124)+2.**33*p))
