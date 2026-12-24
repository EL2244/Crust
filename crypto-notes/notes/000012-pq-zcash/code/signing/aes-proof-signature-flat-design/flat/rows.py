# rows.py VECTOR.. : the plain verifier (fmt 5) on one Keccak-p[12] call a hash, laid in rows of 25 lanes. Every product is a fixed symbol of ONE row; every filled cell is tied by one linear equation to earlier cells, Outs or signature words.
import sys,os,json,random;from collections import Counter;sys.path.insert(0,'../../../shared/aes-signer/suite-c');random.seed(1)
from verify import *;import verify as ver
RC=[0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008]
RO=[0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14];ro=lambda x,n:(x<<n|x>>64-n)&M;C=Counter()
def h(tag,e,i,f,key,blk):
    C['call']+=1;s=list(key)+[14<<54|tag<<48|e<<40|i<<32|5<<24|f,0,0,0]+list(blk)+[0x9f<<56]+[0]*8
    for r in range(12):
        c=[s[x]^s[x+5]^s[x+10]^s[x+15]^s[x+20] for x in range(5)];s=[v^c[(j+4)%5]^ro(c[(j+1)%5],1) for j,v in enumerate(s)];b=[0]*25
        for x in range(5):
            for y in range(5):b[y+5*((2*x+3*y)%5)]=ro(s[x+5*y],RO[x+5*y])
        s=[b[j]^(~b[j//5*5+(j+1)%5]&b[j//5*5+(j+2)%5]&M) for j in range(25)];s[0]^=RC[r]
    return s[:8]
ver.h=h
def tw(x,j):   # phi^-j
    for s in range(6):
        if j>>s&1:x=rt(x,s)
    return x
BAD=[None]
def row(kind,L,K=(),nnz=None):   # L windows then K lanes; returns the 25 lanes
    r=[w for x in L for w in x]+list(K);assert len(r)<=25;C['row '+kind]+=1;C['ties']+=len(L)+len(K);C['nnz']+=nnz or len(L)+len(K)
    C['n']+=1
    if C['n']==BAD[0]:r[random.randrange(len(r))]^=1<<random.randrange(64)   # negative test: flip one bit of one cell. Gates 473..479 are dummies whose input weights nothing reads, so a flip there changes nothing; the "7 of 8" in rows.out is such a flip, at gate 479
    return r+[0]*(25-len(r))
win=lambda r,j:(r[2*j],r[2*j+1])
# symbols (read one row only)
sP=lambda r,j:lm(win(r,2*j),win(r,2*j+1))
sT=lambda r,j,st:la(*[lm(win(r,i),tw(win(r,8+j),st*i)) for i in range(8)])
sO=lambda r,j:la(lm(win(r,0),tw(win(r,2+j),7)),lm(win(r,1),win(r,2+j)))
sA=lambda r,q:ls(la(win(r,2*q),ls(win(r,2*q+1),r[17])),r[16])
def sX(r,j):
    x=1
    for b in range(4):
        if j>>b&1:x=km(x,r[18+b])
    return x
def sH(r,e):
    t=0
    for i in range(9):t^=km(r[i],r[9+e+i])
    return t
sD=lambda r:la(*[ls(win(r,i),r[16+i]) for i in range(8)])
def keep(v):   # outputs stored in copy rows, 12 a row (local equation)
    o=[]
    for i in range(0,len(v),12):r=row('copy',v[i:i+12]);o+=[win(r,j) for j in range(len(v[i:i+12]))]
    return o
def prods(p):
    o=[]
    for i in range(0,len(p),6):q=p[i:i+6];r=row('P',[x for a in q for x in a]);o+=[sP(r,j) for j in range(len(q))]
    return o
def mul(*p):   # scalar chain: 4 triples a row, counted pooled
    C['scalar']+=len(p);o=[lm(a,b) for a,b in p];return o if len(p)>1 else o[0]
def eq2(c,e):
    for y in c:t=mul(*[(a,y) for a in e]);t=t if len(e)>1 else [t];e=[la(a,b) for a,b in zip(e,t)]+t
    return e
def V(net,pk,m,sig,N=864,ht=5,k=8,l=27,eta=6,nz=5):
    C.clear();d=k+l-1;rows,T=16,4;gid=h(GID,0,0,0,words(net),[1,1,N|k<<16|l<<32|eta<<48,l*ht<<32|nz<<48,ht,1,0,0])[:4];C.clear();pub=words(pk);sid=ch(SID,0,0,gid,pub+words(m));S={'p':0,'e':0}
    def rd(n):S['p']+=n;return sig[S['p']-n:S['p']]
    def rnd(n,nc,msg=None):
        w=msg or words(rd(8*n));t=w+[0]*8;q=len(w)//8*8;s=ch(ABS,S['e'],0,S['st'],t[:q]);o=h(COIN,S['e'],0,0,s,t[q:q+8]);c=o[:2]+o[4:];i=1
        while len(c)<nc:c+=h(COIN,S['e'],0,i,s,t[q:q+8]);i+=1
        S['st']=o[:4];S['e']+=1;C['glue']+=len(w)+nc+4*(q//8+1);return w,c[:nc]
    def rl(n,nc=1):w,c=rnd(2*n,2*nc);return prs(w),prs(c)
    root=S['st']=words(rd(32));_,G=rnd(0,rows+1+eta,gid+pub+words(m));R,tau=rnd(eta*(d+1),14);tau=prs(tau)
    ms,(r,)=rl(3);p0=la(fr(r,2),r);r2=fr(r,1);a,b,r3=mul((p0,r),(p0,r2),(r,r2));pw=[p0,a,b];cc=[]
    for i in range(nz):q,(c,)=rl(2);ms+=q;cc.append(c);pw+=[la(tau[i],c),la(tau[i],fr(c,1))]
    (cp,),(chi,)=rl(1);cw=mul(*[(chi,a) for a in pw]);y=la(cp,*mul(*zip(cw,ms)));ce=eq2(tau[nz:],[chi])
    lam=eq2(cc,[la(r3,ls(r2,pt(i)),ls(r,km(pt(i),pt(i))),(int(i==0),0)) for i in range(4)])
    q,co=rl(T+1);eps=q[:T];o=q[T];de=[]
    for s in range(6):
        if s:(o,),co=rl(1,6 if s==2 else 1)
        if s==2:th=co[1:]
        de.append(co[0]);y=la(y,fr(o,1<<s),mul((co[0],o)))
    y=la(y,*mul(*zip(th,eps)))
    def dp(s0):
        D=[(1,0)]
        for s in range(s0,s0+3):D+=[mul((de[s],rt(a,s))) for a in D]
        return D
    D=dp(0);E2=dp(3);n=[];om=[]
    for t in range(T):
        ka=mul(*[(D[i],tw(la(ls(eps[t],D2[i]),ls(ce[t],D1[i])),i)) for i in range(8)]);kb=mul((D[7],tw(ce[t],7)),(th[t],ce[t]));lt=lam[:min(128,480-128*t)]
        for i in range(0,len(lt),4):r_=row('T1',ka+lt[i:i+4]);n+=[sT(r_,j,1) for j in range(4)]
        for i in range(0,len(lt),10):x=lt[i:i+10];r_=row('O',kb+x);om+=[sO(r_,j) for j in range(len(x))]
    n=keep(n);om=keep(om);gw=n+[(0,0)]*56;z=0
    for f,w in list(zip(X,om))+[(LIN[i],lm(th[T],(0,1<<i-8) if i>7 else(1<<i,0))) for i in range(16)]:
        for v,c in f.items():gw[v]=la(gw[v],ls(w,IO[c]));z+=1
    C['nnz']+=z;g2=[]
    for i in range(0,532,4):r_=row('T8',E2+gw[i:i+4]);g2+=[sT(r_,j,8) for j in range(4)]
    g2+=[(0,0)]*4;aw=[la(*[ls(g2[8*i+j],DUAL[j]) for j in range(8)]) for i in range(67)];pad=th[:T]+de+cw;Z=(0,0);zz=lambda a:lm(a,(0,1));rho=[]
    for s in range(3):(g0,gg),(x,)=rl(2);rho.append(x);y=la(g0,*mul((x,la(y,gg)),(fr(x,1),gg)))
    E=eq2(rho,[(1,0)]);dot=lambda v,o=0:la(*prods(list(zip(v,E[o:]))));at=[]
    for a in(dot(pad[:7],1),dot(pad[7:14],1),dot(pad[14:22]),la(*[ls(E[j],pt(j)) for j in range(8)])):at+=[a,zz(a)]
    a=aw[:62]+[pad[22],zz(pad[22])];at+=[dot(a[8*i:8*i+8]) for i in range(8)];at=keep(at+[dot(aw[62:])]);y=la(y,mul((at[16],la(E[4],*mul(*[(E[j],(pub[j],0)) for j in range(4)])))))
    Vv,c=rnd(2*d+2,6);Vv=prs(Vv);ok=dot(Vv[l:])==y;f=64//ht;cur=[]
    Po=[list(zip(R[2*e*(d+1):(2*e+1)*(d+1)],R[(2*e+1)*(d+1):(2*e+2)*(d+1)])) for e in range(3)]+[Vv];J=[i<<ht|c[i//f]>>ht*(i%f)&31 for i in range(l)]
    for p in J:
        w=words(rd(8*rows));F=[[la(P[i],ls(P[32+i],pt(p>>5))) if i<3 else P[i] for i in range(32)] for P in Po];ev=[Z]*4;r0=None
        for j in range(16):
            r_=row('A',[F[q][2*j+b] for q in range(4) for b in(0,1)],[sX(r0,j) if j else 1,pt(p)]+([] if j else [pt(p>>b) for b in(1,2,3,4)]));r0=r0 or r_;ev=[la(ev[q],sA(r_,q)) for q in range(4)]
        M0=la(ev[3],*[sD(row('D',at[8*i:8*i+8],w[8*i:8*i+8])) for i in(0,1)]);w+=M0;H=[row('H',[],w[9*i:9*i+9]+G[9*i:9*i+14]) for i in(0,1)]
        w+=[ev[e//2][e%2]^sH(H[0],e)^sH(H[1],e) for e in range(eta)];cur.append(ch(LEAF,0,p,sid,w));C['row path']+=2
    for s in range(ht):
        for i,p in enumerate(J):b=words(rd(32));cur[i]=h(NODE,s+1,0,p>>s+1,sid,b+cur[i] if p>>s&1 else cur[i]+b)[:4]
    C['glue']+=4*l*2;return ok and S['p']==len(sig) and ch(ROOT,0,0,sid,sum(cur,[]))==root
for fn in sys.argv[1:]:
    v=json.load(open(fn));b=lambda n:bytes.fromhex(v[n]);a=(b('net'),b('pub'),b('m'));s=b('sig');print(os.path.basename(fn),len(s),'accept',V(*a,s));c=dict(C)
    st=-(-len(s)//136);rw=sum(x for k,x in c.items() if k[:3]=='row')+-(-c['scalar']//4)+-(-c['glue']//25)+st;print(c,'st',st,'rows',rw,'places',c['call']+st+-(-rw//4),'ties',c['ties']+3*c['scalar'],'nnz',c['nnz']+4*c['scalar'])
    rj=0
    for _ in range(6):t=bytearray(s);t[random.randrange(len(s))]^=1<<random.randrange(8);rj+=not V(*a,bytes(t))
    rj+=not V(a[0],a[1],bytes(32),s);n=c['n'];r2=0
    for _ in range(8):BAD[0]=random.randrange(1,n+1);r2+=not V(*a,s)
    BAD[0]=None;print('flips and wrong m refused',rj,'of 7; changed cells refused',r2,'of 8',flush=True)
