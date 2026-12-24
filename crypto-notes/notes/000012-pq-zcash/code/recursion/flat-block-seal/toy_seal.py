# End-to-end toy of the seal: F=GF(2^16), F0=GF(2^20), 2 classes, 12 instances, 4 segments, 2 levels, SHA-256 transcript, whole oracles in place of trees.
# The cases cutValueAfterChallenge and classTestSkipped weaken the protocol on purpose, and their forgeries should be accepted.
import hashlib,random,sys
from functools import reduce
def mk(n,poly):
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a>>n:a^=poly
        return r
    return mul
m16=mk(16,0x1100b);M0=mk(20,(1<<20)|9)
EX=[1]*131070;LG=[0]*65536
for i in range(1,131070):EX[i]=m16(EX[i-1],2)
for i in range(65535):LG[EX[i]]=i
def M(a,b):return EX[LG[a]+LG[b]] if a and b else 0
def inv(a):return EX[65535-LG[a]]
X=lambda l:reduce(lambda a,b:a^b,l,0)
def fr(a,t):return EX[LG[a]*pow(2,t%16,65535)%65535] if a else 0
tr=lambda a:X(fr(a,t) for t in range(16))
BS=[next(y for y in range(65536) if all(tr(M(y,1<<j))==(i==j) for j in range(16))) for i in range(16)]
def eqt(r,mul):
    t=[1]
    for x in r:t=[mul(v,1^x) for v in t]+[mul(v,x) for v in t]   # r[0] is the low bit
    return t
par=lambda a:bin(a).count('1')&1
N,NU,W,U=12,4,192,12;LV=[(3,2,48,192,[2,3],6),(8,3,6,64,[2,3,3],5)]
C,XO,RO,MO,YO,HO=0,1,9,109,129,169
random.seed(1);MT=[random.getrandbits(20) for _ in range(32)]
el=lambda o:[1<<(o+i) for i in range(20)]      # F0 element as 20 linear forms
def sc(k,v):  # constant times element
    return [X(v[i] for i in range(20) if M0(k,1<<i)>>o&1) for o in range(20)]
ad=lambda *v:[X(t) for t in zip(*v)]
one=[1]+[0]*19
class Cir:
    def __init__(s,g,z):
        s.n=[W];s.L=[];rho=[el(RO+20*i) for i in range(5)];mo=el(MO);h=lambda i:1<<(HO+i%16)
        # factor vectors: group {0,1}, then single variables; claim 1 uses (1,rho) factors
        K=[[[ad(one,rho[0],rho[1],mo),ad(rho[0],mo),ad(rho[1],mo),mo]]+[[ad(one,rho[i]),rho[i]] for i in(2,3,4)],
           [[one,rho[g],rho[1-g],mo]]+[[one,rho[i]] for i in(4,3,2)]]
        s.K=K;zs=[z[0:2],z[2:3],z[3:4],z[4:5]]
        ph=[[ad(*[sc(k,v) for k,v in zip(eqt(zs[f],M0),K[c][f])]) for f in range(4)] for c in(0,1)]
        s.new();p1=[s.AND(h(i),h(i+1+g)) for i in range(7)];pm=s.mul(rho[0],rho[1]);q=[[s.mul(p[0],p[1]),s.mul(p[2],p[3])] for p in ph]
        s.new();p2=[s.AND(p1[i]^1,h(i+5)) for i in range(7)];s.T=[s.mul(*t) for t in q]
        s.lam=[p2[i]^(1<<(XO+i)) for i in range(7)]+ad(pm,mo);s.lam+=[0]*(32-len(s.lam));s.y=[el(YO),el(YO+20)]
    def new(s):s.L.append(([],[]));s.n.append(s.n[-1])
    def wire(s,t):s.L[-1][1].append(t);s.n[-1]+=1;return 1<<(s.n[-1]-1)
    def AND(s,a,b):s.L[-1][0].append(a);return s.wire([(len(s.L[-1][0])-1,b)])
    def mul(s,a,b):
        o=len(s.L[-1][0]);s.L[-1][0].extend(a);sh=[sc(1<<i,b) for i in range(20)]
        return [s.wire([(o+i,sh[i][k]) for i in range(20)]) for k in range(20)]
    def ev(s,w):
        for l,(a,ws) in enumerate(s.L):
            av=[par(x&w) for x in a];w|=sum(X(av[x]&par(b&w) for x,b in t)<<(s.n[l]+o) for o,t in enumerate(ws))
        return w
val=lambda v,S:sum(par(f&S)<<i for i,f in enumerate(v))
def addf(om,f,c):
    while f:
        b=f&-f;om[b.bit_length()-1]^=c;f^=b
ip=lambda om,S:X(c for i,c in enumerate(om) if S>>i&1)
C0=[Cir(g,[0]*5) for g in(0,1)]
def Tt(g,w,c):
    k=[[val(v,w) for v in f] for f in C0[g].K[c]];return [reduce(M0,(k[0][b&3],k[1][b>>2&1],k[2][b>>3&1],k[3][b>>4])) for b in range(32)]
def leaf(g,c=1):
    w=c|random.getrandbits(100)<<RO|random.getrandbits(16)<<HO|(g&c)<<(XO+7);w|=M0(w>>RO&0xfffff,w>>(RO+20)&0xfffff)<<MO
    S=C0[g].ev(w);w|=val(C0[g].lam[:7],S)<<XO
    for k in(0,1):w|=X(map(M0,MT,Tt(g,w,k)))<<(YO+20*k)
    return w
class Tr:
    def __init__(s,msgs=None,pins=1):s.pins=pins;s.h=b'';s.m=[] if msgs is None else list(msgs);s.P=msgs is None;s.i=0
    def put(s,f,hash=True):
        if s.P:v=f();s.m.append(v)
        else:v=s.m[s.i];s.i+=1
        if hash:s.ab(v)
        return v
    def ab(s,v):s.h=hashlib.sha256(s.h+repr(v).encode()).digest();s.r=random.Random(s.h)
    def ch(s,b,n=None):return s.r.getrandbits(b) if n is None else [s.r.getrandbits(b) for _ in range(n)]
fold=lambda t,r,mul:[a^mul(r,a^b) for a,b in zip(t[::2],t[1::2])]
def quad(A,B,wt,mul):  # coefficients of sum wt*(A0+X dA)(B0+X dB)
    c=[0,0,0]
    for i in range(len(A)//2):
        a,b=A[2*i],B[2*i];da,db=a^A[2*i+1],b^B[2*i+1];k=wt[i] if wt else 1
        c[0]^=mul(k,mul(a,b));c[1]^=mul(k,mul(a,db)^mul(b,da));c[2]^=mul(k,mul(da,db))
    return c
ev2=lambda c,r,mul:c[0]^mul(r,c[1]^mul(r,c[2]))
def pe(row,x):return reduce(lambda a,c:M(a,x)^c,reversed(row),0)
dot=lambda a,b:X(map(M,a,b))
def ten(y,n):return [reduce(M,(y[b] for b in range(len(y)) if i>>b&1),1) for i in range(n)]
def kron(a,b):return [M(x,y) for x in a for y in b]
def colpin(t,i):
    v=[1]
    for (r,R,*_) in LV[i+1:]:v=kron(v,ten(t.ch(16,R),r))
    return kron(v,ten(t.ch(16,3),LV[-1][2]))
def commit(t,i,f,junk=0):
    if i==len(LV):return t.put(lambda:f)
    r,R,k,n,s,q=LV[i]
    def enc():
        u=[[pe(f[j*k:j*k+k],x) for j in range(r)] for x in range(1,n+1)]
        for x in range(junk):u[x]=[random.getrandbits(16) for _ in range(r)]
        return u
    u=t.put(enc);pins=[(t.ch(16,R-1),colpin(t,i)) for _ in range(s[0])];m=t.P and f+[0]*(k*(2**R-r))
    fn=lambda p:kron(ten(p[0][::-1],2**len(p[0])),p[1])
    ans=t.put(lambda:[(dot(fn(p),m[:len(m)//2]),dot(fn(p),m[len(m)//2:])) for p in pins*t.pins]);return u,pins,ans,m,fn
def opn(t,i,st,A,v,log,junk=0):
    if i==len(LV):log.append(st);log.append(A);return len(st)==len(A) and dot(A,st)==v
    r,R,k,n,s,q=LV[i];u,pins,ans,m,fn=st;A=A+[0]*(k*(2**R-r));zs=[]
    ok=len(u)==n and all(len(c)==r for c in u) and len(ans)==len(pins)
    for j in range(1,R+1):
        H=len(A)//2;h0,h2=t.put(lambda:(dot(A[H:],m[:H]),dot(A[:H],m[H:])));z=t.ch(16);zs.append(z)
        v=ev2([h0,v,h2],z,M);A=[M(z,a)^b for a,b in zip(A[:H],A[H:])];y=[a^M(z,b) for a,b in ans]
        if t.P:m=[a^M(z,b) for a,b in zip(m[:H],m[H:])]
        if j<R:
            fresh=[(t.ch(16,R-j-1),colpin(t,i)) for _ in range(s[j]-s[j-1])];top=[p[0][0] for p in pins];pins=[(p[0][1:],p[1]) for p in pins]
            y1,fa=t.put(lambda:([dot(fn(p),m[H//2:]) for p in pins],[(dot(fn(p),m[:H//2]),dot(fn(p),m[H//2:])) for p in fresh*t.pins]))
            ok&=len(y1)==len(pins) and len(fa)==len(fresh)
            ans=[(a^M(x,b),b) for a,x,b in zip(y,top,y1)]+fa;pins+=fresh
    nx=commit(t,i+1,m)
    def nonce():
        for c in range(10**6):
            rr=random.Random(hashlib.sha256(t.h+repr(c).encode()).digest())
            if all(rr.randrange(n)>=junk for _ in range(q)):return c
    t.put(nonce);pos=[t.r.randrange(n) for _ in range(q)];co=ten(zs[::-1],r)
    for a,y_ in [(p[1],yy) for p,yy in zip(pins,y)]+[([EX[LG[x+1]*p%65535] for p in range(k)],dot(co,u[x])) for x in pos]:
        c=t.ch(16);A=[b^M(c,d) for b,d in zip(A,a)];v^=M(c,y_)
    log.append((u,zs));return opn(t,i+1,nx,A,v,log) and ok
def run(t,cl,xs,kept,ws=None,late=0,chk=1,junk=0):
    P=t.P;sg=lambda s:xs[4*s:4*s+4];g=lambda e:cl[e//4];t.ab(cl)
    if chk and any(x and x>>8!=cl[s] for s in kept for x in sg(s)):return False
    Xs=t.put(lambda:[hashlib.sha256(repr((s,sg(s))).encode()).digest() for s in range(4)],False)
    t.ab([hashlib.sha256(repr((s,sg(s))).encode()).digest() if s in kept else Xs[s] for s in range(4)])
    st=commit(t,0,P and [w>>(16*u)&65535 for w in ws for u in range(U)],junk)
    ox=t.ch(20,9);tl=t.ch(20,2);tc=t.ch(20);el_=eqt(tl,M0);vv=lambda l:X(M0(a,ip(ox,x)) for a,x in zip(el_,l))
    if late:
        t.ab('');th=t.ch(20,2);eh=eqt(th,M0)
        def f():
            v=[vv(sg(s)) for s in range(4)];d=X(M0(eh[s],v[s]^vv([w&511 for w in ws[4*s:4*s+4]])) for s in range(4))
            v[2]^=M0(d,reduce(M0,[reduce(lambda a,_:M0(a,a),range(i),eh[2]) for i in range(1,20)]));return v
        vs=t.put(f,False);vs=[vv(sg(s)) if s in kept else vs[s] for s in range(4)]
    else:
        vs=t.put(lambda:[vv([w&511 for w in ws[4*s:4*s+4]]) for s in range(4)],False);vs=[vv(sg(s)) if s in kept else vs[s] for s in range(4)];t.ab(vs);th=t.ch(20,2)
    Vx=X(map(M0,eqt(th,M0),vs));the=eqt(tl+th,M0);ec=[1^tc,tc]
    Y=t.put(lambda:X(M0(M0(the[e],ec[c]),val(C0[g(e)].y[c],ws[e])) for e in range(N) for c in(0,1)))
    T=P and ad(*[[M0(M0(the[e],ec[c]),b) for b in Tt(g(e),ws[e],c)] for e in range(N) for c in(0,1)]);Mt=MT;v=Y;z=[]
    for i in range(5):
        c0,c2=t.put(lambda:quad(Mt,T,None,M0)[::2]);r=t.ch(20);z.append(r);v=ev2([c0,v^c2,c2],r,M0);Mt=fold(Mt,r,M0);T=P and fold(T,r,M0)
    Ts=t.put(lambda:T[0]);ok=M0(Ts,Mt[0])==v
    io=t.ch(16,60);iota=lambda a,b,c:ip(io,a|b<<20|c<<40);CI=[Cir(k,z) for k in(0,1)]
    of=[ad(sc(ec[0],c.y[0]),sc(ec[1],c.y[1]))+ad(sc(ec[0],c.T[0]),sc(ec[1],c.T[1]))+[X(1<<b for b in range(9) if ox[b]>>o&1) for o in range(20)] for c in CI]
    S=P and [CI[g(e)].ev(ws[e]) for e in range(N)]+[0]*4;v=iota(Y,Ts,Vx)
    Om=[[ip(io,M0(the[e],1<<(i%20))<<(20*(i//20))) if e<N else 0 for e in range(16)] for i in range(60)]
    O=P and [[par(of[g(e)][i]&S[e]) for e in range(16)] for i in range(60)];r=[]
    for i in range(NU):
        c0,c2=t.put(lambda:ad(*[quad(a,b,None,M) for a,b in zip(Om,O)])[::2]);x=t.ch(16);r.append(x);v=ev2([c0,v^c2,c2],x,M);Om=[fold(a,x,M) for a in Om];O=P and [fold(a,x,M) for a in O]
    er=eqt(r,M);ga=[X(er[e] for e in range(N) if the[e]>>a&1) for a in range(20)]
    assert all(Om[i][0]==X(M(ga[a],ip(io,M0(1<<a,1<<(i%20))<<(20*(i//20)))) for a in range(20)) for i in range(60))
    oL=t.ch(16,2);om=[]
    for k,c in enumerate(CI):
        o=[0]*c.n[2]
        for i in range(60):addf(o,of[k][i],Om[i][0])
        for i,f in enumerate(c.lam):addf(o,f,M(oL[i//16],1<<(i%16)))
        om.append(o)
    for l in(1,0):
        nl=7
        if P:
            a=[0]*(16<<nl);Ut=[0]*(16<<nl);p=[0]*16
            for e in range(N):
                c=CI[g(e)];o=om[g(e)];p[e]=ip(o[:c.n[l]],S[e])
                for x,f in enumerate(c.L[l][0]):a[e+16*x]=par(f&S[e])
                for w_,tm in enumerate(c.L[l][1]):
                    for x,b in tm:
                        if par(b&S[e]):Ut[e+16*x]^=o[c.n[l]+w_]
        r2=[];s=[]
        for i in range(NU):
            def f():
                wt=eqt(r[i+1:],M);c=quad(a,Ut,wt*(1<<nl),M);c[1]^=X(M(k,p[2*j]^p[2*j+1]) for j,k in enumerate(wt));return c[1:]
            c1,c2=t.put(f);x=t.ch(16);r2.append(x);v=ev2([v^M(r[i],c1^c2),c1,c2],x,M)
            if P:a,Ut,p=fold(a,x,M),fold(Ut,x,M),fold(p,x,M)
        e0=1
        for i in range(nl):
            def f():c=quad(a,Ut,None,M);return c[0]^M(e0,p[0]),c[2]
            c0,c2=t.put(f);x=t.ch(16);s.append(x);v=ev2([c0,v^c2,c2],x,M);e0=M(e0,1^x)
            if P:a,Ut=fold(a,x,M),fold(Ut,x,M)
        A_,B_,p_=t.put(lambda:(a[0],Ut[0],p[0]));ok&=v==M(A_,B_)^M(e0,p_);al,be=t.ch(16,2);v=M(al,A_)^M(be,B_)^p_;es=eqt(s,M);r=r2
        for k,c in enumerate(CI):
            o=om[k][:c.n[l]]
            for x,f in enumerate(c.L[l][0]):addf(o,f,M(al,es[x]))
            for w_,tm in enumerate(c.L[l][1]):
                for x,b in tm:addf(o,b,M(be,M(es[x],om[k][c.n[l]+w_])))
            om[k]=o
    er=eqt(r,M);Ph=[[int(i==j) for j in range(16)] for i in range(16)]   # Ph[t]=coefs of Fr^-j
    wA=lambda c:[X(M(BS[i],X(M(c[j],fr(M(er[e],om[g(e)][16*u+i]),-j)) for j in range(16) if c[j])) for i in range(16)) for e in range(N) for u in range(U)]
    zt=P and [dot(wA(c),st[3]) for c in Ph];h=16
    while h>1:
        h//=2;e_=t.put(lambda:X(fr(zt[i+h],i) for i in range(h)));x=t.ch(16);v=v^fr(e_,h)^M(x,e_)
        Ph=[[a^M(fr(x,-i),b) for a,b in zip(Ph[i],Ph[i+h])] for i in range(h)];zt=P and [zt[i]^M(fr(x,-i),zt[i+h]) for i in range(h)]
    A=wA(Ph[0]);log=[];ok&=opn(t,0,st,A,v,log,junk)
    # folded field change against brute force
    co=lambda zs,n:[reduce(M,(z_ for j,z_ in enumerate(zs) if not i>>(len(zs)-1-j)&1),1) for i in range(n)]
    be=kron(co(log[0][1],3),co(log[1][1][:2],4));b2=co(log[1][1][2:],2);Phi=lambda y:X(M(Ph[0][j],fr(y,-j)) for j in range(16))
    gg=[[X(be[e] for e in range(N) if g(e)==k and er[e]>>a&1) for a in range(16)] for k in(0,1)]
    Ps=[[X(M(gg[k][a],Phi(M(1<<a,1<<b))) for a in range(16)) for b in range(16)] for k in(0,1)]
    full=kron(co(log[0][1],3),co(log[1][1],8))
    assert all(X(M(full[j],A[6*j+p_]) for j in range(24))==X(M(b2[hi],M(BS[i],ip(Ps[k],om[k][16*(6*hi+p_)+i]))) for hi in(0,1) for k in(0,1) for i in range(16)) for p_ in range(6))
    t.log=log;return ok
def interp(xs,ys):
    out=[0]*len(xs);pr=[1]
    for x,y in zip(xs,ys):
        c=M(y^pe(out,x),inv(pe(pr,x)));out=[a^M(c,b) for a,b in zip(out,pr+[0]*len(xs))];pr=[a^M(x,b) for a,b in zip([0]+pr,pr+[0])]
    return out
def ext(log):
    f=log[2]
    for i in(1,0):
        r,R,k,n,s,q=LV[i];u,zs=log[i];co=ten(zs[::-1],r);S=[x for x in range(n) if pe(f,x+1)==dot(co,u[x])][:k]
        f=sum((interp([x+1 for x in S],[u[x][j] for x in S]) for j in range(r)),[])
    return [sum(f[e*U+u]<<(16*u) for u in range(U)) for e in range(N)]
def trial(kind):
    cl=[0,1,1,0];ws=[leaf(cl[e//4]) for e in range(N)];ws[3]=0;kp={0,1,2,3};kv=kp;late=0;chk=1;junk=0
    if kind=='oddDummy':
        ws[3]=1
        while ws[3]&511:ws[3]=leaf(0,0)
    xs=[w&511 for w in ws]+[0]*4
    if kind=='cut':kv={0,3}
    if kind=='junk':junk=40
    if kind in('falseX','falseXcutOther','cutValueAfterChallenge','falseXcutSelf'):xs[1]^=2
    if kind in('falseXcutOther','cutValueAfterChallenge'):kp=kv={0,1,3}
    if kind=='falseXcutSelf':kp=kv={1,2,3}
    if kind=='cutValueAfterChallenge':late=1
    if kind=='gate':ws[5]^=2;xs[5]^=2
    if kind=='mono':ws[5]^=1<<MO
    if kind=='claim':ws[5]^=1<<YO
    if kind in('class','classTestSkipped'):ws[5]^=256;xs[5]^=256;chk=kind=='class'
    t=Tr(None,kind!='pinsLeftOut');run(t,cl,xs,kp,ws,late,0,junk);v=Tr(t.m);xv=[x if i//4 in kv else None for i,x in enumerate(xs)]
    ok=run(v,cl,xv,kv,None,late,chk);return ok,ok and ext(v.log)==ws
for k in('honest','cut','oddDummy','junk','falseX','falseXcutOther','falseXcutSelf','cutValueAfterChallenge','gate','mono','claim','class','classTestSkipped','pinsLeftOut'):
    r=[trial(k) for _ in range(int(sys.argv[1]) if len(sys.argv)>1 else 30)];print(k,'accepted',sum(a for a,b in r),'extracted',sum(b for a,b in r),'of',len(r),flush=True)
