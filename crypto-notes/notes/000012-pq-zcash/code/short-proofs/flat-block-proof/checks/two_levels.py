#!/usr/bin/env python3
# Honest two-level run of the one-row protocol (true fields, tiny sizes, fixed coins): each single word changed must fail a test; spare cells are free.
from field import *
fold=lambda a,y:[a[2*i]^mul(y,a[2*i]^a[2*i+1]) for i in range(len(a)//2)]
def eqt(z):
    t=[1]
    for v in reversed(z): t=[x for c in t for x in (mul(c,v^1),mul(c,v))]
    return t
pw=lambda a,n:rep(lambda t:mul(t,a),n,1)
def run(seed,bad=None,spare=0):
    random.seed(seed);cnt=[0];names=[];ok=[True]
    def send(n,x,B=False):
        names.append(n);cnt[0]+=1
        return x^(1 if B else 0x1234567) if cnt[0]-1==bad else x
    def test(a,b): ok[0]&=a==b
    def sw(Psi,tab,v):   # Psi[a][I], n=4
        W=[[xs(mul(ths[a],fro(Psi[a][I],-32*i)) for a in range(4)) for I in range(len(tab))] for i in range(4)];lq=32;n=4
        while n>1:
            v1=send('v1',xs(fro(dot(W[2*i+1],tab),lq*2*i) for i in range(n//2)));c=rF();v^=fro(v1,lq)^mul(c,v1)
            W=[[a^mul(fro(c,-lq*2*i),b) for a,b in zip(W[2*i],W[2*i+1])] for i in range(n//2)];lq*=2;n//=2
        return W[0],v
    def rnd(W,tab,v,y):
        h0=send('H0',dot(W[::2],tab[::2]));h2=send('H2',dot([a^b for a,b in zip(W[::2],W[1::2])],[a^b for a,b in zip(tab[::2],tab[1::2])]))
        return fold(W,y),fold(tab,y),h0^mul(y,v^h2)^mul(mul(y,y),h2)
    w,R_,nu,H,Hp,e=3,2,1,3,4,9;mu=2;k=6;N1=k+4*mu+e-1   # index i+4(u+mu j)
    rows=[[rF() for _ in range(k)] for _ in range(w)];tab=[rows[i][c] if i<w and c<k else 0 for c in range(mu*Hp) for i in range(4)];P0=[fromX(r) for r in rows]
    zs=[[rF() for _ in range(5)] for _ in range(2)];vals=[send('val',dot(eqt(z),tab)) for z in zs]
    Psi=[[rF() for _ in tab] for a in range(4)];v=xs(dot(Psi[a],[Tr(mul(ths[a],x)) for x in tab]) for a in range(4));W,v=sw(Psi,tab,v);yr=[]
    for b in range(R_):
        sl=[send('slope',dot(eqt(z[b+1:]),[p^q_ for p,q_ in zip(tab[::2],tab[1::2])])) for z in zs];y=rF();yr.append(y);W,tab,v=rnd(W,tab,v,y);vals=[a^mul(y^z[b],s_) for a,z,s_ in zip(vals,zs,sl)]
    f=fromX(tab[:k]);chi=[rF() for _ in range(2)];p=[[send('p',ev(f,rep(fQ,i,c))) for i in range(4)] for c in chi]
    for z,a in zip(zs,vals): g=rF();W=[x^mul(g,t) for x,t in zip(W,eqt(z[R_:]))];v^=mul(g,a)
    y=[rF()];W,tab,v=rnd(W,tab,v,y[0]);hc=[send('h',x) for x in tab[:H]];test(dot(W,hc),v)
    z=rF();Z=[rF() for _ in range(e)];cj=[rep(fQ,i,z) for i in range(4)];mh=pm(pm([cj[1],1],[cj[2],1]),[cj[3],1]);m=pm(mh,[z,1]);i0=inv(ev(mh,z));Lam=pa(cp([mul(i0,c) for c in mh],s[nu]),pm(cp(m,s[nu]),Z))
    Gc=toX([Tr(c) for c in pm(Lam,f)]);assert len(Gc)==N1;w2,H2,k2=3,2,4;st=random.getstate();cells=Gc+[rB() if spare else 0 for _ in range(4*w2*k2-N1)];random.setstate(st)
    r2=[[dot(th,cells[4*(c+k2*i):4*(c+k2*i)+4]) for c in range(k2)] for i in range(w2)];P1=[fromX(r) for r in r2];tab=[r2[i][c] if i<w2 else 0 for c in range(k2) for i in range(4)]
    sm=[(rF(),rF()) for _ in range(2)];cmb=lambda al,U:xs(mul(pw(al,r),U[r]) for r in range(w2));vt=[cmb(al,[ev(P,xi) for P in P1]) for xi,al in sm];vs=[send('v_i',x) for x in vt]
    cw=[mul(eq(y,I%mu),ev(X[I//mu],z)) for I in range(N1)];v=ev(fromX(hc),z)
    for c,pp in zip(chi,p): g=rF();cw=[a^mul(g,ev(X[I],c)) for I,a in enumerate(cw)];v^=mul(g,xs(rep(fQ,(4-i)%4,mul(ev(Lam,rep(fQ,i,c)),pp[i])) for i in range(4)))
    for _ in range(2):
        x=rB();g=rF();U=[send('col0',ev(P,x)) for P in P0];cw=[a^mul(g,ev(X[I],x)) for I,a in enumerate(cw)];v^=mul(g,Tr(mul(ev(Lam,x),dot(eqt(yr),U))))
    Psi=[[cw[a+4*(c+k2*i)] if a+4*(c+k2*i)<N1 else 0 for c in range(k2) for i in range(4)] for a in range(4)];W,v=sw(Psi,tab,v);y2=[]
    for b in range(3):
        if b==2: fc=tab[:]
        y2.append(rF());W,tab,v=rnd(W,tab,v,y2[-1])
    hc=[send('h+',x) for x in tab];test(dot(W,hc),v);z=rF();vt2=[ev(fromX(fc[u::2]),z) for u in range(2)];vu=[send("v'",x) for x in vt2];test(dot(eqt(y2[2:]),vu),ev(fromX(hc),z))
    gs=[rF() for _ in sm];ga=fromX([rF(),rF()]);Mz=pa(s[1],[z])
    val=lambda x,U,vs,vu:Tr(xs(mul(g,mul(cmb(al,U)^a,inv(x^xi))) for g,(xi,al),a in zip(gs,sm,vs))^mul(mul(ev(ga,x),dot(eqt(y2[:2]),U))^ev(md(pm(ga,fromX(vu))+[0,0],Mz),x),inv(ev(Mz,x))))
    pt=[rB() for _ in range(k2-1)];gc=solve([[pw(x,i) for i in range(k2-1)] for x in pt],[val(x,[ev(P,x) for P in P1],vt,vt2) for x in pt]);assert all(fQ(c)==c for c in gc);gc=[send('g',c,True) for c in gc]
    for _ in range(2): x=rB();test(ev(gc,x),val(x,[send('col1',ev(P,x)) for P in P1],vs,vu))
    return ok[0],names
for sd in (1,2):
    o,nm=run(sd);o2,_=run(sd,spare=1);miss=[(i,n) for i,n in enumerate(nm) if run(sd,i)[0]]
    print('seed',sd,'honest',o,'spare cells random',o2,'words',len(nm),'changed and still accepted',miss,flush=True)
