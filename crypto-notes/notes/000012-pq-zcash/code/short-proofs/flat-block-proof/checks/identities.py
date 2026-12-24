#!/usr/bin/env python3
# Identities of the one-row protocol on honest tables, and the defect formulas of switch and closing.
from field import *
random.seed(5)
print('switch bits words',[switch(128,1,es,lambda x,j:x>>j&1) for _ in range(2)],'cells',{switch(4,32,ths,lambda x,j:Tr(mul(ths[j],x))) for _ in range(50)})
for _ in range(200):
    a,b,al,g=[[rF() for _ in range(4)] for _ in range(4)];L,dl=rF(),rF();v=dot(a,b)^L^dl
    assert v^dot(g,al)^dot(al,b)^dot(g,a)^L==dl^dot([x^y for x,y in zip(al,a)],[x^y for x,y in zip(b,g)])
print('closing ok')
for run in range(12):
    nu=random.choice([1,2,3]);mu=1<<nu;H=random.choice([1,3,5]);k=mu*H;e=9;sg=s[nu];N1=k+4*mu+e-1
    fc=[rF() for _ in range(k)];f=fromX(fc);y=[rF() for _ in range(nu)];h=fromX([xs(mul(eq(y,u),fc[u+mu*j]) for u in range(mu)) for j in range(H)])
    z=rF();Z=[rF() for _ in range(e)];cj=[rep(fQ,i,z) for i in range(4)];mh=pm(pm([cj[1],1],[cj[2],1]),[cj[3],1]);m=pm(mh,[z,1]);i0=inv(ev(mh,z))
    Lam=pa(cp([mul(i0,c) for c in mh],sg),pm(cp(m,sg),Z));G=[Tr(c) for c in pm(Lam,f)];assert deg(G)==N1-1 and all(fQ(c)==c for c in m)
    for a in range(4):
        br=[Tr(mul(th[a],mul(i0,c))) for c in mh];assert ev(br,z)==th[a]
        assert deg(pa([Tr(mul(th[a],c)) for c in Lam],pa(cp(br,sg),pm(cp(m,sg),[Tr(mul(th[a],c)) for c in Z]))))<0
    Gc=toX(G);assert all(fQ(c)==c for c in Gc) and xs(mul(mul(eq(y,I%mu),ev(X[I//mu],z)),c) for I,c in enumerate(Gc))==ev(h,z)
    ch=rF();cc=[rep(fQ,i,ch) for i in range(4)];assert ev(G,ch)==xs(rep(fQ,(4-i)%4,mul(ev(Lam,cc[i]),ev(f,cc[i]))) for i in range(4))
    p=[rF() for _ in range(4)];pi=solve([[rep(fQ,(4-i)%4,t) for t in th] for i in range(4)],[rep(fQ,(4-i)%4,p[i]) for i in range(4)])
    assert xs(mul(ev([Tr(mul(th[a],c)) for c in Lam],ch),pi[a]) for a in range(4))==xs(rep(fQ,(4-i)%4,mul(ev(Lam,cc[i]),p[i])) for i in range(4))
    x=rB();assert ev(G,x)==Tr(mul(ev(Lam,x),ev(f,x)))
    # last level, w=3 of 4 rows
    if k<2: continue
    w=3;ph=[[rF() for _ in range(k)] for _ in range(w)];P=[fromX(c) for c in ph];yr=[rF(),rF()];fc=[xs(mul(eq(yr,r),ph[r][I]) for r in range(w)) for I in range(k)];f=fromX(fc)
    h=fromX([xs(mul(eq(y,u),fc[u+mu*j]) for u in range(mu)) for j in range(H)]);vu=[ev(fromX([fc[u+mu*j] for j in range(H)]),z) for u in range(mu)];assert xs(mul(eq(y,u),vu[u]) for u in range(mu))==ev(h,z)
    Mz=pa(sg,[z]);vp=fromX(vu);assert deg(pa(md(f+[0]*mu,Mz),vp))<0
    sm=[(rF(),rF(),rF()) for _ in range(3)];ga=fromX([rF() for _ in range(mu)]);gv=md(pm(ga,vp)+[0]*mu,Mz)
    cmb=lambda al,x:xs(mul(rep(lambda t:mul(t,al),r,1),ev(P[r],x)) for r in range(w))
    val=lambda x:Tr(xs(mul(g_,mul(cmb(al,x)^cmb(al,xi),inv(x^xi))) for xi,al,g_ in sm)^mul(mul(ev(ga,x),ev(f,x))^ev(gv,x),inv(ev(sg,x)^z)))
    pt=[rB() for _ in range(k+2)];vals=[val(x) for x in pt];dd=vals[:]
    for o in range(1,len(pt)):
        dd=[mul(dd[i]^dd[i+1],inv(pt[i]^pt[i+o])) for i in range(len(dd)-1)]
        if o==k-2: assert any(dd)
        if o==k-1: assert not any(dd);break
    print('run',run,'nu',nu,'H',H,'ok',flush=True)
print('identities ok')
