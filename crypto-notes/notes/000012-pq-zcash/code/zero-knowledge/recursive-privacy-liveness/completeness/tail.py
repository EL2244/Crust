# Completeness toy of the last level of a node proof, and the sum of the basis over a subspace; K=GF(2^8), F=K[y]/(y^3+y+1)
import random,itertools,collections
def km(a,b):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
        if a&256:a^=0x11b
    return r
T=[[km(a,b) for b in range(256)] for a in range(256)]
def M(a,b):
    c=[0]*5
    for i in range(3):
        for j in range(3): c[i+j]^=T[a[i]][b[j]]
    return (c[0]^c[3],c[1]^c[3]^c[4],c[2]^c[4])
A=lambda a,b:(a[0]^b[0],a[1]^b[1],a[2]^b[2]);Z=(0,0,0);O=(1,0,0);Y=(0,1,0);k=lambda a:(a,0,0)
def P(a,n):
    r=O
    while n:
        if n&1:r=M(r,a)
        a=M(a,a);n>>=1
    return r
inv=lambda a:P(a,2**24-2)
def S(l):
    r=Z
    for a in l:r=A(r,a)
    return r
def Pr(l):
    r=O
    for a in l:r=M(r,a)
    return r
B=[1]
for i in range(7):B.append(next(b for b in range(0,256,2) if T[b][b]^b==B[-1]))
def om(t):
    r=0
    for i in range(8):
        if t>>i&1:r^=B[i]
    return k(r)
def sg(j,x):
    for _ in range(j):x=A(M(x,x),x)
    return x
X=lambda p,x:Pr(sg(j,x) for j in range(p.bit_length()) if p>>j&1)
ev=lambda f,x:S(M(c,X(p,x)) for p,c in enumerate(f))
eq=lambda r,p:Pr(A(A(O,a),k(p>>i&1)) for i,a in enumerate(r))
def interp(fn,n): # coefficients in basis X_p from n points, then tested on 9 more
    m=[[X(p,om(a)) for p in range(n)]+[fn(om(a))] for a in range(n)]
    for c in range(n):
        p=next(i for i in range(c,n) if m[i][c]!=Z);m[c],m[p]=m[p],m[c];iv=inv(m[c][c]);m[c]=[M(iv,a) for a in m[c]]
        for i in range(n):
            if i!=c and m[i][c]!=Z: f=m[i][c];m[i]=[A(a,M(f,b)) for a,b in zip(m[i],m[c])]
    c=[x[n] for x in m];assert all(ev(c,om(a))==fn(om(a)) for a in range(200,209));return c
def coords(v,z): # v=e0+e1 z+e2 z^2 over K, by solving
    z2=M(z,z);m=[[O[i],z[i],z2[i],v[i]] for i in range(3)]
    for c in range(3):
        p=next(i for i in range(c,3) if m[i][c]);m[c],m[p]=m[p],m[c];iv=inv(k(m[c][c]))[0];m[c]=[T[iv][a] for a in m[c]]
        for i in range(3):
            if i!=c and m[i][c]: f=m[i][c];m[i]=[a^T[f][b] for a,b in zip(m[i],m[c])]
    return [k(m[i][3]) for i in range(3)]
def rnd(pairs,c,y): # one sum round on low bit, honest h0,h2; returns folded pairs, new c
    h0=S(M(a[i],b[i]) for a,b in pairs for i in range(0,len(a),2));h2=S(M(A(a[i],a[i+1]),A(b[i],b[i+1])) for a,b in pairs for i in range(0,len(a),2))
    fo=lambda a:[A(a[i],M(y,A(a[i],a[i+1]))) for i in range(0,len(a),2)]
    return [(fo(a),fo(b)) for a,b in pairs],S([h0,M(y,A(c,h2)),M(M(y,y),h2)])
def run(r,corner):
    R=lambda:tuple(r.randrange(256) for _ in range(3));C=lambda ok=():(r.choice(ok) if ok and corner and r.random()<.4 else R())
    ka,mJ,kk,rr,lm,mp,t=1,4,12,3,2,5,3;mu=4;w=3<<ka
    f=[R() if p<kk<<ka else Z for p in range(1<<(mJ+ka))];W=[R() for _ in f];c=S(map(M,f,W))
    rows=[[k(f[i+(p<<ka)][e]) for p in range(kk)] for i in range(1<<ka) for e in range(3)]
    xi=[k(r.randrange(256)) for _ in range(rr+1)];al=[k(r.randrange(256)) for _ in range(rr+1)]
    z=lambda i,x:S(M(M(xi[p],P(al[p],i)),X(p,x)) for p in range(rr+1))
    g=interp(lambda x:S(M(z(i,x),ev(rows[i],x)) for i in range(w)),kk+rr)
    ga=C([Z,O])
    for j in range(t):
        x=om(64*j+r.randrange(64));q=P(ga,j+1);c=A(c,M(q,ev(f,x)));W=[A(W[p],M(q,X(p,x))) for p in range(len(W))]
    pr=[(f,W)];th=[]
    for _ in range(ka): y=C([Z,O]);th.append(y);pr,c=rnd(pr,c,y)
    fJ=pr[0][0];tp=[]
    for _ in range(lm): y=C([Z]);tp.append(y);pr,c=rnd(pr,c,y)
    if O in tp: return 'barred'
    h,Wf=pr[0];ze=R()
    if ze[2]==0: return 'barred'
    def e3(V,x):
        e=coords(M(V,Pr(A(inv(A(O,tp[i])),sg(i,x)) for i in range(lm))),ze);Yj=sg(lm,x);return S([e[0],M(e[1],Yj),M(e[2],M(Yj,Yj))])
    kp=kk+3*mu-1;g2=interp(lambda x:e3(ev(fJ,x),x),kp)
    if any(a[1] or a[2] for a in g+g2): return 'FAIL K'
    if M(Pr(A(O,a) for a in tp),S(M(g2[q*mu+mu-1],X(q,ze)) for q in range(kp//mu)))!=ev(h,ze): return 'FAIL coefficient'
    ga=C([Z,O]);pts=[om(64*j+r.randrange(64)) for j in range(t)];U=[[ev(rows[i],x) for i in range(w)] for x in pts]
    for j,x in enumerate(pts):
        V=S(M(eq(th,i),S(M(P(Y,e),U[j][3*i+e]) for e in range(3))) for i in range(1<<ka));c=A(c,M(M(P(ga,j+1),Y),e3(V,x)))
    pr=[([M(P(ga,j+1),z(i,x)) for i in range(8)],U[j]+[Z]*(8-w)) for j,x in enumerate(pts)];t1=[]
    for _ in range(3): y=C([Z,O]);t1.append(y);pr,c=rnd(pr,c,y)
    Pi=Pr(t1);pad=lambda a,n:list(a)+[Z]*(n-len(a));n2=(1<<mp)//mu;G=[A(a,M(Y,b)) for a,b in zip(pad(g,1<<mp),pad(g2,1<<mp))]
    Cp=pad([M(xi[p],S(M(eq(t1,i),P(al[p],i)) for i in range(8))) for p in range(rr+1)],1<<mp)
    Ut=[S(M(eq(t1,i),U[j][i]) for i in range(w)) for j in range(t)]
    Bj=lambda j:[S(M(X(a,pts[j]),A(M(Pi,G[a+mu*q]),M(Cp[a+mu*q],Ut[j]))) for a in range(mu)) for q in range(n2)]
    pr=[([M(Pi,a) for a in pad(h,n2)],pad(Wf,n2))]+[([M(P(ga,j+1),X(q,sg(lm,pts[j]))) for q in range(n2)],Bj(j)) for j in range(t)]
    for _ in range(mp-lm): pr,c=rnd(pr,c,C([Z,O]))
    return 'accept' if c==S(M(a[0],b[0]) for a,b in pr) else 'FAIL end'
r=random.Random(2);print(dict(collections.Counter(run(r,i%2) for i in range(300))))
print('sum of X_p over 16 points:',[S(X(p,om(a)) for a in range(16))[0] for p in range(46)])
