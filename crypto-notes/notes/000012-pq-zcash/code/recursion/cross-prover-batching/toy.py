# Toy state-leaf algebra over GF(16) < GF(256): completeness, exact F2-rank test of hiding, and the pad leak when port 2 reads a state word.
import random,itertools
E=[0]*512;Lg=[0]*256;x=1
for i in range(255):
    E[i]=E[i+255]=x;Lg[x]=i;x^=x<<1
    if x&256:x^=0x11b
m=lambda a,b:E[Lg[a]+Lg[b]] if a and b else 0
iv=lambda a:E[255-Lg[a]]
Fe=[0]+[E[17*i] for i in range(15)];be=[1,E[17],E[34],E[51]]
WF=[0]*16
for c in range(16):
    for u in range(4):
        if c>>u&1:WF[c]^=be[u]
assert sorted(WF)==sorted(Fe)
X=[1,2];KB=[1<<c for c in range(8)]
S=lambda it:__import__('functools').reduce(lambda a,b:a^b,it,0)
def P(it):
    r=1
    for a in it:r=m(r,a)
    return r
K1=5;A=WF[:K1];B=WF[5:7];C=WF[7:13];k=4;t=2;D=6  # cells 0,1 state; 2,3 pads; deg Q<=5 on 6 points
R=lambda b:[b[i]^m(1^b[(i+1)%8],b[(i+3)%8]^b[(i+4)%8]) for i in range(8)]
def lag(Dm,j,y):return P(m(y^w,iv(Dm[j]^w)) for i,w in enumerate(Dm) if i!=j)
def view(w0,sel,rnd,co,pi):
    a,tau,z,xs=co;it=iter(rnd);st=[w0]
    for j in range(K1):st.append(R(st[-1]))
    cel=lambda b:[S(b[4*i+u]<<u for u in range(4)) for i in range(2)]
    W=[cel(st[j])+[next(it),next(it)] for j in range(K1)]+[cel(st[K1])+[sel,0]]
    W+=[[next(it) for _ in range(k)] for _ in range(8+2+2+2+2)]  # mu8, mu',mu1,mu2,test
    W=[[next(it) for _ in range(t)]+w for w in W]
    def f(y,I,u):return S(m(lag(A,j,y),W[j][I]>>u&1) for j in range(K1))^m(P(y^w for w in A),S(KB[c]*(W[6+c][I]>>u&1) for c in range(8)))
    o=lambda y,I:S(m(lag(A,j,y),WF[W[j+1][I]]) for j in range(K1))^m(P(y^w for w in A),S(m(X[v],WF[W[14+v][I]]) for v in range(2)))
    p=lambda q,y,I:S(m(lag(B,s,y),WF[W[pi[q][s]][I]]) for s in range(2))^m(P(y^w for w in B),S(m(X[v],WF[W[16+2*q+v][I]]) for v in range(2)))
    def Q(y):
        r=R([f(y,t+i,u) for i in range(2) for u in range(4)])
        n=S(m([1,tau][i],S(m(be[u],r[4*i+u]) for u in range(4))^o(y,t+i)) for i in range(2))
        g=m(iv(y^B[0]),m(p(1,y,t+2),p(0,y,t)^p(1,y,t)))   # step 0: sel*(cell+cell), sel=0
        return S(m(m(X[v],be[u]),f(y,t+2+v,u)) for v in range(2) for u in range(4))^m(n,iv(P(y^w for w in A)))^g
    q=[Q(y) for y in C];ok=S(m(lag(C,e,z),q[e]) for e in range(6))==Q(z)
    U=[S(m(X[v],WF[W[20+v][I]]) for v in range(2))^S(m(P([a]*(s+1)),S(m(X[v],WF[W[2*s+v][I]]) for v in range(2))) for s in range(10)) for I in range(D)]
    col=[S(m(P([x]*I),WF[w[I]]) for I in range(D)) for w in W for x in xs]
    return ok,q,[f(z,I,u) for I in range(D) for u in range(4)],[o(z,I) for I in range(D)],[[p(q_,z,I) for I in range(D)] for q_ in(0,1)],U,col
NR=2*K1+16*k+22*t
# (1) completeness; (2) pads->Q given b,y,p fixed: count singular maps under the two port rules
random.seed(1)
def trial(pi):
    z=random.choice([y for y in range(256) if y not in Fe]);co=(random.randrange(1,256),random.randrange(256),z,WF[13:15])
    w0=[random.randrange(2) for _ in range(8)];r=[random.randrange(16) for _ in range(NR)];v=view(w0,0,r,co,pi)
    # free coins: pads, mu pad cells, mu',mu1,mu2 pad cells; outputs Q,b_pad,y_pad,p_pad. affine over F2 for fixed other coins
    idx=list(range(10))+[10+4*w+c for w in range(14) for c in(2,3)]
    fl=lambda v:v[1]+v[2][4*(t+2):]+v[3][t+2:]+v[4][0][t+2:]+v[4][1][t+2:]
    pk=lambda l:S(a<<8*i for i,a in enumerate(l));b0=pk(fl(v));rows=[]
    for i in idx:
        for u in range(4):
            r2=r[:];r2[i]^=1<<u;rows.append(pk(fl(view(w0,0,r2,co,pi)))^b0)
    rk=0;bs=[]
    for a in rows:
        for b in bs:a=min(a,a^b)
        if a:bs.append(a);rk+=1
    return v[0],rk,len(rows)
for nm,pi in(('rule kept (port 2 = out word)',[[0,1],[5,5]]),('rule broken (port 2 -> state word)',[[0,1],[5,0]])):
    o=[trial(pi) for _ in range(120)];print(nm,'complete',sum(a for a,_,_ in o),'/120; full rank',sum(r==n for _,r,n in o),'/120; coins',o[0][2],'view bits',8*(6+8+6),'minus 8 for the check')
