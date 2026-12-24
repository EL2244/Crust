# Toy GF(2^16) model of the side sumcheck rounds of the masked merge tree: an honest run and cheating runs that each alter one value;
# counts how often the final product check accepts (ideal late equations; coins drawn as powers and as grid points).
import random
from functools import reduce
ex=[0]*131070;lg=[0]*65536;x=1
for i in range(65535):
    ex[i]=ex[i+65535]=x;lg[x]=i;x<<=1
    if x>>16:x^=0x1100B
mu=lambda *a:0 if 0 in a else ex[sum(lg[t] for t in a)%65535]
inv=lambda a:ex[65535-lg[a]]; S=lambda it:reduce(lambda a,b:a^b,it,0); dot=lambda a,b:S(mu(p,q) for p,q in zip(a,b))
def Lg(n,z): return [reduce(mu,[mu(z^k,inv(j^k)) for k in range(n) if k!=j],1) for j in range(n)]
pw=lambda n,z:[reduce(mu,[z]*k,1) for k in range(n)]
def grid(prs,n,cl,z):   # true values at 1..2n-2 sent, value at 0 set by the claim
    val=lambda t:S(mu(dot(a,Lg(n,t)),dot(b,Lg(n,t))) for a,b in prs); v=[val(t) for t in range(2*n-1)]
    v[0]=cl^S(v[1:n]); return dot(v,Lg(2*n-1,z))
def two(A,B,n,cl,z1,z2):
    col=lambda M,b:[M[a*n+b] for a in range(n)]
    c=grid([(col(A,b),col(B,b)) for b in range(n)],n,cl,z1); a=[dot(col(A,b),Lg(n,z1)) for b in range(n)]; b_=[dot(col(B,b),Lg(n,z1)) for b in range(n)]
    return grid([(a,b_)],n,c,z2),dot(a,Lg(n,z2)),dot(b_,Lg(n,z2))
# Cheating modes: 'nv' alters one claimed evaluation, 'nv2' two; 'entry' alters an entry word; 'batch' moves a child to another batch;
# 'dead' places a content in a slot of a dead card; 'idle1'/'idle2' on the idle slots; 'root'/'l' alter a read of the window; 'prod' alters a product term.
def run(R,ch,same=False):
    r=lambda:R.randrange(20,65536); mat=lambda:[[r() for _ in range(4)] for _ in range(3)]
    X=[([1,r(),r()],Lg(4,r())) for _ in range(3)]; MB=[mat() for _ in X]; Kp=[mat() for _ in range(4)]; lab=[r() for _ in X]
    F=lambda M,x:S(mu(x[0][a],M[a][b],x[1][b]) for a in range(3) for b in range(4))
    on=[1,1,0]; f=[0,1,None]; nv=[[r() for _ in range(4)] for _ in on]; en=[[[0,r(),0,0,0,0] for _ in range(4)] for _ in on]; nv[2]=[0]*4
    C=[dict(M=mat(),at=s,on=1,card=0) for s in(4,5,1)]
    for c in C: n,k=divmod(c['at'],4); c['e']=list(en[n][k]); nv[n][k]=F(c['M'],X[f[n]])
    cm=lambda n:[[ (MB[f[n]][a][b] if on[n] else 0)^S(mu(nv[n][e],Kp[e][a][b]) for e in range(4)) for b in range(4)] for a in range(3)]
    if ch in('nv','nv2'): nv[1][0]^=7
    if ch=='nv2': nv[1][1]^=7
    C.append(dict(M=cm(1),at=0,on=1,card=1,e=[1,lab[1]]+nv[1])); en[0][0]=list(C[3]['e']); nv[0][0]=F(C[3]['M'],X[0])
    C.append(dict(M=cm(2),at=None,on=0,card=1,e=[0]*6))
    for c in C: c['fp']=f[c['at']//4] if c['on'] else None; c['nv']=nv[c['at']//4][c['at']%4] if c['on'] else 0
    if ch=='entry': C[0]['e'][1]^=1
    if ch=='batch': C[0]['fp']=2; C[0]['nv']=nv[1][0]=F(C[0]['M'],X[2]); C[3].update(M=cm(1),e=[1,lab[1]]+nv[1]); en[0][0]=list(C[3]['e']); C[3]['nv']=nv[0][0]=F(C[3]['M'],X[0])
    if ch=='dead': C[2]['at']=8; en[2][0]=list(C[2]['e'])
    if ch=='idle1': C[2]['at']=14
    if ch=='idle2': C[2]['at']=15
    W=[(r(),100+l) for l in range(16)]; oc={0:5,2:9}; rl={i:list(W[p]) for i,p in oc.items()}
    if ch=='root': rl[0][0]^=1
    if ch=='l': rl[0][1]^=1
    Jp=[r() for _ in range(4)]; J=[mu(a,b) for a,b in zip(nv[0],Jp)]
    if ch=='prod': J[2]^=1
    eta=[r() for _ in range(4)]; al,be=[r(),r(),r()],[r(),r()]; th=[mu(al[i//2],be[0 if same else i%2]) for i in range(5)]; m=[r() for _ in range(9)]
    cw=lambda c:c['e']+[c['nv'],c['fp'] or 0,c['on']]
    c1=S(mu(t,c['nv']) for t,c in zip(th,C)); c2=S(mu(t,dot(m,cw(c))) for t,c in zip(th,C)); c3=S(mu(th[i],dot(m,rl[i])) for i in oc)
    s1,s2=r(),r(); Y=[0]*5
    for i,x in enumerate(X):
        g=[S(mu(t,dot(c['M'][a],x[1])) for t,c in zip(th,C) if c['fp']==i) for a in range(3)]
        for a in range(3):
            for b in range(3):Y[2-a+b]^=mu(x[0][a],g[b])
    Y[2]=c1; c1=dot(Y,pw(5,s1)); Gm=[dot(x[0][::-1],pw(3,s1)) for x in X]; p1=pw(3,s1)
    c1=grid([([mu(Gm[i],v) for v in x[1]],[S(mu(t,p1[a],c['M'][a][b]) for t,c in zip(th,C) if c['fp']==i for a in range(3)) for b in range(4)]) for i,x in enumerate(X)],4,c1,s2)
    Gm=[mu(g,dot(x[1],Lg(4,s2))) for g,x in zip(Gm,X)]; xs=(p1,Lg(4,s2))
    A=[0]*16;B=[0]*16
    for t,c in zip(th,C):
        if c['on']:A[c['at']]^=t
    for s in range(12):n,k=divmod(s,4);B[s]=dot(m,en[n][k]+[nv[n][k],f[n] or 0,on[n]])
    A[14]^=eta[0];B[15]=eta[1]; z1,z2=r(),r(); c2,E1,E2=two(A,B,4,c2,z1,z2); E1=mu(c2,inv(E2)) if E2 else E1   # cheater meets cl2=E1E2
    g1=mu(Lg(4,z1)[3],Lg(4,z2)[2]); oh=lambda k:[int(j==k) for j in range(4)]; Th=lambda b:[dot(m,W[4*a+b]) for a in range(4)]
    c3=grid([([mu(th[i],v) for v in oh(p//4)],Th(p%4)) for i,p in oc.items()],4,c3,s2); x=[r() for _ in range(6)]
    Gp=lambda c:Gm[c['fp']] if c['on'] else 0
    c4=c1^S(mu(t,F(c['M'],xs),Gp(c)) for t,c in zip(th,C) if not c['card'])^mu(x[0],E1^mu(g1,eta[0]))^mu(x[1],c3)^dot(x[2:],J)
    P=[(mu(t,F(c['M'],xs)),Gp(c)) for t,c in zip(th,C) if c['card']]+[(mu(x[0],t,Lg(4,z1)[c['at']//4]),Lg(4,z2)[c['at']%4]) if c['on'] else (0,0) for t,c in zip(th,C)]
    P+=[(mu(x[1],th[i],Lg(4,s2)[p//4]),dot(Th(p%4),Lg(4,s2))) for i,p in oc.items()]+[(mu(x[2+k],nv[0][k]),Jp[k]) for k in range(4)]+[(eta[2],0),(0,eta[3]),(0,0)]
    c4,E3,E4=two([a for a,_ in P],[b for _,b in P],4,c4,r(),r()); return c4==mu(E3,E4)
R=random.Random(3)
print({str(c):sum(run(R,c) for _ in range(40)) for c in(None,'nv','nv2','entry','batch','dead','idle1','idle2','root','l','prod')},'of 40')
print('two children share a weight, nv2:',sum(run(R,'nv2',True) for _ in range(40)),'of 40')
