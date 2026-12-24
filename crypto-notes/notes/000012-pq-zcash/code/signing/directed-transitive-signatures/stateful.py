# stateful.py MUTANT SEED GRAPHS PAIRS : stateful scheme, ideal proofs: signer, parts as 2-3 trees with open spines, Vf, Comp on honest and malicious valid signatures
import random,sys,math
R=random.Random(int(sys.argv[2])); mutant=sys.argv[1]; K=4; LAM=5; rank=lambda v:v[0]
class M:   # proved message; n = true pieces (toy bookkeeping)
    def __init__(z,a,b,pr,h,n): z.a,z.b,z.pr,z.h,z.n=a,b,pr,h,n
pts=lambda w:tuple((next((x for x in w if rank(x)>=k),None),next((x for x in w[::-1] if rank(x)>=k),None)) for k in range(1,K+1))
mt=lambda x,y:x.b==y.a and all(not(x.pr[k-1][1] and x.pr[k-1][1]==y.pr[k-1][0]) for k in range(rank(x.b)+1,K+1))
glue=lambda x,y,h=0:M(x.a,y.b,tuple((p[0] or q[0],q[1] or p[1]) for p,q in zip(x.pr,y.pr)),h,x.n+y.n)
def mer(x,y): assert x.h==y.h and mt(x,y),'tuple'; return glue(x,y,x.h+1)
def lift(x): assert x.h%2==0; return M(x.a,x.b,x.pr,x.h+1,x.n)
lev=lambda t:t.h//2 if isinstance(t,M) else lev(t[0])+1
def close(t):
    if isinstance(t,M): return t
    c=[close(x) for x in t]; return mer(lift(c[0]),lift(c[1])) if len(c)==2 else mer(mer(c[0],c[1]),lift(c[2]))
def norm(t,l=1,r=1):
    if not(l or r): return close(t)
    if isinstance(t,M): assert t.h==0,'closed spine'; return t
    return [norm(x,l and i==0,r and i==len(t)-1) for i,x in enumerate(t)]
def hang(t,u,right):
    assert not isinstance(t,M),'closed spine'
    if lev(t)==lev(u)+1: c=t+[u] if right else [u]+t
    else: c=t[:-1]+hang(t[-1],u,1) if right else hang(t[0],u,0)+t[1:]
    return [c[:2],c[2:]] if len(c)==4 else [c]
def join(a,b):
    c=[a,b] if lev(a)==lev(b) else hang(a,b,1) if lev(a)>lev(b) else hang(b,a,0)
    t=c[0] if len(c)==1 else c
    return close(t) if lev(t)==LAM else norm(t)
shown=lambda t:[t] if isinstance(t,M) else [m for x in t for m in shown(x)]
wt=lambda t:sum(3**(m.h//2) for m in shown(t))
def row(ms):
    z=ms[0]
    for x in ms[1:]:
        if not mt(z,x): return None
        z=glue(z,x)
    return z
def cuts(P):   # boundary of each first and last visit, or None if one lies inside a part
    g=[row(shown(p)) for p in P]; F={};L={}
    for k in range(1,K+1):
        i=[j for j,x in enumerate(g) if x.pr[k-1][0]]
        if not i: continue
        a,b=g[i[0]],g[i[-1]]; up=lambda x:{y for p in x.pr[k-1:] for y in p if y}
        if up(a)!={a.b} or up(b)!={b.a}: return None
        F[k],L[k]=i[0]+1,i[-1]
    return F,L
def vf(s,t,P):
    if isinstance(P,M): return P.h==2*LAM
    z=row([m for p in P for m in shown(p)])
    if not z or (z.a,z.b)!=(s,t) or rank(s) or rank(t) or any(lev(p)>=LAM for p in P): return False
    g=[row(shown(p)) for p in P]; r=[rank(x.b) for x in g[:-1]]; d=[(y>x)-(y<x) for x,y in zip(r,r[1:])]
    return all(x.pr==pts([x.a,x.b]) for x in g) and all(r) and d==sorted(d,reverse=True) and d.count(0)<2
W=[0,0]
def comp(A,B):
    if isinstance(A,M) or isinstance(B,M): return A if isinstance(A,M) else B
    a,b=row([m for p in A for m in shown(p)]),row([m for p in B for m in shown(p)])
    e=[k for k in range(1,K+1) if a.pr[k-1][1] and a.pr[k-1][1]==b.pr[k-1][0]]
    if e and mutant!='nodrop': k=(min if mutant=='low' else max)(e); A=A[:cuts(A)[1][k]]; B=B[cuts(B)[0][k]:]
    P=A+B; c=cuts(P); keep=set(c[0].values())|set(c[1].values()); out=[P[0]]
    for i in range(1,len(P)):
        if i in keep: out.append(P[i]); continue
        j=join(out[-1],P[i])
        if isinstance(j,M) and j.h==2*LAM: return j
        W[0]+=1; W[1]+=not(wt(out[-1])+wt(P[i])<=wt(j)<=3**(LAM-1)); out[-1]=j
    return out
pc=lambda a,b:M(a,b,pts([a,b]),0,1)
def scc(E,v):
    def r(E):
        s={v};f={v}
        while f: f={y for x,y in E if x in f}-s; s|=f
        return s
    return r(E)&r({(y,x) for x,y in E})
n=dict(comp=0,fail=0,passes=0,honest=0,over=0,maxratio=0)
for _ in range(int(sys.argv[3])):   # honest, pumped
    V=[(0,i) for i in range(R.randint(2,8))]; E=set(); rep={v:v for v in V}; S={}; LAM=12
    for N in range(1,R.randint(3,22)):
        x,y=R.choice(V),R.choice(V); old={v:len(scc(E,v)) for v in V}; E.add((x,y)); C=scc(E,x)
        if y in C:
            r=rep[(min if mutant=='small' else max)(C,key=lambda v:(old[v],v))]
            for v in C: rep[v]=r
            h=(1+int(math.log2(len(C))),r[1]); g=[pc(x,h),pc(h,y)]
        else: g=[pc(x,y)]
        assert vf(x,y,g); S.setdefault((x,y),g); ln=lambda P:sum(m.n for p in P for m in shown(p))
        for _ in range(40):
            a=R.choice(list(S)); b=[p for p in S if p[0]==a[1]]
            if not b: continue
            b=R.choice(b); n['honest']+=1
            try: o=comp(S[a],S[b]); ok=vf(a[0],b[1],o) and not isinstance(o,M)
            except AssertionError: ok=False
            if not ok: n['fail']+=1; continue
            n['over']+=ln(o)>4*len(V)**2; n['maxratio']=max(n['maxratio'],round(ln(o)/len(V)**2,2))
            if (a[0],b[1]) not in S or ln(o)>=ln(S[a[0],b[1]]): S[a[0],b[1]]=o
LAM=4; V=[(0,0),(0,1)]; H=[(k,i) for k in range(1,K+1) for i in range(2)]
def part(a,b,top,l,lf=1,rt=1):   # malicious: arbitrary accepted subtrees with well-formed profiles, inner ranks <= top
    c=[x for x in V+H if rank(x)<=top]
    if l==0 or not(lf or rt): return M(a,b,pts([a]+[R.choice(c) for _ in range(R.randint(0,3) if R.random()<.4 else 0)]+[b]),2*l,1)
    m=[a]+[R.choice(c) for _ in range(R.randint(1,2))]+[b]
    return [part(m[i],m[i+1],top,l-1,lf and i==0,rt and i==len(m)-2) for i in range(len(m)-1)]
def sig(s,t):
    while 1:
        k=R.randint(0,K); u=sorted(R.sample(range(1,k),R.randint(0,max(0,k-1)))) if k>1 else []; d=sorted(R.sample(range(1,k),R.randint(0,max(0,k-1))),reverse=True) if k>1 else []
        b=[s]+[(j,R.randrange(2)) for j in u+([k]*R.randint(1,2) if k else [])+d]+[t]
        P=[part(x,y,min(rank(x),rank(y)),R.randint(0,LAM-1)) for x,y in zip(b,b[1:])]
        if vf(s,t,P): return P
for _ in range(int(sys.argv[4])):
    s,m,t=(R.choice(V) for _ in range(3)); n['comp']+=1
    try: o=comp(sig(s,m),sig(m,t)); n['fail']+=not vf(s,t,o); n['passes']+=isinstance(o,M)
    except (AssertionError,TypeError): n['fail']+=1
print(mutant,n,'joins, weight failures',W)
