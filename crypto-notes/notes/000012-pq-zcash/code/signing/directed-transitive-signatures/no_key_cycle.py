# no_key_cycle.py MUTANT ROUNDS SEED : plaintext toy: tapes by cases of the tape step (malicious choices), rows abstract (ends, profile, weight; pass past WM), key order asserted
import random,sys
mutant=sys.argv[1]; R=random.Random(int(sys.argv[3])); K=2; TL=2; GM=3; WM=3; H=6   # ranks 1..K, TL digits, counter max GM, (2TL+1)WM<2^(H-1)
G0=2; U=('u',0); rank=lambda v:v[0]
def piece(a,b): return ('r',0,a,b,tuple((next((x for x in (a,b) if rank(x)>=k),None),next((x for x in (b,a) if rank(x)>=k),None)) for k in range(1,K+1)),1)
def seq(w): return tuple((next((x for x in w if rank(x)>=k),None),next((x for x in w[::-1] if rank(x)>=k),None)) for k in range(1,K+1))
def wf(x): return x[4]==seq([x[2]]+[p[0] for p in x[4] if p[0]]+[p[1] for p in x[4][::-1] if p[1]]+[x[3]])
def odd():   # a proved message with an arbitrary table: a row only if well formed
    a,b=R.choice(VS+HB),R.choice(VS+HB); p=[list(q) for q in seq([a]+[R.choice(HB) for _ in range(R.randint(0,2))]+[b])]
    if R.random()<.5: p[R.randrange(K)][R.randrange(2)]=R.choice(VS+HB+[None])
    x=('r',0,a,b,tuple(map(tuple,p)),1); return x if wf(x) else ('j',0)
def mt(x,y): return x[3]==y[2] and all(not(x[4][k-1][1] and x[4][k-1][1]==y[4][k-1][0]) for k in range(rank(x[3])+1,K+1))
def glue(x,y): return ('r',0,x[2],y[3],tuple((p[0] or q[0],q[1] or p[1]) for p,q in zip(x[4],y[4])),x[5]+y[5])
def mul(x,y):
    t=x[1] or y[1]
    if x[0]=='u': return (y[0],t)+y[2:]
    if y[0]=='u': return (x[0],t)+x[2:]
    if x[0]!='r' or y[0]!='r' or not mt(x,y): return ('j',t)
    z=glue(x,y); w=z[5]+(R.random()<.2)
    return ('j',1) if w>WM else ('r',t)+z[2:5]+(w,)
def prod(l):
    z=U
    for x in l: z=mul(z,x)
    return z
def sound(l):
    l=[x for x in l if x[0]!='u']
    if not l or any(x[0]!='r' for x in l): return None
    z=l[0]
    for x in l[1:]:
        if not mt(z,x): return None
        z=glue(z,x)
    return z
# tape=(gam,[pairs],top,void); P uses left, S right
pm=lambda a,b:(mul(a[0],b[0]),mul(b[1],a[1])); tk=lambda p:p[0][1] or p[1][1]
cur=lambda t:t[0]==G0 or any(tk(e) for e in t[1]); holds=lambda t:cur(t) or t[2][1]; lat=lambda t:cur(t) or (t[2][1] and t[0]<G0)
fresh=lambda e,v=0:(0,[(U,U)]*TL,e,v); lst=lambda t:[e[0] for e in t[1]]+[t[2]]+[e[1] for e in t[1][::-1]]
def step(t,e):
    if t[0]==G0: e=(mul(('u',1),e[0]),e[1])
    wrap=t[0]==GM and R.random()<.7; i=TL-1 if wrap else R.randrange(TL)
    for x in t[1][:i+1]: e=pm(e,x)
    if wrap: return (0,[(U,U)]*TL,mul(e[0],e[1]),0)
    return (R.choice([0,t[0],t[0],min(GM,t[0]+1)]) if R.random()<.25 else min(t[0],G0-1) if t[0]<G0 else t[0],[(U,U)]*i+[e]+t[1][i+1:],t[2],t[3])
ht=lambda Y:next((g for g in range(H) if holds(Y[g]) or not Y[g][3]),H)
tidy=lambda Y:all(Y[g][0]<G0 for g in range(ht(Y))) and (ht(Y)==H or lat(Y[ht(Y)]) or Y[ht(Y)][0]<G0)
NC=3*K+2; isY=lambda c:c%3==0
clat=lambda c,x:(tidy(x) and ht(x)<H and lat(x[ht(x)])) if isY(c) else lat(x)
chold=lambda c,x:(ht(x)<H and holds(x[ht(x)])) if isY(c) else holds(x)
def above(z,k): return {x for p in z[4][k:] for x in p if x}
class V:   # parse, reading only components below lim
    def __init__(z,m,lim): z.m,z.lim=m,lim
    def c(z,i): assert i<z.lim,'order'; return z.m[2][i]
    def ends(z,k):   # None if level k is not reached
        if k==0: return z.m[0],z.m[1]
        e=z.ends(k-1)
        if e is None or z.short(k-1): return None
        f,l=e
        if rank(f)<=k-1: s=sound(lst(z.c(3*k-2))); f=s[3] if s else (0,0)
        if rank(l)<=k-1: s=sound(lst(z.c(3*k-1))); l=s[2] if s else (0,1)
        return f,l
    def empty(z,k): f,l=z.ends(k); return k>0 and f==l
    def short(z,k):
        f,l=z.ends(k)
        if z.empty(k): return rank(f)<=k
        Y=z.c(3*k); g=ht(Y)
        if g==H: return False
        s=sound(lst(Y[g])); return bool(s) and s[2]==f and s[3]==l and not above(s,k) and (s[5]>=2**g or mutant=='noweight')
    def used(z,c):
        k=c//3; e=z.ends(k)
        if e is None or z.empty(k): return False
        return isY(c) or (not z.short(k) and rank(e[c%3-1])<=k)
    def val(z,c): x=z.c(c); return (prod(lst(x[ht(x)] if isY(c) else x)) if z.used(c) else U)
def good(m):
    v=V(m,NC)
    for c in range(NC):
        if clat(c,m[2][c]): return True
        if v.used(c):
            x=m[2][c]; k=c//3
            if isY(c):
                if not tidy(x): return False
            else:
                s=sound(lst(x)); near,far=((2,3) if c%3==1 else (3,2))
                if x[0]>=G0 or not s or s[near]!=v.ends(k)[c%3-1] or rank(s[far])<=k or s[4][k:]!=seq([s[far]])[k:]: return False
    return True
def J(a,b,k):
    if a.ends(k)[1]==b.ends(k)[0] and (k==0 or mutant!='nodrop'): return U
    return prod([a.val(3*k-1),J(a,b,k-1),b.val(3*k-2)])
def stack(X,j,Y):
    out=[]; g=[ht(X) if X else -1,ht(Y) if Y else -1]
    for s in range(H):
        d=lambda i,Z:U if not Z else prod(lst(Z[g[i]]))
        if g[0]>=s and g[1]>=s: out.append(fresh(U,1))
        elif g[0]>=s: out.append(step(X[s],(U,mul(j,d(1,Y)))))
        elif g[1]>=s: out.append(step(Y[s],(mul(d(0,X),j),U)))
        else: out.append(fresh(prod([d(0,X),j,d(1,Y)])))
    return out
def merge(L,Rr):
    out=[]
    for c in range(NC):
        a,b=V(L,c),V(Rr,c); k=c//3; F=lambda e:[fresh(e) for _ in range(H)] if isY(c) else fresh(e)
        if mutant!='norule' and any(chold(i,z.c(i)) and (mutant!='usedonly' or z.used(i)) for z in (a,b) for i in range(c)): out.append(F(('u',1))); continue
        ra,rb=a.ends(k) is not None,b.ends(k) is not None
        if isY(c):
            m=lambda z,r,M:M[2][c] if r and (z.used(c) or mutant=='nomask') else None
            out.append(stack(m(a,ra,L),J(a,b,k) if ra and rb else U,m(b,rb,Rr))); continue
        n,f,N,Fm,rn,rf=(a,b,L,Rr,ra,rb) if c%3==1 else (b,a,Rr,L,rb,ra)   # near input first
        if rn and not n.short(k): out.append(step(N[2][c],(U,U)) if n.used(c) else F(U))
        elif rf and not f.short(k):
            e=U if not rn else (mul(n.val(3*k),J(a,b,k)) if c%3==1 else mul(J(a,b,k),n.val(3*k)))
            out.append(step(Fm[2][c],(e,U) if c%3==1 else (U,e)) if f.used(c) else F(e))
        else: out.append(F(U))
    return (L[0],Rr[1],out)
VS=[(0,i) for i in range(3)]; HB=[(k,i) for k in range(1,K+1) for i in range(2)]
def src(s,t):
    c=[[fresh(U) for _ in range(H)] if isY(i) else fresh(U) for i in range(NC)]
    if R.random()<.35: c[0]=[fresh(piece(s,t)) for _ in range(H)]
    else: v=R.choice(HB); c[1],c[2]=fresh(piece(s,v)),fresh(piece(v,t))
    return (s,t,c)
def re():
    x=R.random()
    return U if x<.5 else ('u',1) if x<.56 else ('j',0) if x<.6 else odd() if x<.8 else piece(R.choice(VS+HB),R.choice(VS+HB))
rt=lambda:(R.choice([0,0,1,1,G0,GM]),[(re(),re()) if R.random()<.3 else (U,U) for _ in range(TL)],re(),R.random()<.5)
def mut(m,pool):
    c=list(m[2])
    for _ in range(R.randint(1,4)):
        i=R.choice([0,0,3,R.randrange(NC),R.randrange(NC),R.randrange(NC)]); x=R.random()
        if x<.3: c[i]=R.choice(pool)[2][i]
        elif not isY(i): c[i]=rt()
        elif x<.7: g=R.choice([0,1,2,H-1,H-1,H-1,H]); y=c[i][min(ht(c[i]),H-1)]; c[i]=[fresh(U,1)]*g+([y]+[rt() for _ in range(H-g-1)] if g<H else [])
        else: c[i]=list(c[i]); c[i][R.randrange(H)]=rt()
    return (m[0],m[1],c)
def top(m):   # an unlatched good message chains from s to t
    v=V(m,NC); P=[];S=[];k=0
    while not v.short(k):
        if v.used(3*k+1): P+=lst(m[2][3*k+1])
        if v.used(3*k+2): S=lst(m[2][3*k+2])+S
        k+=1
    Y=m[2][3*k]; l=[x for x in P+(lst(Y[ht(Y)]) if v.used(3*k) else [])+S if x[0]!='u']
    return l and l[0][2]==m[0] and l[-1][3]==m[1] and all(p[3]==q[2] for p,q in zip(l,l[1:]))
n=dict(merges=0,fail=0,inlat=0,outlat=0,tops=0,topfail=0,deep=0)
first=lambda m:next((c for c in range(NC) if clat(c,m[2][c])),NC)
for _ in range(int(sys.argv[2])):
    pool=[src(s,t) for s in VS for t in VS for _ in range(2)]; assert all(good(m) for m in pool)
    for _ in range(120):
        L=R.choice(pool); Rr=R.choice([m for m in pool if m[0]==L[1]])
        ins=[]
        for m in (L,Rr):
            if R.random()<.5:
                for _ in range(8):
                    x=mut(m,pool)
                    if good(x): m=x; break
            ins.append(m)
        o=merge(*ins); n['merges']+=1; n['inlat']+=min(map(first,ins))<NC
        if not good(o): n['fail']+=1; continue
        if first(o)<NC: n['outlat']+=1
        else:
            n['tops']+=1; n['topfail']+=not top(o); n['deep']+=V(o,NC).used(3*K)
        if first(o)>R.choice([2,5,NC-1,NC-1,NC-1]): pool.append(o)
print(mutant,n)
