# anchors.py SEED GRAPHS [CONTROL] : plaintext. Anchor merges with key order and format asserted; the walks so built, with one edge out of the set, then test the rounds of the landmark argument on registers.py, aim condition granted
import random,sys
mutant=sys.argv[3] if len(sys.argv)>3 else ''   # controls nocopy, low: the first broken assertion is reported
R=random.Random(int(sys.argv[1])); c=6; g={'c':c,'valid':lambda u,v,d:True}; exec(open('registers.py').read(),g)
edge,join,one,two=g['edge'],g['join'],g['one'],g['two']; rk=lambda t:(t&-t).bit_length()
class Qy:
    def __init__(z,cuts,H): z.cuts,z.H=cuts,H
class Seg:
    def __init__(z,a,b,key,kids): z.a,z.b,z.key,z.kids=a,b,key,kids; z.n=sum(k.n for k in kids) if kids else 1
def fold(ks,key):
    assert all(k.key<key for k in ks) and all(p.b==q.a for p,q in zip(ks,ks[1:])); return Seg(ks[0].a,ks[-1].b,key,ks)
def comp(L,Rr):
    s,m,v,a,F,b,B=L; _,t,u,a2,F2,b2,B2=Rr
    if v==u and mutant!='nocopy': return (s,t,v,a,F,b2,B2)
    if (v>u)!=(mutant=='low'): i=rk(b+1); k=len(B)-i+1; return (s,t,v,a,F,b+1,B[:k]+[fold(B[k:]+F2+B2,(v,i))])
    i=rk(a2+1); return (s,t,u,a2+1,[fold(F+B+F2[:i-1],(u,i))]+F2[i-1:],b2,B2)
def st(z,Q,M):
    if id(z) not in M:
        if not z.kids: M[id(z)]=edge(Q,z.a,z.b,0)
        else:
            x=st(z.kids[0],Q,M)
            for k in z.kids[1:]: x=join(x,st(k,Q,M))
            M[id(z)]=x
    return M[id(z)]
out=dict(merges=0,tops=0,found=0,miss=0,start=0,fail=0,maxlen=0); sys.setrecursionlimit(100000)
for _ in range(int(sys.argv[2])):
    n=16; S=set(R.sample(range(n),8)); O=[v for v in range(n) if v not in S]
    E=[(x,y) for x in range(n) for y in range(n) if (x not in S or y in S) and R.random()<.5]+[(R.choice(sorted(S)),R.choice(O))]
    pre=list(range(len(E))); R.shuffle(pre)   # tag = (prefix, head), one for each edge
    P={e:(e[0],e[1],(g_,e[1]),1,[Seg(e[0],e[1],((g_,e[1]),1),[])],0,[]) for e,g_ in zip(E,pre)}
    ln=lambda o:sum(z.n for z in o[4]+o[6])
    for stp in range(2500):   # pump: low anchors first, keep the longer object
        k=8+stp*len(E)//2500; C=[p for p in P if P[p][2][0]<k]
        if not C: continue
        a=R.choice(C); b=[p for p in C if p[0]==a[1]]
        if b:
            o=comp(P[a],P[R.choice(b)]); out['merges']+=1; z=o[4]+o[6]; bits=lambda x:[i+1 for i in range(x.bit_length()) if x>>i&1]
            assert z[0].a==o[0] and z[-1].b==o[1] and o[4][-1].b==o[2][1] and all(p.b==q.a for p,q in zip(z,z[1:])) and [s_.key for s_ in z]==[(o[2],i) for i in bits(o[3])+bits(o[5])[::-1]]
            if o[:2] not in P or ln(o)>=ln(P[o[:2]]): P[o[:2]]=o
    for (s,t),o in P.items():
        if s not in S or t in S: continue
        out['tops']+=1; out['maxlen']=max(out['maxlen'],ln(o)); top=Seg(s,t,None,o[4]+o[6]); r=2
        h={(i,l):{v for v in range(n) if R.random()<.3} for i in range(1,2*r+2) for l in range(1,r+1)}
        T=lambda i,j:{v for v in range(n) if i and all(v in h[i,l] for l in range(j+1,r+1))}
        I=set(range(1,2*r+2)); H=lambda j:set().union(*[T(i,j) for i in I]); Q=Qy([],H(0)); X=st(top,Q,{}); res='found'
        for j in range(r+1):
            o_=[(y,e,x) for y,e,x in X[2] if y not in S]
            if not one(Q,s,t,X): res='fail'; break
            if len(X[2])==c and not o_: res='start' if j==0 else ('miss' if len([y for y,e,x in X[2] if y not in Hold])>=c-1 else 'fail'); break
            if j==r: res='found' if o_ and o_[0][1][:2]==E[-1] else 'fail'; break
            y,x=(o_[0][0],o_[0][2]) if o_ else (None,X[1]); ft=lambda v:0 if v is None else min(i for i in I if v in T(i,j))
            a,b=ft(x),ft(y); be={v for v in T(b,j) if v==y or (v not in [z for z,e,p in X[2]] and R.random()<.3)}
            Hold=Q.H; al=T(a,j); I=I-{a,b}; Q1=Qy(Q.cuts+[(al,be)],H(j+1)); Y=st(top,Q1,{})
            if not two(Q,Q1,X,Y): res='fail'; break
            Q,X=Q1,Y
        out[res]+=1
print(out)
