# sampled passing register states on three vertices: joins, rounds and ends of the landmark argument
import itertools, random, sys
from types import SimpleNamespace as NS
c = 2
def valid(u,v,d): return d == 1
exec(open('../registers.py').read())
random.seed(7)
V = [0,1,2]
def subsets(X):
    X=list(X); return [frozenset(x for i,x in enumerate(X) if m>>i&1) for m in range(1<<len(X))]
ents = [(y,(u,y,1),x) for y in V for u in V for x in V+[None]]
lists = [[]]+[[e] for e in ents]+[[e,f] for e in ents for f in ents if e[0]!=f[0]]
cuts1 = [(cl,h,a,b) for cl in (False,True) for h in (False,True) for a in V for b in V]
def passing(Q,s,t):
    out=[]
    for cut in itertools.product(cuts1, repeat=len(Q.cuts)):
        cut=list(cut)
        # prefilter on the cut conditions
        s0,t0=s,t; ok=True
        for (al,be),(cl,has,s1,t1) in zip(Q.cuts,cut):
            if not (s1 in al if has else s1==s0) or not (t1 in be if cl else t1==t0): ok=False;break
            s0,t0=s1,t1
        if not ok: continue
        for last in V+[None]:
            for l in lists:
                X=(cut,last,l)
                if one(Q,s,t,X): out.append(X)
    return out
joins=fail=rounds=rfail=ends=efail=edges=0
for _ in range(90):
    j=random.choice([0,0,1])
    S_=subsets(V)
    cuts=[(random.choice(S_),random.choice(S_)) for _ in range(j)]
    H=random.choice(S_); al=random.choice(subsets(H)); be=random.choice(subsets(H)); H1=random.choice(S_)
    Q=NS(cuts=cuts,H=H); Q1=NS(cuts=cuts+[(al,be)],H=H1)
    P={}
    for s in V:
        for t in V:
            A=passing(Q,s,t); B=passing(Q1,s,t)
            random.shuffle(A); random.shuffle(B)
            pr=[]
            idx={}
            for Y in B[:600]: idx.setdefault(tuple(Y[0][:j]),[]).append(Y)
            for X in A[:150]:
                for Y in idx.get(tuple(X[0]),[])[:60]:
                    if two(Q,Q1,X,Y): pr.append((X,Y))
            random.shuffle(pr); P[s,t]=pr[:60]
            X=edge(Q,s,t,1);Y=edge(Q1,s,t,1); edges+=1
            assert one(Q,s,t,X) and one(Q1,s,t,Y) and two(Q,Q1,X,Y)
            # Round step for every S
            for (X,Y) in pr[:200]:
                for S in S_:
                    if t in S: continue
                    In=lambda v: v in S or v==s
                    sj,tj=(X[0][-1][2],X[0][-1][3]) if j else (s,t)
                    outs=[e for e in X[2] if e[0] not in S]
                    if not(In(sj) and tj not in S and (len(X[2])<c or outs)): continue
                    y,x=(outs[0][0],outs[0][2]) if outs else (None,X[1])
                    if H==frozenset(V):
                        ends+=1
                        if not(outs and outs[0][1][0]==x and In(x)): efail+=1
                    aim=(x in al if x is not None else not al) and ((y in be) if y is not None else not be) and all(e[0]==y or e[0] not in be for e in X[2])
                    if not aim: continue
                    rounds+=1
                    s1,t1=Y[0][j][2],Y[0][j][3]
                    E=In(s1) and t1 not in S and (len(Y[2])<c or any(e[0] not in S for e in Y[2]))
                    M=len(Y[2])==c and all(e[0] in H1 and (e[0]==t1 or e[0] not in H) for e in Y[2])
                    if not(E or M): rfail+=1
    for s in V:
        for m in V:
            for t in V:
                for (XL,YL) in P[s,m][:25]:
                    for (XR,YR) in P[m,t][:25]:
                        X=join(XL,XR);Y=join(YL,YR); joins+=1
                        if not(one(Q,s,t,X) and one(Q1,s,t,Y) and two(Q,Q1,X,Y)): fail+=1
print("joins",joins,"fail",fail,"rounds",rounds,"rfail",rfail,"ends",ends,"efail",efail,"edges",edges)
