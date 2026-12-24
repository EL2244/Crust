# register_tests.py MUTANT TRIALS SEED : malicious states for registers.py. Plaintext; no encryption, PCD or hybrid.
import random,sys,itertools
src=open('registers.py').read()
MUT={'none':None,'nofill':("L[1] if x is None else x","x"),'noseen':("or x not in seen + [s, None]",""),'nook':("if not ok(last): return False","pass"),
 'notin':("(t in seen or t not in Q.H)","True"),'nolast':("and last in seen + [s, None]",""),'nomiss':("all(y == t1 or y not in Q.H for y, e, p in Y[2])","True"),'notail':("or (u in Q.H and x != u)",""),'nos1':("or (has and s1 != x)","")}
class Qy:
    def __init__(z,cuts,H): z.cuts,z.H=cuts,H
def load(m,c):
    s=src
    if MUT[m]: assert s.count(MUT[m][0])==1,m; s=s.replace(*MUT[m])
    g={'c':c,'valid':lambda u,v,d:d==1}; exec(s,g); return g
def run(m,T,seed):
    R=random.Random(seed); n=dict(close=0,cf=0,step=0,sf=0,end=0,ef=0,edge=0,gf=0)
    for _ in range(T):
        N=R.randint(2,4); c=R.randint(2,3); g=load(m,c); V=range(N); sub=lambda A,p:{v for v in A if R.random()<p}
        j=R.randint(0,1); cuts=[(sub(V,.3),sub(V,.3)) for _ in range(j)]; H=sub(V,.6) if R.random()<.8 else set(V)
        Q=Qy(cuts,H); Q1=Qy(cuts+[(sub(H,.5),sub(H,.4))],sub(V,.8))
        nm=lambda:R.choice(list(V)+[None])
        def rs(Qq,s,t,pre=None):   # malicious state
            cut=list(pre or []); a,b=(cut[-1][2:] if cut else (s,t))
            for al,be in Qq.cuts[len(cut):]:
                has=bool(al) and R.random()<.4; cl=bool(be) and R.random()<.4
                a=R.choice(sorted(al)) if has else a; b=R.choice(sorted(be)) if cl else b; cut.append((cl,has,a,b))
            ys=R.sample(sorted(Qq.H),R.randint(0,min(c,len(Qq.H))))
            l=[]
            for y in ys:
                u=R.choice(V); l.append((y,(u,y,1),u if u in Qq.H and R.random()<.9 else nm()))
            return cut,nm(),l
        def pair(s,t):
            for _ in range(60):
                X=rs(Q,s,t)
                if not g['one'](Q,s,t,X): continue
                for _ in range(25):
                    Y=rs(Q1,s,t,X[0])
                    if g['one'](Q1,s,t,Y) and g['two'](Q,Q1,X,Y): return X,Y
        test=lambda s,t,X,Y: g['one'](Q,s,t,X) and g['one'](Q1,s,t,Y) and g['two'](Q,Q1,X,Y)
        e=g['edge'](Q1,0,0,1); assert not g['one'](Q1,0,0,(e[0][:-1],*e[1:]))   # a state that lacks a cut
        for u in V:
            for v in V: n['edge']+=1; n['gf']+=not test(u,v,g['edge'](Q,u,v,1),g['edge'](Q1,u,v,1))
        for _ in range(6):
            s,mm,t=(R.choice(V) for _ in range(3)); A,B=pair(s,mm),pair(mm,t)
            if not A or not B: continue
            n['close']+=1; n['cf']+=not test(s,t,g['join'](A[0],B[0]),g['join'](A[1],B[1]))
            X,Y=A; t=mm
            for k in range(1<<N):   # every cut S
                S={v for v in V if k>>v&1}; In=lambda v:v in S or v==s
                ends=lambda Z:(Z[0][-1][2:] if Z[0] else (s,t))
                E=lambda Z:In(ends(Z)[0]) and ends(Z)[1] not in S and (len(Z[2])<c or any(y not in S for y,e,x in Z[2]))
                if t in S or not E(X): continue
                o=[(y,e,x) for y,e,x in X[2] if y not in S]; y,x=(o[0][0],o[0][2]) if o else (None,X[1])
                if len(H)==N: n['end']+=1; n['ef']+=not(o and In(o[0][1][0]))
                al,be=Q1.cuts[j]
                if (x is None or x in al) and [z for z,e,p in X[2] if z in be]==([y] if o else []):
                    n['step']+=1; n['sf']+=not(E(Y) or len([z for z,e,p in Y[2] if z not in H])>=c-1)
    return n
print(sys.argv[1],sys.argv[3],run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3])))
