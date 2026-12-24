# aimed scripts for the privacy game: live objects at one tip, every pair united; twins by Take; keepers; forks; repeats
from privacy import *
import privacy
class ZObjects(Z):
    def plain(s,t,A,i,n,coins=0,to=()):
        R=s.R; ti=list(t.utxo.items())[:coins]; tot=s.nt[i]['v']+sum(v[1] for _,v in ti)-sum(v for _,v in to); n=max(n,2*A.t-1); br=t.rules.index(rule(t,t.t)); x,o=s.string()
        op=s.nt[i]['ro'] and s.am[s.nt[i]['a']]['bl'] and R.random()<.6; mk=dict(open=op,nk=False,bl=False,rcm=[s.o(),o or s.o()]+[False]*n)
        I_=Int(A,'pA',n,(i,),((x,1,('a','b')),),tuple(range(A.t)),('b0',)*3,op,sum(v for _,v in to)-sum(v[1] for _,v in ti),0,(tuple(k+(v[2],) for k,v in ti),tuple(to)) if ti or to else None,tuple(v[:2] for _,v in ti),tot-1,min(tot-1,5*n+6),40)
        p=s.do('Plan',I_,br,0,0,mk)
        if p is not None: s.pl[p]=(I_,mk,br,0,0); s.am['c',p]=mk
        return p
    def rel(s,p,t,to,l=None,fr=0):
        y=s.do('Release',p,t,t.t if l is None else l,s.pl[p][0].cap,0,fr,(0,)*9,True,to)
        if y is not None and to=='z': s.told.add(p); s.hp[y.forms[0][1].a]=p; y=s.got(y)
        return y
    def run(s,N):
        R=s.R; Z.run(s,R.choice([0,0,15])); s.post(s.tips[-1],EMPTY,-1); s.post(s.tips[-1],EMPTY,-1); t=s.tips[-1]; r=rule(t,t.t)
        c=[(A,x[1]) for A in s.A for x in s.scan(t,A,'b0') if x[5] and x[3]>36 and x[1] in s.nt]; R.shuffle(c)
        if len(c)<4: return
        P=[p for p in (s.plain(t,A,i,R.choice([2,2,3,5])) for A,i in c[:4]) if p is not None]; hs=[h for h in (s.rel(p,t,'c') for p in P) if h is not None]
        for A,i in c[4:6]:
            p=s.plain(t,A,i,R.choice([2,6]),2*(A.t==1))
            if p is not None:
                s.rel(p,t,'z'); I_,mk,b,bu,fr=s.pl[p]
                if I_.cv: q=s.do('Plan',I_._replace(cv=((s.zk,I_.cv[0][1]+1),(s.zk,I_.cv[1][1]-1))),b,bu,fr,mk); s.pl.setdefault(q,s.pl[p]); s.am.setdefault(('c',q),mk); s.rel(q,t,'z')
                s.rel(p,t,'z',t.t-1); s.rel(p,s.tips[-2],'z',t.t-1)
        if len(hs)<3: return
        K=step(r,idx(r,t.t)) or 6; full=lambda h,K=K: (lambda m:(K,3,list(range(min(m,3)))+[None]*(3-m)))(s.W.ntops(h)); out=[]
        def mg(H_,pg=0,dp=1,kp=None,K=K):
            s.kk=kp; s.dp=dp; x=s.do('Merge',H_,[full(h,K) for h in H_],pg,dp,None if kp is None else s.keeper,t) if None not in H_ else None
            out.extend(x or []); return x or [None]*len(H_)
        def twin(h): return None if h is None else s.do('Take',s.got(s.do('Publish',h)),t)
        j=s.do('Join',hs[0],hs[1],t); again=[s.rel(P[0],t,'c'),s.rel(P[0],t,'c',fr=1)]; j2=s.do('Join',R.choice(again),hs[1],t)
        if r.stage=='Q' or j is None or j2 is None:
            for h in hs+again:
                a=s.do('Cut',h,[0],t); b=s.do('Cut',R.choice([h,twin(h),again[0]]),[1,2],t)
                if a is not None and b is not None: x=s.do('Join',a,b,t); x is None or s.post(t,s.do('Publish',s.do('Seal',x,t)))
            return
        k=R.randrange(6); n2=mg([hs[2]])[0]
        if k==0: mg([j,n2]); mg([j2,twin(n2)]); mg([j2,n2])
        if k==1: mg([j,hs[2]]); mg([hs[2],j]); mg([j,j]); mg([j2,twin(hs[2])]); mg([j],K=r.Ks[-1]); mg([j]); mg([j],dp=2); mg([j],pg=1)
        if k==2: mg([j],kp=0); mg([j2],kp=0); mg([j],kp=1); mg([j],kp=2); mg([j2],kp=2); mg([j]); mg([j,n2],kp=0)
        if k==1:      # batch-mates that differ in type only
            s.kk=None; s.dp=1; a,b=[s.do('Merge',[j,hs[2]],[full(j),full(hs[2],x)],0,1,None,t) for x in (K,r.Ks[min(r.Ks.index(K)+1,len(r.Ks)-1)])]
            if a and b: x,y=s.do('Cut',a[0],[0],t),s.do('Cut',b[0],list(range(1,s.W.ntops(j))),t); out.clear(); x is None or y is None or mg([s.do('Join',x,y,t)])
        if k==3:      # one node twice under a top, cut both ways
            kp=R.choice([None,0]); a=mg([j],kp=kp)[0]
            if a is not None:
                x,y=s.do('Cut',a,[0],t),s.do('Cut',a if kp is None else mg([j],kp=3)[0],list(range(1,s.W.ntops(j))),t)
                if x is not None and y is not None: u=s.do('Join',x,y,t); mg([u]); mg([s.do('Join',y,x,t)])
        if k==4: a=mg([j])[0]; b=a is not None and s.do('Join',a,n2,t); b and mg([b]); c2=a is not None and s.do('Cut',a,[0],t); c2 and mg([s.do('Join',c2,twin(n2),t)]); c2 and mg([s.do('Join',c2,n2,t)])
        if k==5:
            a=mg([j])[0]; mg(mg([a])); x=twin(a); mg(mg([x])); mg(mg(mg([a])))
            b=mg([s.do('Join',mg([n2])[0],hs[0],t)])[0] if n2 is not None and s.W.ntops(hs[0])<3 else None      # a deep top cut both ways, one cut taken back
            if b is not None:
                m=s.W.ntops(hs[2]); x,y=twin(s.do('Cut',b,list(range(m)),t)),s.do('Cut',b,list(range(m,m+s.W.ntops(hs[0]))),t)
                if x is not None and y is not None:
                    for u,i in ((s.do('Join',x,y,t),0),(s.do('Join',y,x,t),1)): u is None or s.do('Merge',[u],[(K,1,[i])],0,0,None,t)
        cu=[x for h in out for x in (h,s.do('Cut',h,[0],t),s.do('Cut',h,[-1],t)) if x is not None]
        if R.random()<.3: s.post(s.tips[-2],None,-1); s.post(s.tips[-1],EMPTY,-1); t=R.choice(s.tips[-3:])
        pr=[(a,b) for a in cu for b in cu if a<b]; R.shuffle(pr); U=[x for a,b in pr[:60] for x in [s.do('Unite',a,b,t)] if x is not None]
        for h in R.sample(U+cu,min(3,len(U+cu))):
            x=s.do('Seal',h,t); x is None or s.post(t,s.do('Publish',x))
        for A in s.A: s.scan(s.tips[-1],A)
privacy.Z=ZObjects
def play(seed): return privacy.play(seed)
