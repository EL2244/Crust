#!/usr/bin/env python3
# Small model of eras and pruning (anchor l = state after l blocks; l <= t < l + La). part A window (exhaustive), B branch change, C forks + pruning, D names, E dial table, F moved births
# usage: eras.py A | B rule.. | C | D | E | F; rules of B: safe, and the mutants old, past, short, close, keep, undo
import itertools, random, sys
class P:
    def __init__(s,cuts,lag,La,mut=''): s.c=cuts; s.lag=lag; s.La=La; s.m=mut
    def era(s,t): return sum(1 for c in s.c[1:] if c<=t)
    def ix(s,l): return s.era(max(l-s.lag,0))
    def p(s,l):
        c=s.c[s.ix(l)+1]
        return (l+s.La-1>c) if s.m=='p>' else (l+s.La-1>=c)
    def last(s,f): return s.c[f+1]+s.lag+s.La-2-(1 if s.m=='drop1' else 0)   # last height at which F_f is held
def even(E,n): return [E*i for i in range(n)]
def accept(Q,tb,l,t,filed,held,pch=None,bch=None):
    # filed: list of (word era, set index, height); returns (set index, word) filed or None. One note; word = era number
    m=Q.m
    if not(tb<l<=t): return None
    if m!='nolife' and t>=l+Q.La: return None
    x=Q.ix(l); p=Q.p(l) if pch is None else pch; b=Q.era(tb) if bch is None else bch
    lo=b+(1 if m=='f>b' else 0); hi=x-(1 if m=='short' else 0)
    for f in range(lo,hi):      # root R_f = names in F_f known at anchor l
        if any(w==f and s==f and h<l for w,s,h in filed): return None
    if m!='no0' and held(x,t) and any(w==x and s==x for w,s,h in filed): return None
    if p and m!='no1' and held(x+1,t) and any(w==x+1 and s==x+1 for w,s,h in filed): return None
    y=Q.era(t)
    if m=='file0': return (x,x,t)
    if m=='file0y': return (x,y,t)
    d=min(y-x,1 if p else 0)    # a node that trusts the arithmetic files the last word shown
    return (x+d,x+d,t)
def partA(mut=''):
    tot=bad=stuck=rival=0
    for E in (2,3,4,5):
      for lag in range(0,E):
        for La in range(1,E-lag+1):
            lg,L=lag,La
            if mut=='lag-1': lg=lag-1
            if mut=='over': L=E-lag+2
            Q=P(even(E,9),lg,L,mut); N=4*E+2
            held=lambda f,t:t<=Q.last(f)
            rng=lambda t:range(max(0,t+1-(N if mut=='nolife' else L)),t+1)
            for tb in range(0,2*E):
              for t1 in range(tb+1,N):
                if accept(Q,tb,t1,t1,[],held) is None: stuck+=1
                sh=[set(range(Q.ix(l),Q.ix(l)+1+Q.p(l))) for l in rng(t1) if l>tb]
                if any(Q.era(t1) not in s for s in sh): rival+=1
                for l1 in rng(t1):
                  for p1 in ((0,1) if mut=='freep' else (None,)):
                    a=accept(Q,tb,l1,t1,[],held,p1)
                    if a is None: continue
                    for t2 in range(t1,N):
                      for l2 in rng(t2):
                        for p2 in ((0,1) if mut=='freep' else (None,)):
                          for b2 in (range(0,5) if mut=='freeb' else (None,)):
                            tot+=1
                            if accept(Q,tb,l2,t2,[a],held,p2,b2): bad+=1
    return tot,bad,stuck,rival
class Schedule:
    # branches (start, rules), as in Lemma B(b); cap = the largest lag plus the largest life
    def __init__(s,br,cap,mut):
        s.br=br; s.cap=cap; s.m=mut; s.now=[[q for h,q in br if h<=t][-1] for t in range(99)]
        for h,q in br: q.era=[q.era(t) for t in range(120)].__getitem__
        # the height at which tree f is fixed: by the rules of the next block, or (mutant) of the last one
        s.cl=[next((t for t in range(1,99) if s.at(t-(mut=='close')).era(t)>f),99) for f in range(30)]
    def at(s,t): return s.now[t]
    def drop(s,f,t):  # is F_f past its time at height t? The mutant reads the lag and life in force
        q=s.at(t); return q.era(t)>f and t>=q.c[f+1]+(q.lag+q.La if s.m=='keep' else s.cap)-1
    def tries(s,t):
        for h,q in s.br:
            if q is s.at(t) or (s.m=='old' and h<=t):
                for l in range(max(1,t-q.La+1),t+1): yield q,l
    def accept(s,q,tb,l,t,filed,held):
        x=q.ix(l); p=q.p(l)
        if not tb<l: return None
        for w,_,h in filed:
            if s.at(tb).era(tb)<=w<x and h<min(l,s.cl[w]) or x<=w<=x+p and held(w): return None
        f=x+min(max(s.at(t).era(t)-x,0),p); return (f,f,t)
def schedules(mut):
    for G,L in ((1,2),(2,1),(2,2),(0,3)):
      cap=G+L; T=[(g,l) for g in {0,G} for l in {1,L}]
      for E in (cap,cap+1) if mut!='short' else (1,):
        for H in range(E,2*E+1+4*(mut=='short')):
          for t0,t1,t2 in itertools.product(T,T,[None]+T):
            if sum(t0)>E: continue
            old=even(E,30); keep=[c for c in old if c<H]
            if mut=='past': keep=[0]+[c-1 for c in keep[1:]]
            for nxt in range(max(H,keep[-1]+cap),H+cap+2):
              new=keep+[nxt+(cap+1)*i for i in range(25)]; br=[(0,P(old,*t0)),(H,P(new,*t1))]
              if t2: k2=[c for c in new if c<H+1]; br.append((H+1,P(k2+[max(H+1,k2[-1]+cap)+cap*i for i in range(25)],*t2)))
              yield Schedule(br,cap,mut),H
def partB(mut):
    # all pairs of spends of one note across two or three branches; then random forks, a pruned validator against one that keeps everything
    S=list(schedules(mut)); tot=bad=stuck=0
    for s,H in S:
        N=H+2*s.cap+4; gone=[{f for f in range(14) for u in range(t+1) if s.drop(f,u)} for t in range(N)]
        for tb in (0,H-1):
          for t1 in range(tb+1,N):
            stuck+=s.accept(s.at(t1),tb,t1,t1,[],lambda f:True) is None
            for q1,l1 in s.tries(t1):
              a=s.accept(q1,tb,l1,t1,[],lambda f:True)
              if a:
                for t2 in range(max(t1,H),N):
                  for q2,l2 in s.tries(t2): tot+=1; bad+=bool(s.accept(q2,tb,l2,t2,[a],lambda f:f not in gone[t2]))
    R=random.Random(3); tries=diff=0; D=3
    for _ in range(3000):
        s,H=R.choice(S); ch=[[]]; top=0; gone=set()
        for step in range(50):
            d=R.randrange(1,D+1)
            if R.random()<.3 and len(ch)-d>=1 and len(ch)-d>top-D: ch=ch[:len(ch)-d]
            t=len(ch); blk=[]
            for n in range(4):
                q,l=R.choice(list(s.tries(t))); fl=[a for b in ch for k,a in b if k==n]
                v1=s.accept(q,0,l,t,fl,lambda f:f not in gone); v2=s.accept(q,0,l,t,fl,lambda f:True); tries+=1; diff+=(v1 is None)!=(v2 is None)
                if v1 and not fl and R.random()<.2: blk.append((n,v1))
            ch.append(blk); top=max(top,t); gone|={f for f in range(20) if t>=D and s.drop(f,t-D+1+(mut=='undo'))}
    return 'schedules %d pairs %d double spends %d stuck %d | forks: tries %d verdicts differ %d'%(len(S),tot,bad,stuck,tries,diff)
def partC(keep,runs=4000,seed=1):
    # node with undo depth D keeps dropped sets 'keep' blocks longer; verdicts against replay from genesis
    R=random.Random(seed); diff=dbl=tries=0; D=3
    for _ in range(runs):
        E=R.choice((4,5,6)); lag=R.randrange(0,3); La=R.randrange(1,E-lag+1); Q=P(even(E,40),lag,La)
        ch=[[]]; top=0; gone=set()           # ch[t] = list of (note,filing); notes 0..3 born in block 0
        for step in range(60):
            if R.random()<.3:
                d=R.randrange(1,D+1)
                if len(ch)-d>=1 and len(ch)-d>top-D: ch=ch[:len(ch)-d]
            t=len(ch); blk=[]
            for n in range(4):
                if R.random()<.5:
                    l=R.randrange(max(1,t-La+1),t+1); fl=[a for b in ch for (k,a) in b if k==n]
                    v1=accept(Q,0,l,t,fl,lambda f,t:f not in gone); v2=accept(Q,0,l,t,fl,lambda f,t:True); tries+=1
                    if (v1 is None)!=(v2 is None): diff+=1
                    if v1 and fl: dbl+=1
                    if v1 and not fl and R.random()<.3: blk.append((n,v1))
            ch.append(blk); top=max(top,t)
            for f in range(30):
                if t>=Q.last(f)+keep: gone.add(f)
    return tries,diff,dbl
def partF(twin,runs=4000,seed=2):
    # names read no place: births are undone and mined again in other blocks and eras; twin = a second leaf of one note is allowed
    R=random.Random(seed); diff=dbl=tries=mov=0; D=3
    for _ in range(runs):
        E=R.choice((4,5,6)); lag=R.randrange(0,3); La=R.randrange(1,E-lag+1); Q=P(even(E,40),lag,La)
        ch=[[]]; top=0; gone=set(); was={}
        for step in range(60):
            if R.random()<.3:
                d=R.randrange(1,D+1)
                if len(ch)-d>=1 and len(ch)-d>top-D: ch=ch[:len(ch)-d]
            t=len(ch); blk=[]
            for n in range(6):
                bs=[i for i,b in enumerate(ch) if (n,'b') in b]
                if (not bs or twin) and R.random()<.15: blk.append((n,'b')); mov+=was.get(n,Q.era(t))!=Q.era(t); was[n]=Q.era(t)
                if bs and R.random()<.5:
                    tb=R.choice(bs); l=R.randrange(max(1,t-La+1),t+1); fl=[a for b in ch for (k,a) in b if k==n and a!='b']
                    v1=accept(Q,tb,l,t,fl,lambda f,t:f not in gone); v2=accept(Q,tb,l,t,fl,lambda f,t:True); tries+=1
                    diff+=(v1 is None)!=(v2 is None); dbl+=bool(v1 and fl)
                    if v1 and not fl and R.random()<.3: blk.append((n,v1))
            ch.append(blk); top=max(top,t)
            for f in range(30):
                if t>=Q.last(f)+D: gone.add(f)
    return tries,diff,dbl,mov
def names(E,Z,g,n=6000,cap=3000):
    R=random.Random(2); out=[]
    for _ in range(n):
        u=R.randrange(E); t=u; hi=u//E+(u%E>=E-Z)
        while t-u<cap*1152:
            t2=t+int(g*(.75+.5*R.random()))
            if t2//E>hi: break
            t=t2; hi=max(hi,t//E+(t%E>=E-Z))
        out.append(((hi+1)*E-u)/1152)
    out.sort(); return round(sum(out)/n,1),round(out[n*9//10],1)
if __name__=='__main__':
    if len(sys.argv)<2 or sys.argv[1] not in tuple('ABCDEF'): sys.exit('usage: eras.py A | B RULE.. | C | D | E | F')
    w=sys.argv[1]
    if w=='A':
        for m in ('','p>','drop1','nolife','f>b','short','no0','no1','file0','file0y','lag-1','over','freep','freeb'): print('A',m or 'rule',partA(m),flush=True)
    if w=='B':
        for r in sys.argv[2:]: print('B',r,partB(r),flush=True)
    if w=='C':
        for k in (3,2,0): print('C keep',k,partC(k))
    if w=='F':
        for k in (0,1): print('F twin',k,'tries, differ, respends, births moved to another era',partF(k))
    if w=='D':
        for E,Z,nm in ((32768,4608,'2^15'),(32768,1536,'2^15 short'),(16384,4608,'2^14'),(8192,1536,'2^13 short')):
            print('D',nm,[(g,names(E,Z,int(g*1152))) for g in (1,3,5,7,14,28)])
    if w=='E':
        import math
        yr=365.25*1152
        for lg in (13,14,15,16):
            E=2**lg
            for La in (4096,1024):
                Z=La+512
                st=[(E+Z)*n*2*32/1e9 for n in (910,7500)]; mn=[(E/2+Z)*n*64/1e9 for n in (910,7500)]
                print('E 2^%d La %d era d %.1f names %.1f-%.1f mean %.1f pair %.1f%% +B %.1f peak GB %.2f %.1f mean %.2f %.1f'%(lg,La,E/1152,Z/1152,(E+Z)/1152,(E/2+Z)/1152,100*Z/E,64*Z/E,*st,*mn))
            d=lg+13      # depth of a file at 2^14 inputs a block
            rd=[int(y*yr//E) for y in (10,20,40)]
            print('   reads',rd,'dF',d,'dN',d+1,'calls n=2',[2*r*(d+3) for r in rd],'row B',128+64*d,'KB note-year',round((128+64*d)*yr/E/1e3,1),'file GB',[round(E*n*64/1e9,2) for n in (910,7500)],'Mcalls a cut',[round(E*n*2*2/3/1e6) for n in (910,7500)],'top bits 40y',math.ceil(math.log2(rd[2]+2)))
        for n in (910,7500): print('a year GB: names',yr*n*64/1e9,'cm',yr*n*114/1e9,'day MB',1152*n*64/1e6,1152*n*114/1e6,'static y10,40',10*yr*n*64/1e9,40*yr*n*64/1e9,'payments',yr*n)
