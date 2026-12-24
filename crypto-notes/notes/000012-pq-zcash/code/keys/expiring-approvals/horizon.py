# Last execution of a set of approvals, and exclusion by the retry test, on random block trees; each named flag deletes or weakens a rule, as a control.
import multiprocessing as mp
from tree_model import *
def horizon(p,N,mut):
    n=bad=run=lng=badl=0
    for seed in range(N):
        r=random.Random(seed); w=World(p,r,()); t=r.choice([1,1,2,3]); tip=w.best
        for _ in range(r.randint(p.P,3*p.P)): tip=w.mine(tip)
        sig=[]; bound=-1; lastT=0; corrupt=r.random()<.3 and t>1
        for _ in range(r.randint(1,t+2)):
            for _ in range(r.randint(0,p.P//2)):
                tip=w.mine(tip if r.random()>.1*6/p.G else tip.anc[max(0,tip.h-r.randint(1,p.G))])
            c=r.random()<.5; q=p.P if c else p.g; x=r.random(); top=max(b.h for b in w.blocks)
            if x<.5: hh=q*((tip.h-(p.depth-1))//q); tg=tip.anc[max(hh,0)]      # honest host
            elif x<.75: hh=q*(tip.h//q); tg=tip.anc[hh]                     # lying: shallow block
            else: hh=q*(top//q+r.randint(1,4)); tg=None                     # lying: post-dates, guesses hash
            if hh<0: continue
            sig.append((r.randint(1,t),int(c),hh,tg)); lastT=top
            if not c and tg is not None: bound=max(bound,hh+p.g+p.G)
        lb=p.P*(lastT//p.P)+2*p.P-p.g+p.G
        n+=1; last=lastc=-1
        for B in {tip,w.best,r.choice(w.blocks),r.choice(w.blocks)}:
            C=B
            while C.h<lastT+7*p.P+p.G: C=w.mine(C)
            for h in range(0,C.h-p.G,p.g):
                if h+p.G<=B.h: continue
                e=p.P*(h//p.P); S={0:[h,h-p.g]+([h-2*p.g] if 'third' in mut else []),1:[e,e-p.P]}
                ok=lambda s,cl: s[2] in S[cl] and ('nohash' in mut or (s[3] is not None and C.anc[s[2]] is s[3]))
                sh={s[0] for s in sig if ok(s,s[1]) and (s[1]==0 or 'nocls' in mut)}
                if 'xcls' in mut: sh|={s[0] for s in sig if s[1]==1 and ok(s,0)}
                al=sh|{s[0] for s in sig if ok(s,s[1])}
                if len(al)>=t and (sh or 'noquick' in mut): last=max(last,h+p.G)
                if corrupt and len(al)>=t-1: lastc=max(lastc,h+p.G)   # member 0 is corrupt, signs cls0 at will
        run+=last>=0; bad+=last>bound; lng+=lastc>=0; badl+=lastc>lb
    return 'sets %d executable %d late %d | with corrupt member executable %d past long horizon %d'%(n,run,bad,lng,badl)
def exclusion(p,N,mut):
    n=d=0; why=[0,0,0]
    for seed in range(N):
        w,tip,a=world(p,seed,mut); r=w.r
        t1=build(w,view(w,tip),'X',r.choice([2,4,10]),[])
        if not t1: continue
        tip=steps(w,r.randint(0,p.G+3*p.g+p.depth),*a); V=view(w,tip)
        h2=p.g*((V.h-(p.depth-1))//p.g)
        if h2<0 or t1.id in V.ex: continue
        A=V if 'attip' in mut else V.anc[h2]
        c=[A.h>=t1.h0+p.G+(0 if 'short' in mut else p.g), any(i in A.spent for i in t1.ins),
           (A.h>=t1.h0 and A.anc[t1.h0] is not t1.tag) or ('noheight' in mut and A.h<t1.h0)]
        if not any(c): continue
        t2=build(w,V,'X',4,[],avoid=set(t1.ins))
        if not t2: continue
        n+=1; d+=w.both(t1,t2)
        for j in range(3): why[j]+=c[j]
    return 'retries %d (expired %d, input spent %d, block gone %d) double %d'%(n,*why,d)
J=[]
for m in ['','noquick','nohash','third','nocls','xcls']: J.append(('horizon small '+m,horizon,(SMALL,6000,(m,))))
for m in ['','noquick','nohash','third']: J.append(('horizon life48 '+m,horizon,(LIFE48,150,(m,))))
for m in ['','nohash','attip','short','noheight']:
    J.append(('exclusion small '+m,exclusion,(SMALL,20000,(m,)))); J.append(('exclusion life48 '+m,exclusion,(LIFE48,1500,(m,))))
def go(j): return j[0].strip()+': '+j[1](*j[2])
if __name__=='__main__':
    with mp.Pool() as Q:
        for l in Q.imap(go,J): print(l,flush=True)
