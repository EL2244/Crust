# Small cases, enumerated: nonces on the ring come from an input, no second spend, the life of a version, state bounds,
# reuse of released statements. A violation stops the script at an assert. Rings of four groups try only the honest (tau, g),
# and the released statements come from 60 random scenarios.
from attacks import *
import collections, random
def ring():
    n=ok=0
    for c in (1,2,3,4):
        for sp in range(c):   # the one spend sits in cell sp; rho of each cell: own ground or a used one
            w=W((),C=1); N=twin1(w); good=w.P.rho(14,ncm(w.P,N))
            for o0 in (0,1):
                for bits in itertools.product(range(16),repeat=c):
                    if c==4 and any(b&8 for b in bits): continue
                    ov={j:dict(new=bool(b&1),clr=bool(b&2),rho=w.r if b&4 else good,tau=13 if b&8 else 14,g=w.g if b&8 else ncm(w.P,N)) for j,b in enumerate(bits)}
                    d=w.D([[('s',N)] if j==sp else [('o',5,0)] for j in range(c)],vb=N.v,ov=ov,o0=o0); n+=1
                    try: proofs(w.P,w.ch.anc[-1][0],d.form(w.ch,len(w.ch)))
                    except Refuse: continue
                    ok+=1; assert not any(b&4 for b in bits)
    print('ring: assignments',n,'accepted',ok,'with an ungrounded rho 0')
def twin1(w):
    N1,N2=w.give(w.ev,5),w.give(w.ev,6); d=w.D([[('s',N1)]],vb=5,tau=13); w.go(d); w.r=d.cells[0].rho; w.g=ncm(w.P,N1); return N2
def window():
    n=first=0
    for E in (1,2,3,4):
        for L in range(E):
            life={}; top=min(6*E+2,22)
            for i in range(2*E):
                w=W((),E=E,L=L,K=30); w.to(i); N=w.give(w.ev,5); base=w.ch; d1,d2=w.withdraw(N),w.withdraw(N); P=w.P
                for h1 in range(i+1,top):
                    c1=base.to(h1)
                    for l1 in range(i+1,h1+1):
                        f1=d1.form(c1,l1)
                        try: c=c1.apply([f1])
                        except Refuse: assert h1>=(P.ep(l1)+2)*E; continue
                        assert h1<(P.ep(l1)+2)*E; first+=1
                        if i==0: life[l1]=life.get(l1,0)+1
                        if h1>3*E+1: continue
                        for h2 in range(h1,top):
                            c2=c1 if h2==h1 else c.to(h2); c=c if h2==h1 else c2
                            for l2 in range(i+1,h2+1):
                                for e in {P.ep(l2),h2//E,max(h2//E-1,0)}:
                                    f=d2.form(c2,l2,e=e); a=f.VW[0].pos[0]; eh=P.ep(l2); miss=[g for g in range(i//E,e) if g not in a.reads]
                                    alts=[None]+[c2.gapread(u,eh,k) for u in range(eh) for k in range(len(c2.F.get(u,()))+1)] if miss and h2//E-1<=e==eh else [None]
                                    for r in alts:
                                        if r: a.reads[miss[0]]=r
                                        n+=1
                                        try: c2.apply([f1,f] if h2==h1 else [f])
                                        except Refuse: continue
                                        raise SystemExit('double spend %s'%((E,L,i,l1,h1,l2,h2,e),))
            v=[x for l,x in life.items() if L<l and (W((),E=E,L=L).P.ep(l)+2)*E<=top]; assert (min(v),max(v))==(E-L,2*E-L-1); print('E',E,'L',L,'life from',min(v),'to',max(v))
    print('window: first spends',first,'second spends tried',n,'accepted 0')
def state():
    for E in (1,2,3,4):
        for L in range(E):
            w=W((),E=E,L=L); p=Pruned(w.P); mw=ma=0
            for h in range(6*E):
                f=w.D([[('o',5,1)]],vb=-1,id=w.nid()).form(w.ch,h); mw,ma=max(mw,len(p.old)+len(p.cur)),max(ma,len(p.anc)); w.mine(f); p=p.apply([f]); assert p.anc[h+1]==w.ch.anc[-1][0]
            assert (mw,ma)==(2*E-1,2*E),(E,L,mw,ma)
    print('state: words 2E-1 a filed action a block and anchors 2E are reached, never passed')
def releases():
    n=m=0
    for seed in range(60):
        R=random.Random(seed); w=W((),C=1,E=2,salt=seed); ns=[w.give(w.al,5) for _ in range(3)]; w.to(8); P=w.P; rel=[]; RV=set(); RS=set()
        pls=[w.al.plan([(0,N) for N in I],[(w.bo.pk(0),1)]*k,(w.al.pk(0),5*len(I)-k,2),memo=R.randint(0,1),z=R.choice([1,2])) for I,k in [(R.sample(ns,R.randint(1,2)),R.randint(0,1)) for _ in range(3)]]
        inst=lambda f,j:(w.ch.anc[f.l][0],f.e,f.id,f.As[j-1],f.As[j],f.pairs[j],j==0,j==len(f.As)-1,f.vb if j==0 else 0,(f.fee,f.cmx) if j==len(f.As)-1 else 0)
        for _ in range(7):
            f=w.al.prove(R.choice(pls),w.ch,R.randint(4,8),R.randint(0,2)); rel.append((P.tx(f),)+tuple(inst(f,j) for j in range(f.n)))
            for j in range(f.n): RV.add(inst(f,j)); RS.add((f.As[j],j,P.tx(f)))
        for c in (1,2,3):
            for t in itertools.product(RV,repeat=c):
                n+=1
                if all(x[:3]==t[0][:3] and x[3]==t[j-1][4] and x[6:8]==(j==0,j==c-1) for j,x in enumerate(t)):
                    for memo in (0,1):
                        tx=P.tx(Rec(n=c,vb=t[0][8],id=0,ext=0,memo=memo,As=[x[4] for x in t]))
                        if all((x[4],j,tx) in RS for j,x in enumerate(t)): m+=1; assert (tx,)+t in rel
    print('releases: tuples of released statements',n,'pass N5',m,'all are releases')
state(); releases(); ring(); window()
