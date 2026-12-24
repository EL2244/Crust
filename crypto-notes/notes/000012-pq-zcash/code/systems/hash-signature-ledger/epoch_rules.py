# With e <= ep(l) and e in the anchor both removed: any anchor, any epoch >= y-1, every read tried; no double spend.
from attacks import *
n=first=0
for E in (1,2,3):
    for L in range(E):
        top=5*E+2
        for i in range(2*E):
            w=W(('N2idx','i_an_e'),E=E,L=L,K=30); w.to(i); N=w.give(w.ev,5); base=w.ch; d1,d2=w.withdraw(N),w.withdraw(N); P=w.P
            def tries(d,c,pre):
                h=len(c)
                for l in range(i+1,h+1):
                    for e in range(max(h//E-1,0),h//E+3):
                        f=d.form(c,l,e=e); a=f.VW[0].pos[0]; eh=P.ep(l); miss=[g for g in range(i//E,e) if g not in a.reads]
                        for r in ([c.gapread(u,eh,k) for u in range(eh) for k in range(len(c.F.get(u,()))+1)] if miss else [])+[None]:
                            if r: a.reads[miss[0]]=r
                            try: yield f,c.apply(pre+[f])
                            except Refuse: yield f,None
            for h1 in range(i+1,3*E+2):
                c1=base.to(h1); seen=set()
                for f1,c in tries(d1,c1,[]):
                    if not c or f1.e in seen: continue
                    seen.add(f1.e); first+=1
                    for h2 in range(h1,top):
                        for f,x in (tries(d2,c1,[f1]) if h2==h1 else tries(d2,c.to(h2),[])):
                            n+=1; assert x is None,(E,L,i,h1,f1.l,f1.e,h2,f.l,f.e)
print('first spends',first,'second spends tried',n,'accepted 0')
