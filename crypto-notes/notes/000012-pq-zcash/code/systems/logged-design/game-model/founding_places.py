# founding, exhaustive sittings: honest members may share a seed, hosts give any place below 5. Fault: more than f places without an honest line, or X differs
from founding import *
def mk(sd,Xb,p):
    if p<len(Xb.ent): return mkR(sd,Xb,p)
    need(False,'A.place'); lv=[e[0] for e in Xb.ent]; need(2<=Xb.t<=len(lv) and all(lv[i].rnd<lv[i+1].rnd for i in range(len(lv)-1)) and all(l is not pad(i) for i,l in enumerate(lv)),'x'); return Xb
def sit(N,t,f,sd,cl):
    reset(sd); hon=[new('H') for _ in range(N-f-cl)]; hon+=hon[:cl]; adv=[new('A') for _ in range(3)]; E=[entry(h,'x') for h in hon]; al=list(dict.fromkeys(E))+[entry(a,'x') for a in adv]+[(E[0][0],new()),entry(hon[0],'y')]; by=collections.defaultdict(dict); c=collections.Counter()
    for ent in itertools.product(al,repeat=N):
        Xb=Ros('x',t,ent)
        for i,h in enumerate(hon):
            for p in range(5):
                try: R_=mk(h,Xb,p)
                except Bad: continue
                by[Wd(R_,Xb)].setdefault(i,[]).append((Xb,p,R_))
    for d in by.values():
        if len(d)<len(hon): continue
        for co in itertools.product(*d.values()):
            if on('F.place') and len({x[1] for x in co})<len(co): continue
            c['agreed']+=1; c['fault']+=any(sum(e not in E for e in R_.ent)>f or(len(hon)>1 and any(x[0]!=R_ for x in co)) for _,_,R_ in co)
    return c
for off in('','F.place','A.place','A.rise','F.kd','F.X'):
    for cl in 0,1:
        OFF.clear(); OFF.add(off); c=collections.Counter()
        for N,t,f in((2,2,0),(3,2,0),(3,2,1),(3,3,1),(2,2,1),(3,3,2)):
            if N-f>2 or not cl:
                for sd in range(3): c+=sit(N,t,f,sd,cl)
        print(off or 'all rules','one seed twice' if cl else 'own seeds',dict(c),flush=True)
