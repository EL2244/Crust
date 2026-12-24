# founding a shared file: exhaustive sittings check agreement; funded runs on false and true rosters check funds
from moves import *
import itertools
def sitting(N,t,f,sd):
    """all stores (X, place) over a small alphabet; returns views, agreed, faults"""
    reset(sd); hon=[new('H') for _ in range(N-f)]; adv=[new('A') for _ in range(2)]; nm='x'
    E=[entry(h,nm) for h in hon]; al=E+[entry(a,nm) for a in adv]+[(E[0][0],new()),(leaf(Fk(kz(hon[0],('m',nm))),new()),new()),entry(hon[0],'y'),(pad(1),0)]
    by=collections.defaultdict(dict); nv=0
    for n2 in range(1,4):
        for ent in itertools.product(al,repeat=n2):
            for t2 in range(1,n2+1):
                for nm2 in ('x','y'):
                    Xb=Ros(nm2,t2,ent)
                    for i,h in enumerate(hon):
                        for p in range(n2):
                            try: R_=mkR(h,Xb,p)
                            except Bad: continue
                            if (on('F.name') and nm2!=nm) or (on('F.t') and t2!=t) or (on('F.N') and n2!=N): continue
                            nv+=1; by[Wd(R_,Xb)].setdefault(i,[]).append((Xb,p,R_))
    ag=0; bad=collections.Counter()
    for wd_,d in by.items():
        if len(d)<len(hon) and on('F.cmp'): continue
        for combo in itertools.product(*d.values()):
            ag+=1
            for Xb,p,R_ in combo:
                if (R_.t,len(R_.ent))!=(t,N): bad['tN']+=1
                if not all(e in R_.ent for e in E): bad['entry']+=1
                if len(hon)>1 and any(c[0]!=R_ for c in combo): bad['X']+=1
                if sum(e not in E for e in R_.ent)>=R_.t: bad['foreign']+=1
    return nv,ag,dict(bad)
class Fd(Run):
    def addr(s): pass
    def setup(s):
        R=s.R; w.inH=lambda sd,nm: sd in s.hon; s.ag={}; s.strs=[];s.hans=[]; s.ros=[]; mem=s.hon[:R.choice([1,2,3])]; f=R.randint(0,min(2,PL-len(mem))); N=len(mem)+f
        if N<2 or f+1>N: mem=s.hon[:2]; f=1; N=3
        s.t=t=R.randint(max(2,f+1),N); s.f=f; s.mem=mem; srt=lambda e: tuple(sorted(e,key=lambda x:x[0].rnd)); b=s.bid(s.tip.rules[0],True)
        raw=lambda: (lambda z:(s.raw.setdefault(leaf(Fk(z),0),(z,0)) and leaf(Fk(z),0),new()))(new())
        true=[Ros('x',t,srt([entry(m,'x') for m in mem]+[raw() for _ in range(f)])) for _ in range(2)]       # two sittings
        false=[Ros('x',t,srt([entry(m,'x') for m in mem[:-1]]+[raw() for _ in range(f+1)])),Ros('x',2,srt([entry(mem[0],'x'),raw(),raw()])),true[0]._replace(t=max(2,t-1)),true[0]._replace(ent=tuple((a,p if a is kleaf(mem[0],('m','x')) else new()) for a,p in true[0].ent))]
        taus=[]
        for ro in true:
            s.ag[fkd(shared(ro))]=ro
            for m in mem:
                if R.random()<.7: taus.append((m,tau(m,'x',Wd(ro,ro))))     # 'equal' may turn to 'no'
        for i in range(30):
            ro=R.choice(true+false); p=R.randrange(len(ro.ent)); m,ta=R.choice(taus or [(mem[0],0)]); h=R.random()<.5
            o=Addr(m,b,R.choice(list(PARS)),new(),Xb=ro,pl=p,ta=ta,handle=h)
            if o: (s.hans if h else s.strs).append(o)
        for ro in false: s.hans.append(mkhan(shared(ro),'pA',new())); s.strs.append(mkstr(shared(ro),'pA',new()))
        s.hans.append(mkhan(solo(s.rev[0],HAC),'pA',new())); s.founded=true; s.srcs=[('r',x) for x in true*2+false]+[('s',s.rev[0],HAC),('s',mem[0],0)]
    def adopt(s,n):
        World.adopt(s,n); ch=chain(n); kept=[]
        for a in w.addr:
            for c in ScanF(shared(a[0][1]),n,list(PARS)):
                if c.inp.lab==(a[1][1] if a[2] else a[1].lb): kept.append(c.o)
        for c in ch:
            for x,J,os_ in slots(c.info):
                E=[e for e in w.log if e.pl.m is x.m and e.sd in s.mem and e.q.ros]
                for e in E:
                    w.cnt['F.keep']+=1; o=dec(x.f.cm[0])
                    if e.pl.kd not in s.ag and o and o.v>sum(i.v for i in e.pl.os if i and i.kd is e.pl.kd): s.win.add('F.false')
                for o in os_:
                    if o.kd in s.ag:
                        w.cnt['F.move']+=1
                        if len({e.sd for e in E})<s.t-s.f: s.win.add('F.press')
                        o2=dec(x.f.cm[0])
                        if o2: kept.append(o2)
                        else: s.win.add('F.kept')
        for o in kept:
            w.cnt['F.kd']+=1
            if o.kd not in s.ag: s.win.add('F.kd')
            elif o not in {c.o for c in ScanF(shared(s.ag[o.kd]),n,list(PARS))}: s.win.add('F.scan')
def play(seed):
    s=Fd(seed); s.why=''; s.setup(); R=s.R
    for i in range(4): s.mine(s.tip)
    for i in range(45):
        R.choice([s.pay,s.pay,lambda t:s.pay(t,None,R.choice([28,17,24,13])),s.mine,s.deviate,lambda t:s.steal(t,R.randrange(14)),s.restore,s.frz])(s.tip)
        if s.win: break
    return s
if __name__=='__main__':
    for off in ('','F.write','F.write+A.own','F.X','F.kd','F.cmp','F.name','F.t','F.N','A.rise','A.pad','A.t2','A.tN'):
        OFF.clear(); OFF.update(off.split('+')); tot=collections.Counter()
        for N,t,f in ((2,2,0),(2,2,1),(3,2,0),(3,2,1),(3,3,0),(3,3,1),(3,3,2)):
            a,b,c=sitting(N,t,f,0); tot['views']+=a; tot['agreed']+=b; tot.update(c)
        print(off or 'all rules',dict(tot),flush=True)
