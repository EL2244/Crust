# paying once, aimed: miners withhold, forks of any depth, and after each release search for a chain that holds q beside an older plan
from pay_once import *
class Forks(On):
    def parent(s):
        c=s.tips if s.R.random()<s.pfork else [s.tip]
        if s.sh: c=[x for x in c if s.shal(x)]
        return s.R.choice([x for x in c if x.t>=4] or [max(s.tips,key=lambda x:x.t)])
    def shal(s,x): return all(y.t-s.com(x,y)<(DEEP if s.mode=='2' else FIN)+9*(not on('W.shallow')) for y in s.tips)
    def forms(s,e,v):
        for o in s.pool:
            if o.forms[0][1].a==e.P.f.a: yield o
        if ((e.lent or e.seen) and e.rel) or e.clone or (e.seen and any(e.P.os)):
            for l in {min(v.t,e.q.lmax),max(0,v.t-1)}:
                o=s.prove(e,v,l)
                if o: e.clone and e.rel.add(o[1][1:4]); yield o[0]
    def put(s,e,v):
        for o in s.forms(e,v):
            b=close(v,o); n=b and ok(v,b)
            if n: return n
    def search(s,q):
        sv=s.tip,len(s.tips)
        for p in q.show['before'][-3:]:
            for b in s.tips[:sv[1]]:
                if b.t<4 or (s.sh and not s.shal(b)): continue
                for x,y in ((p,q),(q,p)):
                    n=s.put(x,b)
                    for gap in range(4):
                        m=n and s.put(y,n)
                        if m: w.cnt['search']+=1; s.adopt(m); s.tips.pop(); break
                        n=n and ok(n,EMPTY)
                if s.win: return
        s.tip=sv[0]
    def send(s,e,v):
        n=len(s.pool); On.send(s,e,v)
        if len(s.pool)>n and e.show and e.show['before']: s.search(e)
def play(seed):
    s=Forks(seed,stage='Q',nbr=seed%3==0); s.why=''; m='112'[seed%5%3]; s.sw=m=='2' and seed%2; s.setup(m,s.sw or seed%4==0); s.ph=0; R=s.R; s.greed=R.choice([0,0,.15]); s.pfork=R.choice([.05,.2,.4])
    if s.sw: s.hans=s.hans[1:]+s.hans[-1:]*3
    for i in range(5): s.mine(s.tip)
    for i in range(90):
        if R.random()<.7: s.host()
        elif R.random()<.2: s.tip=s.parent()
        else: s.hostile()
        if s.win or s.tip.t>25: break
    return s
