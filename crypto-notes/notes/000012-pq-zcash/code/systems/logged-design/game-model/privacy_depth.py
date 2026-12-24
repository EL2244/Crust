# aimed script: a node cut both ways and taken back. Controls: U.top reads uncut depth by name, S.points programs points of shown proofs only
from privacy_objects import *
import privacy, real, ideal
class ZD(ZObjects):
    def run(s,N):
        Z.run(s,0); s.post(s.tips[-1],EMPTY,-1); s.post(s.tips[-1],EMPTY,-1); t=s.tips[-1]; r=rule(t,t.t)
        c=[(A,x[1]) for A in s.A for x in s.scan(t,A,'b0') if x[5] and x[3]>36 and x[1] in s.nt and A.t==1]
        if len(c)<2 or r.stage=='Q': return
        P=[s.plain(t,A,i,2) for A,i in c[:2]]
        if None in P: return
        h=[s.rel(p,t,'c') for p in P]
        if None in h: return
        K=step(r,idx(r,t.t)) or 6
        def mg(a,sh,ix):
            x=s.do('Merge',[a],[(K,sh,ix)],0,0,None,t); return x and x[0]
        a=mg(h[0],1,[0]); b=mg(a,1,[0]); j=s.do('Join',b,h[1],t); n=mg(j,3,[0,1,None])
        if n is None: return
        w.cnt['aimed']+=isinstance(s.W,Real)
        x=s.do('Cut',n,[0],t); y=s.do('Cut',n,[1],t)
        u=s.do('Seal',x,t); s.post(t,s.do('Publish',u),-1)
        tw=s.do('Take',s.got(s.do('Publish',x)),t); mg(tw,1,[0])
        for u in (s.do('Join',tw,y,t),s.do('Join',y,tw,t)): mg(u,1,[0]); mg(u,1,[1])
class IS(Ideal):
    def Publish(s,a):
        if on('S.points'): return Ideal.Publish(s,a)
        live=set((s.h[a] or s.h[s.mv[a][2][0]]).forms); t0=s.sim.tell
        def tell(L,job=False):
            sv=dict(w.proved),set(w.proveda); y=t0(L,job)
            if L['rel'] not in live:
                w.proveda=sv[1]
                if not L['op']: w.proved=sv[0]
            return y
        s.sim.tell=tell
        try: y=Ideal.Publish(s,a)
        finally: s.sim.tell=t0
        if None in getattr(y,'seals',()): raise Halt('Sim cannot seal')
        return y
privacy.Z=ZD; privacy.Ideal=IS
def play(seed): return privacy.play(seed)
