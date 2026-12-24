# open_merge.py: optional, stage 2: trees from anyone on pooled releases, out of idle intake; a caller's cover, last, at thin nodes.
from pool import *
def shape(T):
    while len(T)>1: T=[T[i] if i+1==len(T) else T[i:i+4] for i in range(0,len(T),4)]
    return T[0]
sh=lambda n:[sh(y) for y in n.s[:4-n.s.count(None)]] if type(n) is Nd else n; tid=lambda o:G('ti',sorted(o.fs),o.log())
class Open(Node):
    def fresh(s): Node.fresh(s); s.tq,s.call,s.tr={},{},{}
    def show(s,o,to): s.tr[tid(o)]=o; [(s.cnt.update({(p,1):4+len(o.fs)}),s.net.q.append((s,p,('t',s.S.hd,[tid(o),[w[:12] for w in sorted(o.fs)]]),s.net.now))) for p in to if p.fat and s.cnt[p,1]+180<=NOFF[p in s.sub]]      # bound till the tip
    def grow(s,X,k=99): o=Node.grow(s,X,k); [s.show(x,s.pe) for x in o if(lambda u:weigh(u)==u[0]<=Wt()//8)(use(s.S,[(x,None)]))]; return o      # what would earn a ban is not shown
    def serve(s,p,k,i,A=()): return(lambda o:o and enc([o.log(),o.tops[0].body]))(s.tr.get(i)) if k=='tree' else Node.serve(s,p,k,i,A)
    @safe
    def hear(s,p,m):
        if m[0] not in('t','c'): return Node.hear(s,p,m)
        s.cnt[p]+=4+len(enc(m))//17; need('r.ids',s.cnt[p]<=3*NOFF[p in s.cho]); m[1]==s.S.hd and p not in s.ref and(s.tq.setdefault((p,m[2][0]),m[2][1]) if m[0]=='t' else s.call.setdefault(p,1))
    def pump(s):
        n=Node.pump(s)
        while s.tq and s.bud>0: k=next(iter(s.tq)); s.tree(*k,s.tq.pop(k)); n+=1
        return n
    @safe
    def tree(s,p,i,T):      # all members pooled and bare here, else no ask
        A={w for o in s.tops() for w in o.fs}; X=[s.pool.get(y) for y in map({y[1:13]:y for y in s.pool if not y[0]}.get,T)]
        if not all(x and(x.f.wid not in A or not on('o.bare')) for x in X): return
        must(T==sorted(set(T)) and grp(x.f for x in X)>=s.least); need('o.band',len({x.b for x in X})<2 and sum(x.w for x in X)<=Wt()//8); b=s.get(p,'tree',i,w=1)
        if not b: return      # its tip moved on; nothing was locked
        g,b=dec(b)[0]; s.bud-=PAD*234000; o=join(x.x for x in X); c=o.ct(s.S); P=o.P; r=Rd(g); ((t,),),mv=rlog(P,r,list(c)); r.end()
        need('o.log',len(g)<=48*len(t.nodes())+520*(len(c)-1).bit_length()//2+520); need('o.shape',not mv and sh(t)==shape(list(c)) and{n.ty for n in t.nodes()}=={2+max(y.P.st for y in c.values())}); I,_=items(P,[[t]],(),c)
        try: must(P.ncheck([y[1] for y in I[0] if y[0]>1][0],b),'body')
        finally: drop(P,I)
        t.body=b; o=Obj(o.fs,[t],{k:y.head for k,y in c.items() if y.ok()}); u=use(s.S,[(o,None)]); must(tid(o)==i and weigh(u)==u[0]); s.top.append(o); s.n['tree']+=1; s.show(o,s.sub)
    def pick(s,keep,quick=0):      # thin: the longest waiting caller, one a tick, its trees only, after all else
        y=Node.pick(s,keep,quick)
        if s.fat: return y
        if s.call and not s.cnt['c']: s.cnt['c']=1; p=next(iter(s.call)); del s.call[p]; k=dict(s.kn); s.pull(p); s.tr={0:s.pul.pop(p,[])}; s.kn=k
        o=join(o for o,q in cut(s.tr.get(0,[]),lambda f:not keep(f)) if not q); y+=[(0,0,type('',(),dict(x=(o,None))),0)]*bool(o.tops and whole(o)); return y[::1 if on('o.last') else -1]
