# Honest graphs, junk caps, and the fold's name of last states. usage: python3 tests.py ; TP=524287 python3 tests.py st
import sys
from multiprocessing import Pool
from events import *
def acc(G,m,o): q=len(G.O.D); ok=check(G,o); e=extract(m,o); return ok,len(G.O.D)-q,e[:2]+(sorted(e[2]),)
def h_chain(_):
    G,m=setup(1); o=leaf(G,3); l=[]
    for d in range(200):
        o=node(G,2,[o],{})
        if d%40==39: l.append((o,acc(G,m,o)))
    again=all(extract(m,x)[:2]==r[2][:2] and sorted(extract(m,x)[2])==r[2][2] for x,r in l); return 'chain of 200 re-masks of one root: (accept, fresh calls, (fault, nodes, sources)) %s, log %d, events %s, earlier extractions unchanged %s'%(l[-1][1],len(G.O.D),m.ev,again)
def h_dbl(_):
    G,m=setup(2); o=leaf(G,3)
    for d in range(60): o=node(G,1,[o,o],{})
    return 'doubling DAG, tree size 2^61-1: %s, records %d, events %s'%(acc(G,m,o),len(o['recs']),m.ev)
def h_eq(_):
    G,m=setup(3); a=leaf(G,3); b=node(G,0,[],{**a['w'],'a':P-3}); c=node(G,0,[],a['w'],ch=dict(n0=999)); assert a['lam']==b['lam']==c['lam'] and a['pf']!=b['pf']!=c['pf']
    x=node(G,1,[node(G,1,[a,b],{}),node(G,1,[c,a],{})],{}); y=node(G,2,[x],dict(p=1,l=G.O('app',1,[a['root']]*2)[0],r=G.O('app',1,[a['root']]*2)[0]))
    return 'three proofs on one statement and record (two witnesses, other nonce), replay, cut: %s, records %d, events %s, k_V %d'%(acc(G,m,y),len(y['recs']),m.ev,G.kV)
def h_len(_):
    G,m=setup(4); o=leaf(G,3); return 'a proof one word short or long, an accumulator one word long: accepted %s'%[check(G,{**o,**e}) for e in (dict(pf=o['pf'][:-1]),dict(pf=o['pf']+[0]),dict(acc=list(o['acc'])+[0]))]
def r_root(a):
    seed,t,r,s,k,arm=a; G,m=setup(seed,b=20); g=G.rnd; kk=G.Kr[1]; O=G.O; rt=[O('root',0,[kk]+[g.randrange(1<<20) for _ in range(2*t)])[0] for _ in range(r)]
    for j in range(s): O('step',2,[kk,0,rt[j%r] if arm else j])
    for j in range(k): O('tree',DD-1,[kk,j,j])
    return bool(m.ev),m.charge
def st(a):                                           # fold that does not bind the child's last state: a birthday search in the field
    seed,mut=a; G=Reg(Oracle(seed),mut); O=G.O; R={}; w={**W0,'ts':1}
    for j in range(64):
        c=node(G,0,[],dict(a=3,b=P-1,ts=1),ch=dict(cw=1,n0=99*j)); g=[]
        def h(t,xs,sy=None,al=None,c=c,g=g):
            if t=='v0': return mle(c['R'],xs)
            g[:]=G.tv(0,xs,sy,al); return G.V,0
        x=Cx(O); build(x,G,2,[c],w,c['root'],lambda *a:Z(),{'hint0':h}); R[(G.V-g[0])*inv(g[1])%P]=(c,h); z=[p for p,_ in G.pairs(2,x.R) if p[:2]==('fold',0)][0][2]
    for T_ in range(1<<15):
        mu=O('fold',0,z[:-3]+(T_,)+z[-2:])[1]
        if mu in R: c,h=R[mu]; return check(G,node(G,2,[c],{**w,'tks':[T_,0,0]},ch={'hint0':h})),len(O.D)
    return False,len(O.D)
def st2(a):                                          # the twin itself, 1-bit digest at the last step: fold coins first, the child's last step after them
    seed,off=a; G,m=setup(seed,{('step',LAST):1},off=off); O=G.O; wl=dict(a=3,b=P-1,ts=1); node(G,0,[],wl,ch=dict(cw=2)); kf=[k for k,i in G.KF.items() if i==2][0]
    d=O('fc',0,[O('fp',0,[0]*NV)[0],0])[0]; tb={O('fold',0,[kf,G.reg,1,4,G.V,0,j,0,d])[1]:j for j in range(1<<17)}; c=node(G,0,[],wl,ch=dict(cw=1)); g=[]
    def h(t,xs,sy=None,al=None):
        if t=='v0': return mle(c['R'],xs)
        g[:]=G.tv(0,xs,sy,al); return G.V,0
    verify(Cx(O),V(G.reg),[V(u) for u in c['W'][1:4]],V(c['lam']),c['pf'],h); j=tb.get((G.V-g[0])*inv(g[1])%P)
    return j is not None and check(G,node(G,2,[c],{**W0,'ts':1,'tks':[j,0,0]},ch={'hint0':h})),bool({'B1:step','B2f'}&set(m.ev))
if __name__=='__main__':
    p=Pool()
    if sys.argv[1:]==['st']:
        for mut in(['nost'],[]): r=p.map(st,[(s,mut) for s in range(6)]); print('field 2^19, mutant',mut,'false root accepted',sum(x[0] for x in r),'of 6, mean calls',sum(x[1] for x in r)//6)
        for off in([],['last']): r=p.map(st2,[(s,off) for s in range(24)]); print('field 2^19, late last step, left out',off,': false root accepted',sum(x[0] for x in r),'of 24, with no step or fold-coin event',sum(x[0] and not x[1] for x in r))
        sys.exit()
    G=Reg(Oracle(0)); print('field 2^61-1; table 2^%d, %d columns, t=%d, g=%d; (wires, rows, record words, gates) by id:'%(M,N,TQ,GR),[(c['nW'],c['nr'],c['nR'],len(c['g'])) for c in G.c])
    H=[p.apply_async(f,(0,)) for f in (h_chain,h_dbl,h_eq,h_len)]
    for t,a,s,k,arm in[(16,50,50,100,1),(16,100,1,99,1),(16,66,67,67,1),(16,50,50,100,0),(237,15,15,30,1)]:
        r=p.map(r_root,[(i,t,a,s,k,arm) for i in range(1500)]); Q=a+s+k; print('junk caps t=%d caps %d steps %d nodes %d armed %d, 20 bits: hit rate %.3f, charge %.4f, (t+1)/4 Q^2p %.4f'%(t,a,s,k,arm,sum(x[0] for x in r)/1500,max(x[1] for x in r),(t+1)/4*Q*Q/2**20),flush=True)
    print(*[h.get() for h in H],sep='\n')
