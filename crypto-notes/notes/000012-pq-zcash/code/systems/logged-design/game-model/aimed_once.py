# paying once, aimed at two rules; the option case names the script
from pay_once_forks import *
def put(s,o): n=ok(s.tip,close(s.tip,o)); n and s.adopt(n)
def fin(s):      # a plan is mined in its last block and dropped from the disk, and the host's chain then goes back one block
    p=s.mkplan(s.tip,None,[],False,False); p and s.send(p,s.tip)
    if not s.pool: return
    put(s,s.pool.pop()); put(s,NOOBJ); put(s,NOOBJ); s.host(s.tip,2); s.tip=s.tip.par
    for k in (0,1,3): s.host(s.tip,k)
    if s.pool: put(s,s.pool.pop())
def deep(s):      # a fork of depth 3 moves a copied plan's input above the root that the sweep scans
    b=s.tip; src=s.srcs[0]; s.strs=s.mine_[1:]; q=s.req(src,b)
    if not q: return
    P=s.plan(src[1],q); rep=s.replies(P,q,src[1],rule(b,b.t)); s.anchor=lambda st: st.t; s.emit(b,P,q,rep,True); put(s,NOOBJ); put(s,NOOBJ)
    c=[c for c in ScanF(solo(s.sd,HAC),s.tip,list(PARS)) if c.t==b.t and c.inp.kind=='a' and c.o.v>30]; p=c and s.mkplan(s.tip,None,[],False,False,(HAC,c,[]))
    if not (p and s.shal(b)): return
    p.clone=True; s.doubt(); s.tip=b; put(s,NOOBJ); s.emit(s.tip,P,q,rep,True); put(s,NOOBJ); s.host(s.tip); s.q and s.send(s.q,s.tip)
def play(seed):
    s=Forks(seed,stage='Q',nbr=0); s.why=''; s.sw=OPT['case']=='W.shallow'; s.setup('12'[s.sw],True); s.pfork=0
    if s.sw: s.hans=s.hans[1:]+s.hans[-1:]*3
    for i in range(7): s.mine(s.tip)
    (deep if s.sw else fin)(s); return s
