# aimed pass: on a funded tip, every twist of requests, releases, rings, Frz in turn
from moves import *
class J(Run):     # Joiners: block order, cores, mints, tp less signatures; covers from anywhere, a stub a content
    def push(s,st,o):
        r=rule(st,st.t)
        for b in s.blocks(st,o):
            b=b._replace(forms=tuple((k,f._replace(sigs=()),x) for k,f,x in b.forms)); n=ok(st,b._replace(tops=(),roots=(),seals=()),join=True)
            if not n: return
            try:
                c={}
                for (k,f,x),y in zip(b.forms,n.info):
                    for kk,d in x:
                        if kk[0]=='s': need(rec(y,kk[1],d) in w.ground,'V5')
                    for g in range(C_(f.n)): c[k,g]=content(y,x,g)
                covers(r,c,b.tops,b.roots,b.seals)
            except Bad: continue
            s.adopt(n); return n
    def sigs(s,st,tp,m):
        o=[H('sig',st.utxo.get(a[:2],(0,))[0],m) for a in (tp[0] if tp else ())]; w.sigs.update(o); return o
    def adopt(s,n):
        s.tip=n; s.tips.append(n); w.cnt['J']+=1; s.win|={'J.'+x for x in events(n,True) if not s.all or x!='Thf'}
def play(seed):
    s=(J if OPT.get('joiner') else Run)(seed,allknown=seed%7==0); s.why=''; R=s.R
    for i in range(4): s.mine(s.tip)
    for i in range(R.randint(10,40)):
        R.choice([s.pay,s.pay,s.pay,s.mine,s.deposit,lambda t:s.inflate(t,0),s.ops])(s.tip)
    t0=s.tip; fund=[x for x in s.srcs if s.notes(s.file(x),t0)] or s.srcs; jn=OPT.get('joiner')
    for k in list(range(35))+[13,13,13,14,14,3,24,32,22]:
        n=len(w.log); s.pay(t0,R.choice(fund+s.srcs[:1]),k)
        if len(w.log)>n and not jn: s.frz(t0,R.choice(w.log[n:]),15)
        if s.win: s.why=(k,s.why); return s
    E=[e for e in w.log[-25:] if e.q.br is rule(t0,t0.t).name]
    later=[t0]
    for i in range(3): later.append(ok(later[-1],EMPTY) or t0)
    for k in list(range(40))+[3,3,6,6]:
        if E: s.deviate(R.choice(later),R.choice(E),k)
    for i in range(6): s.pay(R.choice([t0,s.tip]),R.choice(fund)); s.chainpay(t0); s.deposit(t0); s.tamper(t0)
    for k in range(21): s.inflate(t0,k)
    for k in range(14): s.steal(t0,k); s.steal(t0,k)
    for k in range(10): s.respend(R.choice(later+s.tips[-9:]),k%5)
    if not jn:
        for k in range(24):
            if E: s.frz(R.choice(later[:2]),R.choice(E),k%12)
        for k in range(40): (s.ops if k%4 else s.rivals)(t0 if k<30 else s.tip)
        for k in range(6): s.restore(R.choice(later))
        s.mine(t0); a=s.tip; s.deposit(t0); s.mine(s.tip); s.tips+=later; an=s.anchor; s.anchor=lambda st,lo=0: st.t; s.pool=[]
        for k in range(8): s.pay(a,R.choice(fund))
        s.anchor=an; s.tips+=[x for x in s.tips[-30:] if x.t>=a.t][-6:]+later
        for k in range(40): (s.ops if k%3 else s.rivals)(a)
    w.cnt['blocks']+=len(s.tips)-1; w.cnt['entries']+=len(w.log); return s
