# Random hostile plays on the full model (full FROM TO) and on each mutant (power SEEDS).
import sys, random, collections
from attacks import *
SP=Par   # parameters of a play; breaks.py sets a hash with forced values
class Alarms(set):
    "the alarms that keep admits"
    def __init__(s,keep): s.keep=keep
    def add(s,x):
        if s.keep is None or s.keep(x): set.add(s,x)
    def update(s,l):
        for x in l: s.add(x)
def walk(seed,off=(),steps=40,forced=None,cnt=None,keep=None,move=None):
    R=random.Random(seed); cnt=cnt if cnt is not None else collections.Counter()
    E=R.choice([1,2,2,3,4]); w=W.__new__(W); P=w.P=SP(C=R.choice([1,2,2,3]),E=E,L=R.randrange(E),K=R.choice([1,2,4,9]),nu=15,off=off,salt=seed); P.forced=forced
    w.al,w.bo,w.ev=Acct(P),Acct(P),Acct(P,False); w.i=100; who=[w.al,w.bo,w.ev]; C=P.C; full=not off
    tips=[(Chain(P),Pruned(P))]; notes=[]; drafts=[]; plans=[]; forms=[]; gr=[]; oc=[]; ids=[0,1]; al=Alarms(keep); seen=set()
    def name(d,fee):
        for N in d.outs()+[d.chg(fee)]:
            for a in who:
                for k in (0,1):
                    if N.pk==a.pk(k) and (N.pk,N.v,N.psi,N.rcm) not in seen and 0<=N.v: seen.add((N.pk,N.v,N.psi,N.rcm)); notes.append(a.full(k,N))
    def learn(d):
        drafts.append(d)
        for c in d.cells:
            gr.append((c.rho,c.tau,c.g)); oc.extend(a for a in c.acts if a.kind=='o')
    def wit(ch,f):
        "2 witnessed, 1 V only, 0 neither"
        try:
            N1(P,f)
            for j in range(len(f.As)): V(P,ch.anc[f.l][0],f,j,f.VW[j])
        except (Refuse,IndexError): return 0
        try:
            for j in range(len(f.As)): S(P,f,j,f.SW[j])
        except Refuse: return 1
        return 2
    def offer(ch,f):
        k=wit(ch,f)
        if k: forms.append((ch.anc[f.l][0],f,k)); cnt['witnessed%d'%k]+=1
    def mine(t,b):
        ch,pr=t
        try: c=ch.apply(b); why=None
        except Refuse as e: c=None; why=str(e)
        cnt['refused '+why if why else 'blocks']+=1; p=None
        if full:
            try: p=pr.apply(b)
            except Refuse: pass
            if (p is None)!=(c is None) and why!='N6': al.add('prune.verdict')
            if c and p:
                cnt['pruned steps']+=1; acts=max([1]+[sum(f.n for f in x) for x in c.blocks])
                if p.anc[len(c)]!=c.anc[-1][0] or len(p.anc)>2*E or len(p.old)+len(p.cur)>(2*E-1)*acts: al.add('prune.state')
        if c:
            tips.append((c,p)); cnt['forms mined']+=len(b)
            if b:
                pend=[f for an,f,k in forms if f.l<=len(c) and c.anc[f.l][0]==an]; cnt['pending checked']+=len(pend)
                al.update(monitor(P,c,notes,pend,[f for an,f,k in forms[-14:] if k==2]))
        return c
    def pick():
        t=tips[-1] if R.random()<.75 else R.choice(tips[-8:]); return t
    def anchor(ch):
        h=len(ch); y=R.random(); live=[l for l in range(h+1) if h<(P.ep(l)+2)*E]
        return h if y<.45 else R.choice(live) if y<.88 else max(0,live[0]-1) if y<.94 else R.randint(0,h)
    def split(tot,k): c=sorted(R.randint(0,tot) for _ in range(k-1)); return [b-a for a,b in zip([0]+c,c+[tot])]
    def nid():
        if R.random()<.3: return R.choice(ids)
        ids.append(w.nid()); return ids[-1]
    def expect(pl,ch,l,fee):
        e=P.ep(l); h=len(ch); ins=[[a.N for a in c.acts if a.kind=='s'] for c in pl.cells]
        if not(l<=h<(e+2)*E and e<=pl.cells[0].eb and fee<=pl.fn[3] and h+1<2**P.dd and (pl.hd.id==0 or pl.hd.id not in ch.ids)): return False
        for c in ins:
            if not all(credited(ch,N) and any(ncm(P,N) in x for x in ch.lv[:l]) for N in c) or sum(max(e-birth(ch,ncm(P,N)),0) for N in c)>P.K: return False
        return True
    for st in range(steps):
        if al: break
        t=pick(); ch=t[0]; h=len(ch); x=R.random()
        if h+1>=2**P.dd: break
        if move and x<.08: move(P,R,who,lambda b:mine(t,b),notes)
        elif x<.17:
            for _ in range(R.choice([1,1,E,2*E])):
                if len(tips[-1][0])+2<2**P.dd and mine(t,[]): t=tips[-1]
        elif x<.37:   # honest plan
            a=R.choice(who[:2]); mine_=[N for N in notes if N.avk==a.avk and (credited(ch,N) or R.random()<.1)]; R.shuffle(mine_); ins=mine_[:R.randint(0,3)]
            id=nid() if not ins or R.random()<.2 else 0; tot=sum(N.v for N in ins); vb=-R.randint(0,30) if id and R.random()<.8 else R.randint(0,min(tot,30)); k=R.randint(0 if ins else 1,3); v=split(tot-vb,k+1)
            try: pl=a.plan([(N.k,N) for N in ins],[(R.choice(who).pk(R.randint(0,1)),u) for u in v[1:]],(R.choice(who).pk(0),v[0],R.randint(0,v[0])),vb,id,memo=R.randint(0,1),eb=h//E+R.randint(0,3),z=R.choice([None,None,1]))
            except Refuse: continue
            plans.append(pl); learn(pl); cnt['plans']+=1; x=.4
        if .37<=x<.52 and plans:   # prove, re-prove, change the fee: accepted exactly when due
            pl=plans[-1] if x==.4 else R.choice(plans); l=anchor(ch); fee=R.randint(0,pl.fn[3]+(R.random()<.1)); ex=expect(pl,ch,l,fee)
            try: f=pl.owner.prove(pl,ch,l,fee); f.pl=pl; name(pl,fee); offer(ch,f); ok=True if R.random()<.3 and ex else bool(mine(t,[f]))
            except Refuse: ok=False
            cnt['prove owed' if ex else 'prove not owed']+=1
            if ex and not ok: al.add('use.prove')
            if ok and not ex and full and not forced: al.add('use.converse')
        elif .52<=x<.62 and forms:   # held forms again, several a block; the last is owed if still due
            b=[f for an,f,k in R.sample(forms,min(len(forms),R.randint(1,3)))]; f=b[-1]
            try: pre=ch.apply(b[:-1])
            except Refuse: pre=None
            ow=pre and 'pl' in f and f.l<=h<(f.e+2)*E and ch.anc[f.l][0]==next(an for an,g,k in forms if g is f) and len(leaves(b))<=P.nu and (f.id==0 or f.id not in pre.ids) and all(credited(pre,a.N) for c in f.pl.cells for a in c.acts if a.kind=='s')
            ok=mine(t,b); cnt['mine owed']+=bool(ow)
            if ow and not ok: al.add('use.prove')
        elif .62<=x<.82:   # hostile draft
            pool=[N for N in notes if ch.leaf(ncm(P,N)) or R.random()<.1]; ins=[R.choice(pool) for _ in range(R.randint(0,3))] if pool else []
            ins=[Note(N,**R.choice([{'v':R.randint(0,30)},{'nk':5},{'rcm':5},{'psi':5},{'ak':w.ev.ak(0),'be':w.ev.be(0),'avk':w.ev.avk}])) if R.random()<.06 else N for N in ins]
            for N in ins: N.pk=P.pk(N.ak,N.nk)
            id=nid() if (not ins and R.random()<.9) or R.random()<.2 else 0; tot=sum(N.v for N in ins); vb=-R.randint(0,30) if id else R.randint(0,min(tot,30)); k=R.randint(0 if ins else 1,3); v=split(tot-vb,k+1)
            y=R.random()
            if y<.05: v[-1]+=R.randint(1,9)
            elif y<.10: d_=R.randint(1,20); v[R.randrange(k+1)]-=d_; v[R.randrange(k+1)]+=d_; v=[u%256 if y<.08 else u for u in v]
            elif y<.12: vb+=256
            elif y<.13 and tot-vb<=14: v=[tot-vb+16]+[30]*8
            outs=[]
            for u in v[1:]:
                o=R.choice(oc+[a[3] for a in outs if len(a)>3]) if oc and R.random()<.5 else None
                outs.append(('o',o.pk if R.random()<.8 else w.ev.pk(0),u,Rec(s=o.s,rcm=o.rcm,pk=o.pk)) if o else ('o',R.choice(who).pk(R.randint(0,1)),u))
            acts=[('s',N) for N in ins]+outs; R.shuffle(acts)
            if R.random()<.7: acts.sort(key=lambda a:str(a[1].avk) if a[0]=='s' else '')
            cells=[acts[i:i+C] for i in range(0,len(acts),C)]; c=len(cells); own=[next((next(a_ for a_ in who if a_.avk==a[1].avk) for a in l if a[0]=='s'),None) for l in cells]
            dflt=next((o for o in own if o),R.choice(who)); own=[o if o and R.random()<.93 else (dflt if R.random()<.7 else R.choice(who)) for o in own]; rn=[]; j=0; cut=R.choice([.9,.9,.3])
            while j<c:
                e_=j+1
                while e_<c and own[e_] is own[j] and R.random()<cut: e_+=1
                rn+=[(j,e_,own[j])]*(e_-j); j=e_
            ov={}; kw={}
            if gr and R.random()<.45:
                g0=R.choice(gr)
                for j in range(c):
                    o={}
                    if R.random()<.5: o['rho']=g0[0]
                    if R.random()<.3: o.update(tau=g0[1],g=g0[2])
                    if R.random()<.3: o['new']=R.random()<.5
                    if R.random()<.3: o['clr']=R.random()<.5
                    if j and R.random()<.1: o['prev']=(lambda i,u:lambda p:p[:i]+(u,)+p[i+1:])(*R.choice([(2,g0[0]),(4,0),(3,R.randrange(256))]))
                    ov[j]=o
                if R.random()<.3: kw['o0']=1
                if R.random()<.4: kw['tau']=g0[1]
            if id==0 and not ins: kw.update(g=P.pub(0),gj=0)
            for j in range(c):
                o=ov.setdefault(j,{}); o['eb']=h//E+R.randint(0,3)
                if R.random()<(.08 if cut>.5 else .3): lo,hi,_=R.choice(rn); o.update(R.choice([{'slo':lo,'shi':hi},{'slo':0,'shi':c},{'savk':w.ev.avk},{'lo':lo,'hi':hi}]))
            fo=R.choice(drafts).fn if drafts and R.random()<.3 else (R.choice(who).pk(0),P.fresh())
            d=w.D(cells,fn=fo[:2]+(v[0],R.randint(0,max(v[0],0)) if R.random()<.93 else 30),ov=ov,rngs=rn,vb=vb,id=id,**kw); learn(d); cnt['drafts']+=1
            for lo,hi,a in dict.fromkeys(rn+([(R.randrange(c),c,R.choice(who)),(0,R.randint(1,c),R.choice(who))] if R.random()<.2 else [])):
                if a is w.ev or R.random()<.15: continue
                q=d.req(lo,hi); y=R.random()
                if y<.05: q=q.cp(hd=d.hd.cp(**{R.choice(['n','vb','id','memo','ext']):R.randint(0,9)}))
                elif y<.15:
                    ce=R.choice(q.cells); z=R.random()
                    if z<.3 and ce.fn: ce.fn=R.choice([None,(w.al.pk(0),)+ce.fn[1:],ce.fn[:2]+(ce.fn[2]+1,ce.fn[3]),ce.fn[:3]+(0,)])
                    elif z<.45: ce.eb=0
                    elif z<.6: ce.acts=ce.acts[:-1]
                    else: k_,N,th=ce.acts[0]; ce.acts=[R.choice([('o' if k_=='s' else 's',N,th),(k_,Note(N,v=N.v+1),th),(k_,Note(N,pk=w.bo.pk(1)),th)])]+ce.acts[1:]
                try: a.press(q); cnt['presses']+=1
                except Refuse as e: cnt['device '+str(e)]+=1
            x=.83
        if .82<=x<.93 and drafts:   # hostile proof of any draft or plan, with edits
            d=drafts[-1] if x==.83 else R.choice(drafts); y=R.random()
            if y<.2 and x!=.83:
                d=w.redo(d,**R.choice([{'memo':7},{'ext':7},{'id':nid()},{'act':swap(w)},{'fn':(w.ev.pk(0),)+d.fn[1:]},{'fn':d.fn[:3]+(d.fn[2],)},{'cell':{'eb':99}},{'cell':{'avk':w.ev.avk}},{'cell':{'savk':w.ev.avk}},{'fn':d.fn[:2]+(0,0),'vb':d.hd.vb+d.fn[2]}])); learn(d)
            src=ch if R.random()<.9 else R.choice(tips)[0]; l=anchor(ch); src=src.to(max(l,len(src))); fee=R.randint(0,max(d.fn[3],0)) if R.random()<.9 else R.randint(-2,31)
            f=d.form(src,l,fee,e=None if R.random()<.9 else max(0,P.ep(l)+R.choice([-1,1,2])),last=R.random()<.5); name(d,fee)
            if src is not ch: f.an=src.anc[l][0]
            for v_ in f.VW:
                for p,a in enumerate(v_.pos):
                    if a.kind!='s': continue
                    mk=posnote(P,v_,p)[4]; eh=P.ep(l)
                    for g in range(P.index(a.path)//E,min(f.e,eh)):
                        if g not in a.reads:   # a spent note: try every false read
                            z=R.random(); q=P.nf(mk,g); F=sorted(src.F.get(g,()))
                            if z<.3 and q in F: a.reads[g]=src.gapread(g,eh,F.index(q)+R.randint(0,1))
                            elif z<.45: a.reads[g]=src.read(q,R.randrange(eh),eh)
                            elif z<.6: a.b=g+1
                            elif z<.75: a.mkr=5; a.reads={u:src.read(P.nf(5,u),u,eh) for u in range(eh)}
                            elif z<.9:
                                o=R.choice(tips)[0]; o=o.to(max(l,len(o)))
                                if len(o)>=l:
                                    a.reads={u:o.read(P.nf(mk,u),u,eh) for u in range(eh)}
                                    if R.random()<.5: v_.hist=o.anc[l][2]
            y=R.random()
            if y<.12 and f.pairs:
                i=R.randrange(len(f.pairs)); ws=[P.fresh()]+[u for an,g,k in forms[-6:] for p in g.pairs for u in p]; p=list(f.pairs[i]); p[R.randint(0,1)]=R.choice(ws); f.pairs[i]=tuple(p)
            elif y<.15: X=w.ev.full(0,Note(pk=w.ev.pk(0),v=30,psi=P.fresh(),rcm=1)); notes.append(X); f.cmx=ncm(P,X)
            elif y<.17: X=w.ev.full(0,Note(pk=w.ev.pk(0),v=30,psi=P.fresh(),rcm=1)); notes.append(X); f.pairs.append((ncm(P,X),P.fresh()))
            elif y<.18: X=w.ev.full(0,Note(pk=w.ev.pk(0),v=30,psi=P.fresh(),rcm=1)); notes.append(X); f=w.D([]).form(ch,h); f.cmx=ncm(P,X)
            if f.l<=h: offer(ch,f)
            mine(t,[f])
        elif .93<=x<.97 and len(forms)>1:   # splice cells of two forms
            f,g=[u[1] for u in R.sample(forms,2)]; i,j=R.randint(0,len(f.As)),R.randint(0,len(g.As)-1); y=R.random()
            if y<.3 and len(f.As)==len(g.As): s_=g.cp(As=f.As,SW=f.SW,cmx=f.cmx,fee=f.fee,memo=f.memo,ext=f.ext,VW=[a.cp(prev=b.prev,fn=b.fn) for a,b in zip(g.VW,f.VW)])
            else: s_=f.cp(As=f.As[:i]+g.As[j:],VW=f.VW[:i]+g.VW[j:],SW=f.SW[:i]+g.SW[j:],pairs=f.pairs[:i*C]+g.pairs[j*C:],fee=g.fee,cmx=g.cmx); s_.n=len(s_.pairs)
            s_.pop('pl',None)
            if s_.l<=h: offer(ch,s_)
            mine(t,[s_])
        elif x>=.97:
            for N in notes:
                for a in who[:2]:
                    if N.avk==a.avk or 'wPk' in P.off:
                        n0=len(P.runs); cnt['sweeps']+=1
                        if not sweep(P,ch,a,N.k,N): al.add('use.sweep')
                        if not forced: del P.runs[n0:]
    br=None; cnt['sweep owed']+=getattr(P,'sw',0); cnt['net checked']+=getattr(P,'nc',0)
    if forced and al: br=finder(listD(P,[tips[-1][0],ch],[(an,f,k==2) for an,f,k in forms],notes,plans,top=2**P.dd//E+3))
    return set(al),br
if __name__=='__main__':
    if (*sys.argv[1:2],len(sys.argv)) not in(('full',4),('power',3)): sys.exit('usage: search.py full FROM TO | power SEEDS')
    mode,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[-1])
    if mode=='full':
        def one(s): c=collections.Counter(); return s,sorted(walk(s,steps=60,cnt=c)[0]),c
        r=pmap(one,range(a,b)); bad=[x[:2] for x in r if x[1]]
        print('walks',b-a,'alarms',bad[:20],len(bad)); print(sorted(total(x[2] for x in r).items()))
    if mode=='power':
        T=RULES+INP+['N2idx i_an_e','N2idx i_an_e V8K i_mk_nk i_mk_rcm i_co_req']
        r=pmap(lambda o:next((s for s in range(a) if walk(s,off=tuple(o.split()),steps=60)[0]),None),T)
        for o,n in zip(T,r): print(o,n)
        k=len(RULES+INP); print('single mutants found',sum(n is not None for n in r[:k]),'of',k,'; joint mutants found',sum(n is not None for n in r[k:]),'of',len(T)-k)
