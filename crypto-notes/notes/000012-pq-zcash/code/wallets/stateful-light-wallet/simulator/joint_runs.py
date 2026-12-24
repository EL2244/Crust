# random runs of three users on joint_wallet under drops, forks, loans, lies, wipes, rollbacks and copies; toy epochs of 16 blocks
# usage: joint_runs.py RUNS BLOCKS base [modes]   or   RUNS BLOCKS ctl [flags]  (ctl flips one rule flag and prints the counters that move)
import os,sys,random,copy,collections
from multiprocessing import Pool
import ledger; from ledger import *
import joint_wallet as W
MODES={'intact':'drop fork lent junk hostile kill','sleep':'drop fork lent junk sleep','net':'drop fork lent junk hostile sleep net','netlie':'drop fork lent lie tip net','deep':'drop fork deep lent',
       'loss':'drop fork lent loss junk','netloss':'drop fork lent loss net sleep','clock':'drop fork lent loss clock','unnoticed':'drop fork lent roll clone','post':'drop fork loss falsepost junk',
       'lender':'drop fork lent always','all':'drop fork lent junk hostile lie loss roll clone falsepost kill'}
class U: pass
def run(a):
    mode,seed,off,NB=a; W.setR(**off); ledger.APPROVED.clear(); W.ASK.clear(); W.ASKT.clear(); W.WORD.clear(); SH=[]; slow=[0,0]
    M=set(MODES[mode].split()); W.R.belief='tip' in M; g=random.Random(seed); C=collections.Counter()
    gen=Block(None,0).close(); tip=gen; tips=[]; srv=W.Server(); mempool=[]; held=[]; lent=[]; allf=[]; FP={}; plans=[]
    us=[]
    for i in range(3):
        u=U(); u.k=W.Keys(b'u%d-%d'%(i,seed)); u.mints={H('coin',seed,i,j):2000 for j in range(3)}
        u.hosts=[W.Wallet(u.k,gen,dict(u.mints),g,'u%d'%i)]; u.debts=[]; u.book={}; u.snaps=[]; u.acc=[]; u.i=i; u.lied=False; us.append(u)
    adv=W.Wallet(W.Keys(b'adv'),gen,{},g,'adv'); advbook=[]; nid=[0]
    def rel(f,hon=True):
        if not f: return
        allf.append(f)
        if hon and 'drop' in M and g.random()<.3: held.append(f); C['held']+=1
        else: mempool.append(f)
    def press(u,h,p):
        plans.append(p['plan']); C['press']+=1
        if p['lent']: lent.append(p['plan']); C['LOANS']+=1
        C['INS']+=len(p['plan'].ins)
        rel(h.form(p,g.randint(1,5)))
    def issue(q):
        h=g.choice(q.hosts); ad=h.issue()
        FP[W.fpof(ad)]=(q,ad); return ad
    def mine(par,fs,p=1.0):
        b=Block(par,0); fs=list(fs); g.shuffle(fs)
        for f in fs:
            if g.random()<p: b.add(f)
        return b.close()
    def f0(u,h):
        # FIND by Sync alone: honest notes mined 8+ blocks below the host's tip and not held
        for b in h.tip.path[-P.E:-8]:
            for f in b.forms:
                for o,cm,x in getattr(f.plan,'truth',[]):
                    if o in FP and FP[o][0] is u and cm not in h.notes and (cm,id(h)) not in late and (not h.wipe or b.l>h.wipe[0]): late.add((cm,id(h))); C['LATE']+=1
    late=set()
    def true_check(u,h,lie):
        f0(u,h)
        C['backlog_syncs']+=bool(h.backlog); C['shown']+=len(h.shown_bal()); C['heldnotes']+=len(h.live())
        for n in h.shown_bal():
            cl='lie' if u.lied else ('copy' if any(k!='known' for _,k in u.acc) else ('known' if u.acc else 'intact'))
            if n.cm not in h.tip.leaf: C['FALSE_unmined_'+cl]+=1
            elif spent(h.tip,n): C['FALSE_spent_'+cl]+=1
    for u in us:
        for c,v in u.mints.items():   # the chain starts empty; a bundle with a fresh id issues each user's first notes
            p=u.hosts[0].mintcoin(c,v,g); plans.append(p['plan']); f=u.hosts[0].form(p,1); allf.append(f); mempool.append(f)
    for t in range(NB+3*P.E):
        fair=t>=NB; now=tip.l
        for u in us:
            if 'sleep' in M and not fair:
                if getattr(u,'zz',0)>t: continue
                if g.random()<.04: u.zz=t+g.randint(5,30); C['sleeps']+=1
            for h in u.hosts:
                if fair or g.random()<.6:
                    view=tip; lie=False; W.TRUE[0]=tip; W.THIRD[0]=tip.l; srv.refuse=0; srv.lag=W.R.lagT
                    if 'clock' in M and not fair and slow[0]<=t and g.random()<.01: slow[:]=[t+g.randint(2,P.E),g.randint(1,P.E)]
                    W.CLOCK[0]=max(tip.l-(slow[1] if slow[0]>t and not fair else 0),1)
                    if 'net' in M and not fair:
                        x_=g.random(); srv.lag=g.randint(0,W.R.b+2)
                        if x_<.1: srv.refuse=1
                        elif x_<.2: W.TRUE[0]=tip.path[max(tip.l-g.randint(1,P.E),0)]
                    if 'lie' in M and not fair and g.random()<.15:
                        lie=True; u.lied=True; x=g.random(); rec=[f for b in tip.path[-6:] for f in b.forms]
                        if 'tip' in M and g.random()<.5:   # believed tip: any fork point, any length, invalid blocks
                            view=tip.path[max(tip.l-g.randint(0,2*P.fin),0)]; L_=tip.l+g.choice([-3,0,3,8,8,3*P.E]); pr=g.choice([0,.3,.7])
                            while view.l<L_:
                                b_=Block(view,0)
                                for f_ in held[-8:]+allf[-20:]:
                                    if g.random()<pr: b_.add(f_,True)
                                view=b_.close(); pr/=2
                            C['tiplies']+=1
                        elif x<.2: W.swap(srv,h,tip,g,*([1] if 'tip' in M else []))
                        elif x<.4 and rec: srv.omit={g.choice(rec).txid}
                        elif x<.55 and rec: srv.spoil={g.choice(rec).txid}
                        elif x<.7 and held: srv.plant=[g.choice(held)]
                        else:
                            d=g.randint(0,min(2,tip.l)); view=tip.path[tip.l-d]
                            for _ in range(d+1+g.randint(0,1)): view=mine(view,held+allf[-20:],.6)
                            tips.append(view)
                    if h.sync(srv,view,extra=not fair and (t+u.i)%3!=0 and getattr(u,'zz',0)!=t): C['syncs']+=1; true_check(u,h,lie)
                    srv.clear()
                    if not lie and (h.want or (tip.l-h.aud.l>=P.E+P.fin and mode not in ('intact','sleep'))): C['audit_'+('event' if h.want else 'clock')]+=1; h.audit(srv,tip)
                    for d in u.debts:
                        if not d['done'] and u.hosts[d['h']] is h and h.final(d['id'],d['v'],d['text']): d['done']=True
            if not fair and t>3 and g.random()<.3:
                q=g.choice([x for x in us if x is not u])
                if q.i not in u.book or g.random()<.1:
                    for _ in range(g.choice([1,1,1,7])): ad=issue(q)
                    u.book[q.i]=ad
                if q.i in u.book:
                    nid[0]+=1; u.debts.append(dict(id=nid[0],ad=u.book[q.i],v=g.randint(5,60),text=W.mktext(nid[0]),h=g.randrange(len(u.hosts)),done=False,t0=now,last=None,first=None,cl='intact'))
            for d in u.debts:
                if d['done'] or t>=NB+P.E: continue
                if len(u.hosts)>1 and g.random()<.05: d['h']=g.randrange(len(u.hosts)); d['cl']='unnoticed' if d['first'] is not None else d['cl']
                h=u.hosts[d['h']]
                if d['last'] is not None and now-d['last']<3: continue
                x=g.random()
                if d['last'] is not None and x<.15 and not fair:
                    if h.status(d['id'])=='open':
                        p=h.pay(d['id'],None,0,g)
                        if isinstance(p,dict): press(u,h,p); C['void']+=1; d['last']=now
                    continue
                if d['last'] is not None and x<.6 and h.status(d['id'])=='open' and h.canform(d['id']): d['last']=now; continue
                kill='kill' in M and g.random()<.05
                p=h.pay(d['id'],d['ad'],d['v'],g,lent='lent' in M and (g.random()<.2 or 'always' in M),text=d['text'],kill=kill,maybe=d['cl']!='intact' and d.get('w') is not h.wipe)   # the user marks only the first request after each noticed loss
                if isinstance(p,dict): d['w']=h.wipe
                if p=='paid': d['done']=h.final(d['id'],d['v'],d['text']); d['last']=now
                elif isinstance(p,str):
                    C[p]+=1
                    if p=='wait:labels' and d['cl']=='intact' and d['first'] is None: q_=FP[d['ad'][3]][0]; d['ad']=u.book[q_.i]=issue(q_); C['NEWADDR']+=1
                else:
                    if d['first'] is None and p['ad']: d['first']=now; C['asks']+=1; C['waitblk']+=now-d['t0']; C['waited']+=now>d['t0']
                    d['last']=now; press(u,h,p)
            for h in u.hosts:
                for p in h.plans:
                    if not p['stop'] and g.random()<(.5 if fair else .15) and h.fate(p,h.tip)=='open': rel(h.form(p,g.randint(1,10)),not fair)
                if not fair and t>8 and g.random()<.04:
                    p=h.pay(None,None,0,g,post=True)
                    if isinstance(p,dict): press(u,h,p); C['posts']+=1
            if fair: continue
            if ('roll' in M or 'clone' in M) and g.random()<.2: u.snaps=(u.snaps+[copy.deepcopy(g.choice(u.hosts))])[-4:]
            def hit(j,k):
                u.acc.append((now,k)); C['acc_'+k]+=1
                for d in u.debts:
                    if not d['done'] and d['h']==j and d['first'] is not None and d['cl']!='unnoticed': d['cl']=k
            if 'loss' in M and t>10 and g.random()<.015:
                j=g.randrange(len(u.hosts)); W.TRUE[0]=tip; W.THIRD[0]=W.CLOCK[0]=tip.l; srv.refuse=0; h=W.Wallet(u.k,gen,dict(u.mints),g,'u%d'%u.i); last=(h.killed(srv,tip) or C.update(kills=1) or 0) if g.random()<.3 else h.restore(srv,tip); u.hosts[j]=h; hit(j,'known'); C['restore_back']+=tip.l-last; true_check(u,h,False)
            if 'roll' in M and u.snaps and g.random()<.015: j=g.randrange(len(u.hosts)); u.hosts[j]=copy.deepcopy(g.choice(u.snaps)); hit(j,'unnoticed')
            if 'clone' in M and len(u.hosts)<2 and g.random()<.015: u.hosts.append(copy.deepcopy(u.hosts[0])); hit(0,'unnoticed')
            if 'falsepost' in M and t>20 and g.random()<.02: rel(W.falsepost(adv,u.hosts[0],tip,g),False); u.lied=True; C['falseposts']+=1
        if not fair:
            if 'junk' in M and g.random()<.3 and allf: rel(W.junk(adv,allf,mempool+held,tip,g),False); C['junk']+=1
            if 'hostile' in M and g.random()<.25:
                if not advbook or g.random()<.2:
                    ad=issue(g.choice(us))
                    advbook.append(ad)
                hb=advbook
                if hb:
                    f,drop=W.hostile(adv,hb,tip,g); C['hostile']+=1
                    if drop: allf.append(f); held.append(f)
                    else: rel(f,False)
        extra=[]
        if held and g.random()<.15: extra+=[g.choice(held)]
        if lent and g.random()<.1: extra+=[prove(g.choice(lent),tip,10)]
        if t==NB+2 or t==NB+P.E+2: extra+=held+[prove(p,tip,10) for p in lent]
        extra=[f for f in extra if f]; allf+=extra
        if 'fork' in M and not fair and t>8 and g.random()<.1:
            C['forks']+=1; mx=P.fin-1 if 'deep' not in M else 3*P.fin
            old=[x for x in tips[-6:] if not tip.has(x) and x.has(tip.path[max(tip.l-mx,0)]) and ('deep' in M or x.has(hw))]
            if old and g.random()<.5: b=g.choice(old)
            else: b=tip.path[max(tip.l-g.randint(1,mx),2)]
            tips.append(tip); pr=g.choice([.15,.5]); cand=allf[-40:]
            while b.l<=tip.l:
                lp=[f for f in (prove(p,b,10) for p in lent[-6:]) if f and f.e>=f.plan.emax-1]; SH+=lp
                b=mine(b,cand+lp,pr)
            tip=b; mempool=[f for f in allf[-40:] if f not in held]
        else: tip=mine(tip,mempool+extra,1 if fair else .8)
        hw=tip.path[max(tip.l-P.fin+1,0)]
        mined={f.txid for b in tip.path[-2*P.E:] for f in b.forms}
        mempool=[f for f in mempool if f.txid not in mined and tip.l<=end(f.e)]
    # end-of-run checks
    mf=[f for b in tip.path for f in b.forms]; hon={p.txid for p in plans}
    for u in us:
        ns,ch=W.resync(u.k,tip)
        tr={}
        for f in mf:
            if f.txid in hon:
                for o,cm,x in f.plan.truth:
                    if o==u.k.seed or (o in FP and FP[o][0] is u): tr[cm]=f
                if f.plan.owner is u.k: tr[f.cmchg]=f
        C['truth']+=len(tr); C['STRAND']+=sum(c not in ns for c in tr)
        for h in u.hosts:
            C['TRIG']+=h.trig; C['CURSTUCK']+=h.tip.l-h.cur.l>P.E; C['HOMES']+=h.homes; C['stalls']+=h.stall
            for j_,x_ in enumerate(h.rnd): C['rnd%d'%j_]+=x_
            C['Told']+=h.told; C['wasted_rows']+=h.waste
            m=sum(1 for c in tr if c in ns and ns[c].v>0 and tip.leaf[c]<h.tip.l-1 and not spent(tip,ns[c]) and (c not in h.notes or c in h.gone))
            if m: h.sync(srv,tip); h.aud=gen; h.base=0; h.foreign=False; h.gone={c:x for c,x in h.gone.items() if x[1]!=b'?'}; h.h={}; h.closed=0; h.cur=gen; h.want=True; h.audit(srv,tip); C['SCAN_ONLY']+=sum(1 for c in tr if c in ns and ns[c].v>0 and not spent(tip,ns[c]) and (c not in h.notes or c in h.gone))
            C['MISS']+=m; C['hosts']+=1; C['resync_hosts']+=m>0
            C['UNBACKED']+=sum(x[0].cm not in ns for x in h.live())
        for d in u.debts:
            k=len({f.txid for f in mf if f.txid in hon and f.plan.debt==d['id'] and f.plan.ispay})
            C['debts_'+d['cl']]+=1; C['paid']+=k>0; C['TWICE_'+d['cl']]+=k>1; C['UNPAID']+=k==0; C['Wait2E']+=(d['first'] if d['first'] is not None else tip.l-2*P.E)-d['t0']>2*P.E; C['said_paid_not']+=d['done'] and k==0
    bad={n.nf(e_):n for f in allf+SH if f.txid in hon for n in f.plan.ins for e_ in (f.e,f.e+1) if n.nf(e_) in W.ASK}
    for w_,n in bad.items(): u_=us[int(W.ASK[w_][1])]; C['ASKSHOWN_'+('word' if n.mk in W.WORD else 'acc' if u_.acc else 'intact')]+=1
    mw={w_:b.l for b in tip.path for f in b.forms for p_ in f.pairs for w_ in p_}
    for w_,n in bad.items():
        if n.mk not in W.WORD: C['AS_'+('unmined' if w_ not in mw else 'minedbefore' if mw[w_]<=W.ASKT[w_] else 'minedafter')]+=1
    C['cells']+=len(W.ASK)
    for u in us:
        for h in u.hosts:
            for k_,v_ in h.c.items(): C['s_'+k_]+=v_
            C['UNUSABLE']+=sum(1 for n,b,K in h.live() if n.v>10 and h.anc().has(b) and not spent(tip,n) and not h.usable(n,b))
    cnt=collections.defaultdict(set)
    for f in mf:
        if f.txid in hon:
            for kind,tg in W.ktags(f): cnt[(kind,tg)].add(f.txid)
    for (kind,tg),v in cnt.items(): C['REP_chain_'+kind]+=len(v)>1
    cnt=collections.defaultdict(set)
    for f in allf:
        if f.txid in hon:
            for kind,tg in W.ktags(f): cnt[(kind,tg)].add(f.txid)
    for (kind,tg),v in cnt.items(): C['rep_pool_'+kind]+=len(v)>1
    C['mined']+=sum(f.txid in hon for f in mf); C['first']+=sum(f.txid in hon and len(f.memo)>L and f.plan.ispay for f in mf)
    C['PADREUSE']+=W.padreuse([f for f in allf if f.txid in hon])
    return {k:v for k,v in C.items() if v}
def tot(mode,off,n,NB,workers):
    T=collections.Counter()
    for r in workers.map(run,[(mode,s,off,NB) for s in range(n)]): T.update(r)
    return dict(sorted(T.items()))
if __name__=='__main__':
    if len(sys.argv)<4 or sys.argv[3] not in ('base','ctl') or min(map(int,sys.argv[1:3]))<1 or not set(','.join(sys.argv[4:5]).split(','))<={'',*(MODES if sys.argv[3]=='base' else W.CONTROLS)}: sys.exit('usage: joint_runs.py RUNS BLOCKS base|ctl [modes or rules]')
    n=int(sys.argv[1]); NB=int(sys.argv[2]); what=sys.argv[3]
    with Pool(int(os.environ.get('JOBS','1'))) as workers:
        if what=='base':
            A=collections.Counter()
            for m in (sys.argv[4].split(',') if len(sys.argv)>4 else MODES): r=tot(m,{},n,NB,workers); A.update(r); print(m,r,flush=True)
            print('notes',A['truth'],'| not found by a scan from the seed',A['STRAND'],'| missed by the wallet',A['MISS'],'| stuck cursors',A['CURSTUCK'],'| intact debts paid twice',A['TWICE_intact'])
        else:
            base={}
            for rule,ms in W.CONTROLS.items():
                if len(sys.argv)>4 and rule not in sys.argv[4].split(','): continue
                for m in ms.split():
                    if m not in base: base[m]=tot(m,{},n,NB,workers)
                    r=tot(m,{rule:int(not W.DEF[rule])},n,NB,workers)
                    print(rule,m,{k:(base[m].get(k,0),r.get(k,0)) for k in sorted(set(r)|set(base[m])) if k[0].isupper() and k!='UNPAID' and r.get(k,0)!=base[m].get(k,0)},flush=True)
