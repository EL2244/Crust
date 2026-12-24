# random runs at daily rates on joint_wallet: one step is 16 blocks, 256 steps an epoch, three timed sessions a day
# usage: daily_runs.py load | loans | waits
import os,sys,random,copy,collections
from multiprocessing import Pool
import ledger; from ledger import *
import joint_wallet as W
MODES={'intact':'drop fork lent junk hostile kill','sleep':'drop fork lent junk sleep','net':'drop fork lent junk hostile sleep net','loss':'drop fork lent loss junk',
       'unnoticed':'drop fork lent roll clone','lender':'drop fork lent always','plain':'drop fork','alllent':'drop fork lent always home'}
class U: pass
def run(a):
    mode,seed,off,NB=a; P.E=256; P.lag=32; P.fin=6; W.setR(**{**dict(lagT=1,cap=40,b=1,TR=64,G=64,labs=1024,day=72),**off}); RT=float(os.environ.get('RT','1')); ledger.APPROVED.clear(); W.ASK.clear(); W.ASKT.clear(); W.WORD.clear(); SH=[]
    M=set(MODES[mode].split()); g=random.Random(seed); C=collections.Counter(); NC=int(os.environ.get('NC','3'))
    gen=Block(None,0).close(); tip=gen; tips=[]; srv=W.Server(); mempool=[]; held=[]; lent=[]; allf=[]; FP={}; plans=[]
    us=[]
    for i in range(3):
        u=U(); u.k=W.Keys(b'u%d-%d'%(i,seed)); u.mints={H('coin',seed,i,j):6000//NC for j in range(NC)}
        u.hosts=[W.Wallet(u.k,gen,dict(u.mints),g,'u%d'%i)]; u.debts=[]; u.book={}; u.snaps=[]; u.acc=[]; u.i=i; us.append(u)
    adv=W.Wallet(W.Keys(b'adv'),gen,{},g,'adv'); advbook=[]; nid=[0]
    def rel(f,hon=True):
        if not f: return
        allf.append(f)
        if hon and 'drop' in M and g.random()<.05: held.append(f); C['held']+=1
        else: mempool.append(f)
    def press(u,h,p):
        plans.append(p['plan']); C['press']+=1
        if p['lent'] and 'home' not in M: lent.append(p['plan']); C['LOANS']+=1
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
        # FIND by Sync alone: honest notes mined 48+ steps below the host's tip and not held
        for b in h.tip.path[-P.E:-48]:
            for f in b.forms:
                for o,cm,x in getattr(f.plan,'truth',[]):
                    if o in FP and FP[o][0] is u and cm not in h.notes and (cm,id(h)) not in late and (not h.wipe or b.l>h.wipe[0]): late.add((cm,id(h))); C['LATE']+=1
    late=set()
    def true_check(u,h):
        f0(u,h)
        C['backlog_syncs']+=bool(h.backlog); C['shown']+=len(h.shown_bal()); C['heldnotes']+=len(h.live())
        for n in h.shown_bal():
            cl='copy' if any(k!='known' for _,k in u.acc) else ('known' if u.acc else 'intact')
            if n.cm not in h.tip.leaf: C['FALSE_unmined_'+cl]+=1
            elif spent(h.tip,n): C['FALSE_spent_'+cl]+=1
    for u in us:
        for c,v in u.mints.items():   # the chain starts empty; a bundle with a fresh id issues each user's first notes
            p=u.hosts[0].mintcoin(c,v,g); plans.append(p['plan']); f=u.hosts[0].form(p,1); allf.append(f); mempool.append(f)
    for t in range(NB+2*P.E):
        fair=t>=NB; now=tip.l
        for u in us:
            if 'sleep' in M and not fair:
                if getattr(u,'zz',0)>t: continue
                if g.random()<.002: u.zz=t+g.randint(72,600); C['sleeps']+=1
            for h in u.hosts:
                if (t+8*u.i)%24==0 or t==3 or (t%2==0 and any(not d['done'] and d['first'] is None for d in u.debts)) or getattr(u,'zz',0)==t:
                    view=tip; W.TRUE[0]=tip; W.THIRD[0]=tip.l; srv.refuse=0; srv.lag=W.R.lagT
                    W.CLOCK[0]=max(tip.l,1)
                    if 'net' in M and not fair:
                        x_=g.random(); srv.lag=g.randint(0,W.R.b+2)
                        if x_<.1: srv.refuse=1
                        elif x_<.2: W.TRUE[0]=tip.path[max(tip.l-g.randint(1,P.E),0)]
                    if h.sync(srv,view,extra=not((t+8*u.i)%24==0 or t==3 or getattr(u,'zz',0)==t)): C['syncs']+=1; true_check(u,h)
                    if h.want or (tip.l-h.aud.l>=P.E+P.fin and mode not in ('intact','sleep')): C['audit_'+('event' if h.want else 'clock')]+=1; h.audit(srv,tip)
                    for d in u.debts:
                        if not d['done'] and u.hosts[d['h']] is h and h.final(d['id'],d['v'],d['text']): d['done']=True
            if not fair and t>3 and (g.random()<.7*RT/72 or (u.debts and u.debts[-1]['t0']==now-1 and g.random()<.3)):
                q=g.choice([x for x in us if x is not u])
                if q.i not in u.book or g.random()<float(os.environ.get('NEWA','.1')):
                    for _ in range(g.choice([1,1,1,7])): ad=issue(q)
                    u.book[q.i]=ad
                if q.i in u.book:
                    nid[0]+=1; u.debts.append(dict(id=nid[0],ad=u.book[q.i],v=g.randint(5,60),text=W.mktext(nid[0]),h=g.randrange(len(u.hosts)),done=False,t0=now,last=None,first=None,cl='intact'))
            for d in u.debts:
                if d['done'] or t>=NB+P.E or (u.hosts[d['h']].head is not tip): continue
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
                    C[p]+=1; C['REFD']+=not d.get('ref'); d['ref']=d.get('ref',0)+1
                    if p=='wait:labels' and d['cl']=='intact' and d['first'] is None: q_=FP[d['ad'][3]][0]; d['ad']=u.book[q_.i]=issue(q_); C['NEWADDR']+=1
                else:
                    if d['first'] is None and p['ad']: d['first']=now; C['asks']+=1; C['wh%03d'%min(d.get('ref',0),99)]+=1; C['waitblk']+=now-d['t0']; C['waited']+=now>d['t0']+1; C['w>6']+=now>d['t0']+6; C['w>72']+=now>d['t0']+72
                    d['last']=now; press(u,h,p)
            for h in u.hosts:
                for p in h.plans:
                    if not p['stop'] and h.head is tip and h.fate(p,h.tip)=='open': rel(h.form(p,g.randint(1,10)),not fair)
                if not fair and t>8 and h.head is tip and g.random()<.03:
                    p=h.pay(None,None,0,g,post=True)
                    if isinstance(p,dict): press(u,h,p); C['posts']+=1
            if fair: continue
            if ('roll' in M or 'clone' in M) and g.random()<.01: u.snaps=(u.snaps+[copy.deepcopy(g.choice(u.hosts))])[-4:]
            def hit(j,k):
                u.acc.append((now,k)); C['acc_'+k]+=1
                for d in u.debts:
                    if not d['done'] and d['h']==j and d['first'] is not None and d['cl']!='unnoticed': d['cl']=k
            if 'loss' in M and t>10 and g.random()<.001:
                j=g.randrange(len(u.hosts)); W.TRUE[0]=tip; W.THIRD[0]=W.CLOCK[0]=tip.l; srv.refuse=0; h=W.Wallet(u.k,gen,dict(u.mints),g,'u%d'%u.i); last=h.restore(srv,tip); u.hosts[j]=h; hit(j,'known'); C['restore_back']+=tip.l-last; true_check(u,h)
            if 'roll' in M and u.snaps and g.random()<.001: j=g.randrange(len(u.hosts)); u.hosts[j]=copy.deepcopy(g.choice(u.snaps)); hit(j,'unnoticed')
            if 'clone' in M and len(u.hosts)<2 and g.random()<.001: u.hosts.append(copy.deepcopy(u.hosts[0])); hit(0,'unnoticed')
        if not fair:
            if 'junk' in M and g.random()<.03 and allf: rel(W.junk(adv,allf,mempool+held,tip,g),False); C['junk']+=1
            if 'hostile' in M and g.random()<.02:
                if not advbook or g.random()<.2:
                    ad=issue(g.choice(us))
                    advbook.append(ad)
                hb=advbook
                if hb:
                    f,drop=W.hostile(adv,hb,tip,g); C['hostile']+=1
                    if drop: allf.append(f); held.append(f)
                    else: rel(f,False)
        extra=[]
        if held and g.random()<.01: extra+=[g.choice(held)]
        if lent and g.random()<.01: extra+=[prove(g.choice(lent),tip,10)]
        if t==NB+2 or t==NB+P.E+2: extra+=held+[prove(p,tip,10) for p in lent]
        extra=[f for f in extra if f]; allf+=extra
        if 'fork' in M and not fair and t>8 and g.random()<.01:
            C['forks']+=1; mx=P.fin-1
            old=[x for x in tips[-6:] if not tip.has(x) and x.has(tip.path[max(tip.l-mx,0)]) and x.has(hw)]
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
            C['CURSTUCK']+=h.tip.l-h.cur.l>P.E; C['HOMES']+=h.homes; C['stalls']+=h.stall; C['Told']+=h.told; C['wasted_rows']+=h.waste
            m=sum(1 for c in tr if c in ns and ns[c].v>0 and tip.leaf[c]<h.tip.l-1 and not spent(tip,ns[c]) and (c not in h.notes or c in h.gone))
            C['MISS']+=m; C['hosts']+=1; C['resync_hosts']+=m>0
            C['UNBACKED']+=sum(x[0].cm not in ns for x in h.live())
            C['lagsum']+=sum(h.credit[c][0]-tip.leaf[c]-1 for c in tr if c in h.credit); C['lagn']+=sum(c in h.credit for c in tr)
            for t_,ok in h.meas:
                if t_>NB//2: C['loans_asked']+=1; C['loans_home']+=not ok
            for j_,x_ in enumerate(h.rnd): C['RND%d'%j_]+=x_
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
def show(tag,r): print(tag,{k:v for k,v in r.items() if k in 'asks syncs acc_known acc_unnoticed sleeps cells lagsum lagn w>6 w>72'.split() or k.isupper() or k[:2]=='s_' or k[:3] in('wai','REP','TWI','FAL','ASK','AS_')},flush=True)
def waits(tag,r,step=32):   # a refused request is asked again after two steps
    d=r['debts_intact']; h=[(int(k[2:]),v) for k,v in r.items() if k[:2]=='wh']; w=sum(v for k,v in h if k)
    print(tag,'debts',d,'| of 100 wait %.1f'%(100*w/d),'| mean wait of those, blocks %.1f'%(step*sum(k*v for k,v in h)/max(w,1)),'| first payments of 100 %.1f'%(100*r['first']/d),'| strand',r.get('STRAND',0),'miss',r.get('MISS',0),'twice',r.get('TWICE_intact',0),flush=True)
if __name__=='__main__':
    if sys.argv[1:] not in (['load'],['loans'],['waits']): sys.exit('usage: daily_runs.py load|loans|waits')
    what=sys.argv[1]
    if what=='load':
        for rt,L_ in (('1',[('intact',{}),('sleep',{}),('net',{}),('loss',{}),('unnoticed',{}),('intact',{'lagT':2}),('intact',{'ownonly':0})]),('5',[('intact',{})])):
            os.environ['RT']=rt
            with Pool(int(os.environ.get('JOBS','1'))) as p:
                for m,off in L_:
                    r=tot(m,off,8,1536,p); show('%s sends a day, %s %s'%(rt,m,off),r)
                    if m=='intact' and not off:
                        a,b=r.get('RND2',0),r.get('RND7',0); print('  sends refused once %.0f%%; sessions over a quota %.0f%%, short ones over the name quota %.0f%%, the rest %.0f%%'%(100*r['REFD']/r['asks'],100*a/r['RND0'],100*b/r['RND6'],100*(a-b)/(r['RND0']-r['RND6'])),flush=True)
    if what=='loans':
        for na in ('.1','.02'):
            os.environ['NEWA']=na
            with Pool(int(os.environ.get('JOBS','1'))) as p:
                for t,o in (('final verdicts serve Parent',{}),('descent alone',dict(finalparent=0))):
                    r=tot('lender',o,16,3072,p); print('12 epochs, second half; new address chance',na,t,'| loans asked',r['loans_asked'],'proved at home %.0f%%'%(100*r.get('loans_home',0)/r['loans_asked']),flush=True)
    if what=='waits':
        for nc in '3','1':
            os.environ['NC']=nc
            with Pool(int(os.environ.get('JOBS','1'))) as p:
                for t,m,o in (('default rules','plain',{}),('every plan on descent alone','alllent',dict(home=0,merge=0,finalparent=0)),('every plan on descent or depth','plain',dict(loanrule='depth')),('same, with a final input','plain',dict(loanrule='final'))): waits('%d notes at the start, %s:'%(2*int(nc),t),tot(m,{**o,'word':4},44,1024,p))
