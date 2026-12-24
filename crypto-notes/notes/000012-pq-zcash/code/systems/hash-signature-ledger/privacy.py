# Privacy on free terms (a 256-bit ideal hash read back as terms).
# table FROM TO: what is shown and what opens, against the computed closure; pairs FROM TO: paired plays have equal laws over all orders (pairs with more than 150 orders are skipped);
# drop FROM TO: the same with one condition, the shuffle, or one or two hash inputs removed. ONE=1: each plan is released in one epoch only, on chains within the age bound.
import sys, random, collections, itertools
from attacks import *
ONE=os.environ.get('ONE')=='1'
class TP(Par):
    drop=()
    def H(s,t,*a):
        a=tuple(0 if (t,i) in s.drop else x for i,x in enumerate(a)); v=Par.H(s,t,*a); s.inv[v]=(t,a); return v
def flat(x):
    if isinstance(x,(tuple,list)):
        for y in x: yield from flat(y)
    elif isinstance(x,int): yield x
class World:
    def __init__(s,drop=(),salt=0,**k):
        P=s.P=TP.__new__(TP); P.inv={}; P.drop=drop; Par.__init__(P,nu=15,salt=salt,**k); s.acc=[Acct(P),Acct(P)]; s.atoms={a.sk for a in s.acc}; s.view=[]; s.place={}; s.c={}
    def z(s): z=s.P.fresh(); s.atoms.add(z); return z
    def node(s,x): return x in s.atoms or x in s.P.inv
    def show(s,kind,*xs):
        s.view.append((kind,xs)); s.c={}
        for x in flat(xs):
            if s.node(x): s.place.setdefault(x,len(s.place))
    def opn(s,x):
        if x not in s.c: s.c[x]=x in s.P.inv and all(s.known(y) for y in flat(s.P.inv[x][1]))
        return s.c[x]
    def known(s,x): return not s.node(x) or x in s.place or s.opn(x)
    def canon(s,x):
        if isinstance(x,(tuple,list)): return tuple(s.canon(y) for y in x)
        if not isinstance(x,int) or isinstance(x,bool) or not s.node(x): return x
        return (s.P.inv[x][0],s.canon(s.P.inv[x][1])) if s.opn(x) else ('#',s.place[x])
    def body(s,f): return (f.n,f.vb,f.id,f.ext,f.memo,f.As,f.l,f.e,f.pairs,f.fee,f.cmx)
    def job(s,pl,j):
        w=pl.ws[j]; c=len(pl.ws); P=s.P
        s.show('job',pl.hd.id,pl.hd.As[j-1],pl.hd.As[j],j==0,j==c-1,pl.hd.vb if j==0 else 0,w.prev,w.ga,w.rho,w.tau,w.g,w.aks,w.eb,w.new,w.clr,w.fn if j==c-1 else 0,
               [(a.kind,a.v,a.th)+((a.nk,a.psi,a.rcm) if a.kind=='s' else (a.kap,a.s,posnote(P,w,p)[3],posnote(P,w,p)[1])) for p,a in enumerate(w.pos)])
    def jobs(s,pl,j): s.show('jobS',pl.hd.As[j],j,s.P.tx(pl.hd),pl.owner.r,pl.ws[j].ga,s.P.rest(*pl.ops[j][1:]),pl.cells[j].bes,0,len(pl.ws))
    def steal(s,pl): s.show('steal',pl.fn,[(c.ze,c.tau,c.bes,[(a.th,a.N.pk,a.N.v,a.N.psi,a.N.rcm,a.get('s',0)) for a in c.acts]) for c in pl.cells],[o[3:] for o in pl.ops])
def rplan(R,s,a,pool,pks,n=None,vb=None,id=None,z=None,eb=9):
    "a random balanced request of account a, or None if 30 draws find none"
    for _ in range(30):
        m=n or R.randint(1,5); i=R.choice([0,R.randint(1,99)]) if id is None else id; ins=R.sample(pool,min(len(pool),R.randint(0,m))); tot=sum(N.v for _,N in ins)
        b=(-R.randint(0,9) if i else R.randint(0,min(tot,3))) if vb is None else vb; k=m-len(ins)
        if tot-b<0 or not(ins or i): continue
        c=sorted(R.randint(0,tot-b) for _ in range(k)); v=[y-x for x,y in zip([0]+c,c+[tot-b])]
        if max(v)<=30: return (ins,[(R.choice(pks),u) for u in v[1:]],(R.choice(pks),v[0],R.randint(0,v[0])),b,i)
SHOWN={('sk','corrupt'),('ak','job'),('nk','job'),('pk','addr'),('pk','open'),('th','job'),('s','job'),('ga','job'),('akfill','job'),('tau','job'),('rho','job'),('rk','job'),('B','job'),('rcm','open'),('rcm','job'),
       ('A','rel'),('pad','rel'),('A','open'),('A','job'),('pad','open'),('pad','job'),('kap','job'),('cm','rel'),('nf','list'),('nf','rel'),
       ('r','jobS'),('be','jobS'),('befill','jobS'),('ga','jobS'),('rest','jobS'),('tx','jobS')}
def table(seed,drop=(),steal=False,cnt=None):
    R=random.Random(seed); s=World(drop,seed,C=R.choice([1,2,3])); P=s.P; G=Chain(P); ad=[(a,k) for a in s.acc for k in (0,1)]; own={a.pk(k):(a,k) for a,k in ad}
    plans=[]; notes=[]; cor=set(); jobs=set(); rc=set(); keyj=set(); nfl=[]; zs=[]; bad=[]; reqs=[]; jS=set(); keyS=set(); rel=set(); safe=R.choice([None]+s.acc)
    def roles():
        "node -> (role, opens as the table says)"
        o={}; kk=lambda a,k:a in cor or (a,k) in keyj
        for a in s.acc:
            o[a.sk]=('sk',False)
            o[a.r]=('r',a in cor)
            for x in (a.vr,a.hk): o[x]=('key',a in cor)
        for a,k in ad: o[a.be(k)]=('be',a in cor); o[a.ak(k)]=('ak',a in cor or (a,k) in keyS); o[a.nk(k)]=('nk',a in cor); o[a.pk(k)]=('pk',kk(a,k))
        for pl,fees in plans:
            c=len(pl.ws); J=lambda j:(pl.hd.As[0],j%c) in jobs; JS=lambda j:(pl.hd.As[0],j) in jS
            o[P.tx(pl.hd)]=('tx',pl.hd.As[0] in rel or all(J(j) or J(j+1) or JS(j) or (j==c-1 and pl.fn[1] in rc) for j in range(c)))
            for j,(ce,w,op) in enumerate(zip(pl.cells,pl.ws,pl.ops)):
                o[w.ga]=('ga',False); o[op[0]]=('rk',J(j) or JS(j)); o[op[1]]=('B',J(j)); o[P.rest(*op[1:])]=('rest',J(j) or J(j+1)); o[pl.hd.As[j]]=('A',J(j) or J(j+1) or JS(j))
                if w.clr: o[w.tau]=('tau',False); o[w.rho]=('rho',J(j))
                for p in range(P.C):
                    if p>=len(ce.acts) or ce.acts[p].kind=='o': o[w.aks[p]]=('akfill',JS(j)); o[ce.bes[p]]=('befill',False)
                for a in ce.acts: o[a.th]=('th',False)
                for N,x in [(a.N,a.s) for a in ce.acts if a.kind=='o']+([(pl.chg(f),None) for f in fees] if j==c-1 else []):
                    if x: o[x]=('s',False); o[N.psi]=('pad',J(j))
                    o[N.rcm]=('rcm',False); o[P.kap(N.rcm,N.pk)]=('kap',N.rcm in rc); o[ncm(P,N)]=('cm',N.rcm in rc or J(j))
        for a,k,N,f in nfl: o[P.nf(nmk(P,a.full(k,N)),f)]=('nf',kk(a,k) and (N.get('host') or N.rcm in rc))
        return o
    for st in range(R.randint(4,22)):
        x=R.random(); n0=len(s.view); kw=[w for w in s.place]
        if x<.1: a,k=R.choice(ad); s.show('addr',a.pk(k))
        elif x<.2:
            c=[p for p in own if s.known(p)]
            if c: notes.append(Note(pk=R.choice(c),v=R.randint(0,9),psi=R.choice(kw+[7]),rcm=R.choice(kw+[8]),host=True))
        elif x<.45:
            a=R.choice(s.acc); q=rplan(R,s,a,[(own[N.pk][1],N) for N in notes if N.pk in own and own[N.pk][0] is a],list(own)+[55])
            if zs and R.random()<.3:
                z=R.choice(zs)
                if R.random()<.5 and reqs: a,q,z=R.choice(reqs)
            elif a is safe and R.random()<.6:
                z=R.choice(kw+[3,4])
                if steal=='reuse': zs.append(z)
            else: z=s.z(); zs.append(z)
            try:
                if q is not None: pl=a.plan(*q,z=z); plans.append((pl,{0})); reqs.append((a,q,z)); notes+=pl.outs()+[pl.chg(0)]
            except Refuse: pass
        elif x<.65 and plans:
            pl,fees=R.choice(plans); fee=R.randint(0,pl.fn[3]); e=R.randint(0,3); fees.add(fee); notes.append(pl.chg(fee)); nfl+=[(pl.owner,a.N.k,a.N,g) for c in pl.cells for a in c.acts if a.kind=='s' for g in (e,e+1)]; rel.add(pl.hd.As[0]); s.show('rel',s.body(pl.form(G,0,fee,e=e)))
        elif x<.75 and notes: N=R.choice(notes); rc.add(N.rcm); s.show('open',N.pk,N.v,N.psi,N.rcm)
        elif x<.82 and notes: N=R.choice(notes); a,k=own.get(N.pk) if N.pk in own and R.random()<.8 else R.choice(ad); f=R.randint(0,4); nfl.append((a,k,N,f)); s.show('list',f,P.nf(nmk(P,a.full(k,N)),f))
        elif x<.87 and plans:
            pl,_=R.choice(plans); j=R.randrange(len(pl.ws)); jS.add((pl.hd.As[0],j)); s.jobs(pl,j); keyS.update((pl.owner,a.N.k) for a in pl.cells[j].acts if a.kind=='s')
        elif x<.92 and plans:
            pl,_=R.choice(plans); j=R.randrange(len(pl.ws)); jobs.add((pl.hd.As[0],j)); s.job(pl,j)
            for a in pl.cells[j].acts:
                if a.kind=='s': keyj.add((pl.owner,a.N.k)); rc.add(a.N.rcm)
        elif x<.96: a=R.choice([a for a in s.acc if a is not safe]); cor.add(a); s.show('corrupt',a.sk)
        elif steal and plans:
            pl,_=R.choice(plans)
            if pl.owner in cor or steal=='early': s.steal(pl)
        read={a.r for a in s.acc}|{x for pl,_ in plans for x in pl.rd}
        for v,(t,a) in list(P.inv.items()):
            if not s.opn(v):
                cnt['guards']+=1
                if not any(not s.known(y) and y not in read for y in flat(a)): bad.append(('guard',t))
        if any(s.known(x) for pl,_ in plans for x in pl.rd): bad.append(('order coin known',))
        if steal: continue
        o=roles()
        for v,(r,op) in o.items():
            cnt['rows']+=1; cnt['open']+=bool(op)
            if bool(op)!=bool(s.opn(v)): bad.append(('opens',r))
        for kind,xs in s.view[n0:]:
            for v in flat(xs):
                if s.node(v) and not s.opn(v) and v not in kw and (o.get(v,('?',))[0],kind) not in SHOWN: bad.append(('shown',o.get(v,P.inv.get(v,'?'))[0],kind))
        cl=collections.defaultdict(set)   # repeats of nullifiers
        for a,k,N,f in nfl: cl[P.nf(nmk(P,a.full(k,N)),f)].add((a.pk(k),N.rcm,N.psi,f))
        if any(len(u)>1 for u in cl.values()): bad.append(('repeat','nf'))
        cl=collections.defaultdict(set)
        for (pl,_),(a,q,z) in zip(plans,reqs):
            for v in pl.hd.As+[N.psi for N in pl.outs()]+[N.rcm for N in pl.outs()]+[w.ga for w in pl.ws]: cl[v].add((a.sk,z,repr([(k,N.pk,N.v,N.psi,N.rcm) for k,N in q[0]]),repr(q[1:])))
        if any(len(u)>1 for u in cl.values()): bad.append(('repeat','plan'))
    return set(bad)
class Side:
    "runs one side of a script"
    def __init__(s,par,drop,orders=None):
        s.w=w=World(drop,0,**par); s.P=P=w.P; s.ch=[Chain(P)]; s.pl=[]; s.rel=[]; s.hn=[]; s.pks=[]; s.ev=Acct(P,False); w.atoms.add(s.ev.sk); w.show('eve',s.ev.sk); s.x=W.__new__(W); s.x.P=P; s.x.ev=s.ev; s.nf={}; s.pe={}
        it=iter(orders or []); P.force=lambda n:next(it,list(range(n)))
    def note(s,n): return s.hn[n[1]] if n[0]=='h' else s.pl[n[1]].chg(n[2]) if n[0]=='c' else s.pl[n[1]].byreq[n[2]]
    def pk(s,p): return s.w.acc[p[0]].pk(p[1]) if isinstance(p,tuple) else p
    def owner(s,N): return next(((i,k) for i,a in enumerate(s.w.acc) for k in (0,1) if a.pk(k)==N.pk),None)
    def do(s,m):
        "returns (verdict, facts that the game compares)"
        w,P=s.w,s.P; k=m[0]; pl=lambda x:w.place.get(x,'new') if w.node(x) else x
        if k=='addr': x=s.pk(m[1]); r=pl(x); w.show(k,x); s.pks.append(x); return 1,r
        if k=='give':
            _,i,v,id,co,c=m; d=s.x.D([[('o',s.pks[i],v,{'s':co,'rcm':co+1})]],vb=-v,id=id,tau=co+2); s.hn.append(d.outs()[0]); s.rel.append(d.form(s.ch[c],len(s.ch[c]))); return 1,0
        if k=='plan':
            _,a,ins,outs,chg,vb,id,eb,zz=m; zf=w.z(); f0=P.force; od=f0(len(ins)+len(outs)); P.force=lambda n:od
            try: p=w.acc[a].plan([(j,s.note(n)) for j,n in ins],[(s.pk(q),v) for q,v in outs],(s.pk(chg[0]),)+chg[1:],vb,id,eb=eb,z=zz or zf)
            except Refuse: p=None
            P.force=f0; w.show(k,p is not None)
            if p: acts=[x for c in p.cells for x in c.acts]; p.byreq=[acts[od[len(ins)+i]].N for i in range(len(outs))]; s.pl.append(p)
            return p is not None,p is not None and any(q.rd[0]==p.rd[0] for q in s.pl[:-1])
        if k=='rel':
            _,i,c,l,fee=m; p=s.pl[i]
            try: f=p.owner.prove(p,s.ch[c],l,fee)
            except Refuse: w.show(k,0); return 0,0
            sp=[(x,(i,j)) for j,a in enumerate(a for ce in p.cells for a in ce.acts) if a.kind=='s' for x in f.pairs[j]]
            rep=any(s.nf.setdefault(x,n)!=n for x,n in sp); one=s.pe.setdefault(i,f.e)==f.e; s.rel.append(f); w.show(k,c,w.body(f)); return 1,(rep,one)
        if k=='mine':
            try: s.ch.append(s.ch[m[1]].apply([s.rel[i] for i in m[2]]).skip(m[3])); ok=1
            except Refuse: ok=0; s.ch.append(s.ch[m[1]])
            w.show(k,ok); return ok,0
        N=s.note(m[1])
        if k=='open': r=(N.v,pl(N.pk),pl(N.rcm)); w.show(k,N.pk,N.v,N.psi,N.rcm); s.pks.append(N.pk); return 1,r
        a=w.acc[m[2][0]]
        if k=='list': x=P.nf(nmk(P,a.full(m[2][1],N)),m[3]); rep=x in s.nf; s.nf[x]='list'; w.show(k,m[3],x); return 1,rep
        if k=='credit': v=bool(a.accept(m[2][1],N,s.ch[m[3]])); w.show(k,v); return v,0
def replay(par,drop,sc,orders=None):
    s=Side(par,drop,orders)
    for m in sc: s.do(m)
    return s
def pair(seed,lax='',drop=(),cnt=None,fixed=False):
    R=random.Random(seed); E=R.choice([1,2]); par=dict(C=2,E=E,L=R.randrange(E),K=R.choice([2,4,12]) if not ONE else 2 if lax=='K' else R.choice([6,12])); sc=([],[]); S_=[Side(par,drop),Side(par,drop)]; ad=[(i,k) for i in (0,1) for k in (0,1)]; sz=[]; fees=collections.defaultdict(set); nxt=None; two=0
    for st in range(70):
        x=R.random(); s0=S_[0]; c=len(s0.ch)-1 if R.random()<.8 else R.randrange(len(s0.ch)); np_=len(s0.pl); fo=nxt if R.random()<.8 else None; nxt=None
        if st<8 and not fo: x=[.0,.1,.0,.1][st//2]
        if fo: x,c=fo
        h=len(s0.ch[c])
        names=[[('h',i) for i in range(len(s.hn))]+[('o',i,j) for i,p in enumerate(s.pl) for j in range(len(p.byreq))]+[('c',i,f) for i in fees for f in fees[i]] for s in S_]
        if x<.08 or not s0.pks: m=[('addr',R.choice(ad)) for _ in S_]
        elif x<.2: co=R.choice([10,20,1000+10*st]); m=[('give',R.randrange(len(s0.pks)),R.randint(1,6),co+500,co,c)]*2
        elif x<.36:
            if len(sz)>=4: continue
            n=R.randint(1,3); id=R.choice([0,0,0,300+st]); vb=-R.randint(0,6) if id else R.randint(0,2); m=[]
            for s,nm in zip(S_,names):
                a=R.randint(0,1); pool=[(s.owner(s.note(u))[1],Note(s.note(u),nm=u)) for u in nm if (s.owner(s.note(u)) or (9,))[0]==a and (s.w.acc[a].accept(s.owner(s.note(u))[1],s.note(u),s.ch[c]) or R.random()<.05)]
                for _ in range(12):
                    q=rplan(R,s,a,pool,ad+[55],n,vb,id)
                    if not m or not q or {v for _,v in q[1]}&{v for _,v in m[0][3]} or q[2][1]==m[0][4][1]: break
                if q: m.append(('plan',a,[(j,N.nm) for j,N in q[0]],q[1],q[2],vb,id,R.choice([3,9,9]),R.choice([0,0,1,2])))
            if len(m)<2: continue
        elif x<.56:
            if not np_: continue
            m=[('rel',np_-1 if fo else R.randrange(np_),c,h if R.random()<.7 else R.randint(0,h),R.choice([0,0,1,2]))]*2
        elif x<.78:
            if h>22: continue
            m=[('mine',c,[len(s0.rel)-1] if fo else R.sample(range(max(0,len(s0.rel)-4),len(s0.rel)),min(len(s0.rel),R.choice([0,1,1,1,2] if ONE else [0,0,1,1,2]))),R.choice([0,0,0,1,E] if ONE else [0,0,1,E,E]))]*2
        elif x<.88:
            if not np_: continue
            i=R.randrange(np_); cand=[[u for u in nm if u[0]!='h' and u[1]==i] for nm in names]; cand=[(u,v) for u in cand[0] for v in cand[1] if (u[0]==v[0]=='o' or u==v or lax=='kind') and (lax=='v' or S_[0].note(u).v==S_[1].note(v).v)]
            if not cand: continue
            m=[('open',u) for u in R.choice(cand)]
        else:
            if not names[0] or not names[1]: continue
            k='list' if x<.93 else 'credit'; y=R.randint(0,6) if k=='list' else c; m=[]
            for s,nm in zip(S_,names): u=R.choice(nm); m.append((k,u,s.owner(s.note(u)) or R.choice(ad),y))
        k=m[0][0]; (v0,f0),(v1,f1)=[s.do(u) for s,u in zip(S_,m)]; ok=v0==v1 or k=='mine'
        if k=='plan': ok=ok and not(f0 or f1)
        if k=='addr': ok=f0==f1 or lax=='pk'
        if k=='open': ok=(f0[1]==f1[1] or lax=='pk') and (f0[2]==f1[2] or lax=='rcm')
        if k=='list': ok=not(f0 or f1) or lax=='nf'
        if k=='rel':
            if lax!='K' and ONE and S_[0].P.ep(m[0][3])*2>par['K']: ok=False
            if lax!='K' and any(2*(s.P.ep(m[0][3])-i//par['E'])>par['K'] for s in S_ for ce in s.pl[m[0][1]].cells for x in ce.acts if x.kind=='s' for i,l in enumerate(s.ch[m[0][2]].lv) if ncm(s.P,x.N) in l): ok=False
            if ok and v0: ok=(not(f0[0] or f1[0]) or lax=='nf') and (f0[1] and f1[1] or lax=='e' or not ONE and len({sum(x.kind=='s' for ce in s.pl[m[0][1]].cells for x in ce.acts) for s in S_})==1)
            if ok and v0 and not f0[1]: two=1
        if not ok: S_=[replay(par,drop,u) for u in sc]; continue
        for u,y in zip(sc,m): u.append(y)
        cnt[k]+=1; cnt[k+' yes']+=bool(v0)
        if k=='plan': sz.append(len(m[0][2])+len(m[0][3])); cnt['plans with other kinds']+=len(m[0][2])!=len(m[1][2])
        if k=='rel' and v0: fees[m[0][1]].add(m[0][4])
        if v0 and k in('give','plan','rel'): nxt={'give':(.6,c),'plan':(.4,c),'rel':R.choice([(.6,c),(.8,c),(.4,c)]+[None,None]*(not ONE))}[k]
        if v0!=v1: return False
    od=list(itertools.product(*[list(itertools.permutations(range(n))) if not fixed else [tuple(range(n))] for n in sz]))
    if len(od)>150: cnt['skipped']+=1; return True
    law=[]
    for u in sc:
        L=collections.Counter()
        for o in od:
            try: s=replay(par,drop,u,list(o)); L[hash(s.w.canon(s.w.view))]+=1
            except IndexError: L['other verdict']+=1
        law.append(L)
    cnt['pairs']+=1; cnt['two epochs']+=two; cnt['two epochs, >1 view']+=two and len(law[0])>1; cnt['runs']+=2*len(od); cnt['pairs with >1 view']+=len(law[0])>1
    return law[0]==law[1] and 'other verdict' not in law[0]
if __name__=='__main__':
    if len(sys.argv)!=4 or sys.argv[1] not in('table','pairs','drop'): sys.exit('usage: privacy.py table|pairs|drop FROM TO')
    mode,a,b=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]); C=collections.Counter; srt=lambda c:dict(sorted(c.items()))
    def many(fn,seeds,**k):
        def one(s): c=C(); return fn(s,cnt=c,**k),c
        r=pmap(one,seeds); return [x[0] for x in r],total(x[1] for x in r)
    if mode=='table':
        for st in (False,True): r,c=many(table,range(a,b),steal=st); print('steal',st,'plays',b-a,srt(c),'mismatches',srt(total(r)))
        print('control steal before corrupt',srt(total(many(table,range(300),steal='early')[0])))
        print('control chosen z reused by an account that is corrupted',srt(total(many(table,range(600),steal='reuse')[0])))
        for d in [('link',0),('link',1),('nk',0),('mk',0),('mk',1),('mk',2),('mk',3),('nf',1),('pad',1),('rho',0),('sp',0),('out',0),('rk',0),('rng',0),('own',0),('own',1),('ak',1),('co',0),('co',1),('co',2),('pk',0),('pk',1)]:
            print('control drop',d,srt(total(many(table,range(300),drop=(d,))[0])))
    if mode=='pairs': r,c=many(pair,range(a,b)); print('scripts',b-a,'different laws',r.count(False),srt(c))
    if mode=='drop':
        for l in ['e','nf','v','pk','rcm','kind','K']: print('condition dropped',l,many(pair,range(a,b),lax=l)[0].count(False),'of',b-a,flush=True)
        print('no shuffle',many(pair,range(a,b),fixed=True)[0].count(False),flush=True)
        for d in [(('mk',0),),(('mk',0),('mk',1)),(('nf',1),),(('pad',1),('rho',0)),(('own',0),),(('co',0),)]: print('input dropped',d,many(pair,range(a,b),drop=d)[0].count(False),flush=True)
