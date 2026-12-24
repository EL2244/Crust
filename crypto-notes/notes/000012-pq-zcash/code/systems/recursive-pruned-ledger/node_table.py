# Random moves on public-memo plans (argument: plays): the closure on real calls against the table of what is shown and what opens.
import random, collections, sys
from rule_attacks import *
from memo_pairs import sm, flat
def play(seed,cnt):
    R=random.Random(seed); row=['qu','sp','cy','e'][seed%4]; t=R.choice([1,2] if row=='qu' else [1,2,3]); w=mk(row,(),acct=(t,min(2*t-1,4),0),salt=seed); P=w.P; H0=P.H; at_={}
    P.H=lambda tg,*a:at_.setdefault((tg,a),P.fresh()) if tg=='eta' or (tg in('al','tk') and a[1:]==(9,)) else H0(tg,*a)   # eta', host keys: coins of their own
    a,b=w.al,w.bo; ns=w.give(a,9,8); w.wait(1); h=len(w.ch); sh=[]; pl=[]; km=set(); seeds=set(); vrs=set(); parts=set(); caches=set(); M=collections.defaultdict(set)
    for i in range(2):
        k=R.randint(1,3); o=[(b.pk(i),2),(a.pk(1),1),(0,0)][:k]; s_=sum(x[1] for x in o); tmp=R.random()<.25
        d=a.plan([],o+[(0,0)]*(3-k),(a.pk(2),1,1),vb=-s_-1,id=50+i,exp=30) if tmp else a.plan([(0,ns[i])],o,(a.pk(2),ns[i].v-s_,1),exp=30); f=d.form(w.ch,h); w.ch.close([f]); pl.append((d,f)); [P.H('inp',0,ncm(P,x.N)) for c in d.cells for x in c.acts if x.kind=='s']
    sk=lambda A,i:A.devs[i].sub(int(A.t>1),A.ro.label if A.t>1 else 0); rr=lambda A,i:P.H('key',sk(A,i),5,1)
    def key(A): km.add(A.avk); sh.extend([A.hv]+[x for i,k in enumerate(A.ks) for x in(rr(A,i),k[1])])
    sh+=[a.ro.label,b.ro.label] if t>1 else []; [root(P,[f],w.ch.anc[h][0]) for d,f in pl]; sh+=[x for y in w.ch.anc for x in y]+[x for l_ in w.ch.lv for x in l_]; given=R.random()<.5; sh+=[x for N in ns for x in((N.pk,N.psi,N.rcm) if given else ())]
    for _ in range(R.randint(1,3)):
        m=R.choice(['rel','job','jobs','jobs','req','view','cache','cor','open','host']); n=R.randrange(2); d,f=pl[n]; c=len(f.As); j=R.randrange(c); s,v=f.SW[j],f.VW[j]; ce=d.cells[j]; M[m].add((n,j)); cnt[m]+=1
        if m=='rel': sh+=f.As+flat(tuple(f.pairs))+[f.cmx]+([f.ot] if P.R.eo else [])
        if m=='job': sh+=[f.As[j],f.As[j-1],v.ga,v.rho]+v.aks+list(v.prev)+([v.tau,v.g] if v.clr else [])+flat(tuple(f.pairs[j*2:j*2+2]))+[x[k] for x in v.pos for k in(('th','nk','rcm','psi') if x.kind=='s' else('th','s','kap'))]+([v.fn[0],f.cmx] if j==c-1 else [])
        if m=='jobs':
            key(ce.A); sh+=[f.As[j],s.avk,s.rest]+s.bes
            sh+=[f.ot,P.fS(f,0),P.cc(f),s.ze]+[x.a for x in s.rows] if P.R.eo else [f.As[j-1],P.tx(f),s.ga]+([s.z,s.zP,s.restP,s.beP]+s.aksP if ce.wide else [])
        if m=='req':
            key(a); i=a.Q()[0]; cd,tg=a.cards[i]; sh+=f.As+[cd.root,cd.key,tg,d.fn[0],d.fn[1]]+[x for q in d.cells for x in [q.ze,q.rho]+q.bes+[y for u in q.acts for y in(u.th,u.N.pk,u.N.psi,u.N.rcm)]]+([d.eta] if P.R.eo and not d.tmp else [])+([d.tmp] if d.tmp else [])
            if t>1: sh.append(a.vr); vrs.add(a.avk)
        if m in('view','host'): A=R.choice([a,b]) if m=='view' or t<2 else a; key(A); sh+=[A.avk,A.vr]; vrs.add(A.avk)
        if m=='cor': A=R.choice([a,b]); i=R.randrange(len(A.devs)); seeds.add((A.avk,i)); key(A); sh.append(A.devs[i].seed); vrs.add(A.avk)
        if m in('cor','host') and A.t>1: sh+=A.ro.parts; parts.add(A.avk)
        if m=='cache':
            ka=P.ka(nmk(P,ns[n])); ca=hs(P,w.ch.anc[h][0],w.ch.op(h),w.ch.anc[h][0],[],[(ka,0,1)],[w.ch.read(P.fin(ka,0),0,9).cp(ka=ka,live=True,go=False,out=0)]); sh+=[nmk(P,ns[n]),croot(P,ca)]; caches.add(n); M['cr'].add(croot(P,ca))
        if m=='open': N=R.choice(d.outs()+[d.chg(0)]); sh+=[N.pk,N.psi,N.rcm]
    for A in(a,b):
        for i in range(len(A.devs)): rr(A,i)
    call={x:k for k,x in P.memo.items()}; K=set(sh); op=set(); ch=True
    while ch:
        ch=False
        for x,(tg,ar) in call.items():
            if x not in op and all(sm(y) or y in K for y in flat(ar)): op.add(x); K.add(x); ch=True
    bad=set()
    def ck(name,x,kn,o):
        cnt['rows']+=1; cnt[name+' known']+=x in K
        if kn is not None and (x in K)!=bool(kn or o): bad.add((name,'known',x in K))
        if (x in op)!=bool(o): bad.add((name,'opens',x in op))
    for A in(a,b):
        k=A.avk in km; ck('avk',A.avk,k,k); ck('kr',A.root,k,k); ck('hv',A.hv,k,A.avk in vrs); ck('vr',A.vr,A.avk in vrs,A.avk in parts if A.t>1 else (A.avk,0) in seeds)
        for i,D_ in enumerate(A.devs):
            z=(A.avk,i) in seeds; ck('seed',D_.seed,z,0); [ck('s1..',x,0,z) for x in(P.H('base',D_.seed),P.H('eo',D_.seed),sk(A,i),D_.sub(3),call[A.ks[i][1]][1][0])]; ck('r',rr(A,i),k,z); ck('token key',A.ks[i][1],k,z); ck('leaf',A.lv[i],k,k)
            ck('MAC',A.cards[i][1],A is a and M['req'] and i==a.Q()[0],z); A.t>1 and ck('part',A.ro.parts[i],A.avk in parts,z)
    for n,(d,f) in enumerate(pl):
        c=len(f.As); on=lambda m,j=None:any(x[0]==n and j in(None,x[1]) for x in M[m]); rq=on('req'); eo=P.R.eo; allA=all(x in K for x in f.As)
        if d.tmp: T=d.cells[0].A; ck("r'",rr(T,0),on('jobs'),0); ck("avk'",T.avk,rq or on('jobs'),on('jobs')); ck("hv'",T.hv,on('jobs'),0)
        if eo: al=d.cells[0].rs[0].a; lk=d.tw.a==al; ck("eta'",d.eta,rq and not d.tmp,0); ck('eta',al,on('jobs'),rq and not d.tmp); ck('ot',f.ot,on('rel') or on('jobs'),lk and (rq or on('jobs'))); ck('s0',P.fS(f,0),on('jobs'),allA); ck('cc',P.cc(f),0,on('rel') or on('jobs') or (f.ot in K and allA))
        if on('rel'): ck('root',root(P,[f],w.ch.anc[h][0]),1,1)
        for j,(ce,v) in enumerate(zip(d.cells,f.VW)):
            nx=(j+1)%c; th=ce.wide and (on('jobs',j) or on('jobs',nx)); zk=rq or (eo and on('jobs',j)) or th; ce.wide and ck('theta',ce.z0,th,0); ck('zeta',ce.ze,zk,th); ck('gamma',v.ga,on('job',j) or on('jobs',j),zk)
            ck('A',f.As[j],None,on('job',j) or on('job',nx) or on('jobs',j) or rq or th)
            for p,x in enumerate(ce.acts):
                if x.kind=='o': ck('pad',x.N.psi,None,on('job',j)); ck('s',x.s,on('job',j),0)
                else: N=ns[n]; four=all(y in K for y in(N.ak,N.nk,N.rcm,N.psi)); ck('mk',nmk(P,N),n in caches,four); ck('nf',f.pairs[j*2+p][0],None,four or n in caches); ck('name',P.H('inp',0,ncm(P,N)),0,ncm(P,N) in K)
        if P.R.au=='cycle' and on('jobs'): [ck('ok',x,1,1) for x,(tg,ar) in call.items() if tg=='ok' and ar[2]==P.msg(P.tx(f),0,c)]
    [ck('cache',x,1,1) for x in M['cr']]; [ck('coin',x,None,0) for x,(tg,ar) in call.items() if tg=='co' and ar[0]==a.hk]
    return bad
def one(s): c=collections.Counter(); return play(s,c),c
n=int(sys.argv[1]); r,c=map(total,zip(*pmap(one,range(n)))); print('plays',n,'rows tested',c['rows'],'mismatches',dict(r)); print({k:v for k,v in sorted(c.items()) if k!='rows'})
