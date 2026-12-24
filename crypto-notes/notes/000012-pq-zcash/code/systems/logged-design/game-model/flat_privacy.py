# environment, halts and differ for the flat design
from flat_ledger import *
class ZF:
    def __init__(s,seed,cls):
        reset(seed); w.cnt=getattr(w,'cnt',None) or collections.Counter(); s.R=R=random.Random(seed); s.n=0; po=R.choice([.4,.8,.95]); s.o=lambda: R.random()<po; ao=[s.o(),s.o()]; mk={}
        for u in [(A,i) for A in (0,1) for i in range(J)]: nk=s.o(); mk[u]=dict(nk=nk,bl=nk and ao[u[0]] and R.random()<.85,dk=R.random()<.35)
        s.mk=mk; s.W=cls(seed,mk); s.V=[]; s.M=[]; s.T=[Tp(None,())]; s.pool=[]; s.prs=[]; s.ows=[]; s.chg=[]; s.jobs=[]; s.nms=[]; s.pl={}; s.rc=[]; s.ro={}; s.zp=(s.z(),H('ek',s.z(),1))
    def z(s): s.n+=1; return H('$z',s.n)
    def do(s,k,*a):
        y=getattr(s.W,k)(*a); s.V.append((k,y if k!='Post' else (a[1],bool(y)))); I_=isinstance(s.W,IF); w.cnt[k]+=I_ and y is not None
        if I_: s.ro={i:o[6] for i,o in enumerate(s.W.nt)}
        s.M.append((k,a,y,(set(s.W.sh),list(s.W.ka),dict(s.ro)) if I_ else (len(s.W.pl),len(s.W.nt)))); return y
    def tip(s): return s.T[-1] if s.R.random()<.75 else s.R.choice(s.T[-4:])
    def post(s,t,b):
        n=s.do('Post',t,tuple(b))
        if n: s.T.append(n); s.do('Scan',n)
    def step(s,RO):
        R=s.R; k=R.choices(range(8),[3,2,5,5,3,6,3,2])[0]; t=s.tip(); u=R.choice(list(s.mk)); ro=RO(len(s.M))
        if k==0:
            j=R.randrange(3)
            if (j==0 and u[1]) or (j==1 and s.mk[u]['dk']) or (j==2 and s.mk[u]['nk']):
                y=s.do('Show',j,u)
                if j==0: s.prs.append((y,u))
        if k==1 and ro:
            i=R.choice(list(ro)); s.nms.append(s.do('List',i,er(t.t)))
            if ro[i]: pk,v,rc=s.do('Tell',i); s.rc.append(rc); s.ows+=[(f.ent[j],H('ow',rc,pk),v) for f in s.pool for j in (1,2) if f.cm[j] is mkcm(H('ow',rc,pk),f.a,j,v)]; s.chg+=[(f,H('ow',rc,pk),0) for f in s.pool if f.cm[0] is mkcm(H('ow',rc,pk),f.a,0,v)]
        if k==2:
            A=u[0]; c=[x for x in s.do('Scan',t) if x[2][0]==A and (x[5] or R.random()<.1)]; c=R.sample(c,min(len(c),R.randint(0,2))); outs=[]; rc=[s.o()]
            for _ in range(R.randint(0,2)):
                v=R.choice(list(s.mk)); j=R.randrange(5) if s.prs else 0; (pk,ek),v2=R.choice(s.prs or [(s.zp,0)]); a,op=[(v,s.mk[v]['dk']),((pk,ek),v2 and s.mk[v2]['dk']),((pk,H('ek',ek.a[0],2)),1),((s.zp[0],ek),1),(s.zp,1)][j]
                if R.random()<.03: a,op=(s.W.Luck(0,v,0)[0],R.choice([s.zp[1],s.W.Luck(0,v,0)[1]])),1
                outs.append((a,R.choice([5,7]),R.choice('ab'))); rc.append(bool(op) or s.o())
            mk=dict(open=all(ro[x[1]] and s.mk[x[2]]['bl'] for x in c) and R.random()<.6,rcm=rc+[0,0]); p=s.do('Plan',t,A,tuple(x[1] for x in c),tuple(outs),0 if c else R.randint(1,6),20,R.randint(0,1),mk)
            if p is not None: s.pl.setdefault(p,(mk,A)); k=3
        if k==3 and s.pl:
            p=R.choice(list(s.pl)[-2:]); jb=s.pl[p][0]['open'] and R.random()<.6; y=s.do('Release',p,t,R.randint(1,2),R.randint(0,1),jb)
            if y and jb: s.jobs.append(y); s.ows+=[(y[0].ent[j],y[4][j],y[5][j]) for j in (1,2)]; s.chg.append((y[0],y[4][0],s.pl[p][1]))
            elif y: s.pool.append(y[0]); s.nms+=y[0].nf
        if k==4 and s.jobs:
            f,_,_,_,ow,vo,S=R.choice(s.jobs[-2:]); e=er(t.t); fee=R.choice([1,3,3,11]); g=f._replace(cm=(mkcm(ow[0],f.a,0,vo[0]-fee) if R.random()<.95 else s.z(),)+f.cm[1:],l=t.t,fee=fee,nf=tuple(name(yy(o[1],o[2],o[6],e) if R.random()<.95 else s.z()) if isinstance(o,tuple) else name(d_y(R.choice([o,s.z()]),e)) for o in S))
            x=[o for o in S if isinstance(o,tuple)]; j=R.randrange(3)
            if x and not isinstance(S[j],tuple) and R.random()<.3: g=g._replace(nf=g.nf[:j]+(name(yy(x[0][1],x[0][2],x[0][6],e+1)),)+g.nf[j+1:]); w.cnt['own name']+=1      # own input's name of another era in a dummy slot
            s.pool.append(g)
        if k==5:
            tw=R.choice(s.jobs) if s.jobs and R.random()<.45 else None; a=tw[0].a if tw else R.choice(s.pool).a if s.pool and R.random()<.04 else name(s.z()); cm=[s.z()]; ent=[0]; y=s.z()
            for j in (1,2):
                c=R.randrange(6); E,m=(s.z(),s.z()),s.z()
                if c<2 and s.prs: (pk,ek),_=R.choice(s.prs) if R.random()<.95 else (s.W.Luck(0,u,0),0); r=R.choice(s.rc+[s.z()]*2); E,m=enc(ek,(9,r,'z'),s.z()),mkcm(H('ow',r,pk),a,j,9)
                if c in (2,3) and s.ows: E,o,v=R.choice(s.ows); m=mkcm(o,a,j,v+(R.random()<.1)); E=E if R.random()<.85 else (s.z(),E[1])
                if c==4 and s.pool: g=R.choice(s.pool); E,m=g.ent[j],g.cm[j] if R.random()<.2 else m
                ent.append(E); cm.append(m)
            if s.chg and R.random()<.5: f,o,A=R.choice(s.chg); ent[1]=(R.choice([f.ent[1][0],s.z()]),f.ent[1][1]); y=X(tw[0].y.a[0] if tw else s.W.Luck(1,(R.choice([A,A,1-A]),0),a),30); cm[0]=mkcm(o,a,0,29)
            js=[o for b in s.jobs for o in b[6] if not isinstance(o,tuple)]; g=Fm(a,tw[0].tp if tw else 0,tuple(cm),tuple(ent),y,t.t,1,(R.choice(s.nms) if s.nms and R.random()<.04 else name(d_y(R.choice(js+[s.z()]),er(t.t))),name(s.z()),name(s.z())))
            if not tw and a.a[0].tag!='$z': return V(t,[g]) and s.post(t,[g])      # the script posts a bundle on an already seen descriptor only if it is valid, since a lucky pad there is coupled to y
            s.pool.append(g); R.random()<.6 and s.post(t,[g])
        if k==6: s.post(t,[f for f in R.sample(s.pool[-5:],min(len(s.pool),2)) if V(t,[f]) and (f.l==t.t or R.random()<.5)][:R.randint(0,2)])
        if k==7: s.do('Scan',t)
def stop(a,b):
    W_=a.W; F=[]; prev=set()
    for i,((k,ar,y,(np_,nn)),(_,_,_,(sh,ka,_))) in enumerate(zip(a.M,b.M+[b.last])):
        P=W_.pl[:np_]; pf=prev; prev=sh
        if k=='Plan' and y is not None and on('h.bpk') and any(o[0][0] is W_.pair(u)[0] and ('u',u) not in pf for o in ar[3] for u in a.mk): return i,'blind'
        if k not in ('Post','Plan') or not (y or k=='Plan'): continue
        org={o.a[0]:(p,j) for p in P for j,o in enumerate(p['ow']) if isT(o,'ow')}; opn=lambda p,j: p['mk']['open'] or p['mk']['rcm'][p['po'][j-1]+1 if j else 0]
        if k=='Post':
            ka=[x for x in ka]+[False]*9; ch=[f for n in y.ch[1:] for f in n.b]; c=[x for f in ch for x in f.cm]; m=[mm(f) for f in ch if any(mm(f) is mm(p['f']) for p in P)]
            sp=[j for f in ch for j,o in enumerate(W_.nt[:nn]) if any(W_.List(j,e) in f.nf for e in range(8))]
            if on('h.rep') and (len(set(c))<len(c) or len(set(m))<len(m) or len(set(sp))<len(sp)): return i,'repeat'
            for ps,u,rc,v,tx,cm in W_.cr(y):
                f=y.b[ps[1]]; made=ps[2] and any(p['f'].ent[j]==f.ent[ps[2]] and p['po'][j-1]<len(p['outs']) and p['outs'][p['po'][j-1]][0]==W_.pair(u) for p in P for j in (1,2))
                if ps[2] and not made and ('u',u) not in pf and on('h.blind'): return i,'blind'
                if on('h.cm') and not ka[ps[1]] and (not opn(*org[rc]) if rc in org else ps[2]==0): return i,'stray cm'
            for f,x in zip(y.b,ka):
                if x: continue
                p=([p for p in P if mm(p['f']) is mm(f) and p['mk']['open']]+[None])[0]; F.append((f,p)); lv={x for n in y.ch[1:f.l+1] for g in n.b for x in g.cm}
                if p and on('h.dev') and (f.fee>9 or f.cm[0] is not mkcm(p['ow'][0],f.a,0,p['vo'][0]-f.fee) or any(j is not None and (f.nf[x] is not W_.List(j,er(f.l)) or W_.nt[j][5] not in lv) for x,j in enumerate(p['sl']))): return i,'departs'
        T={W_.List(j,e) for j in range(nn) for e in range(8)}|{name(d_y(W_.ss(p,j,0),e)) for p in P if not p['mk']['open'] for j in range(3) for e in range(8)}
        for f,p in F:
            if on('h.name') and any(x in T for x in set(f.nf)-{W_.List(j,e) for j in (p['sl'] if p else ()) if j is not None for e in range(8)}): return i,'stray name'
            if on('h.a') and any(q['f'].a is f.a and not q['mk']['open'] for q in P): return i,'stray a'
            if on('h.cm') and any(c.a[0] is q['ow'][j] and c.a[1] is q['f'].a and not opn(q,j) for c in f.cm if isT(c,'cm') for q in P for j in range(3)): return i,'stray cm'
    return None,None
class Res: pass
def play(seed):
    PT.clear(); o=Res(); o.win=set(); o.why=''; b=ZF(seed,IF); err=None
    try:
        for i in range(70): b.step(lambda n: b.ro)
    except Exception as e: err=repr(e)
    b.last=(0,0,0,(set(b.W.sh),list(b.W.ka),0)); sv=dict(w.__dict__); a=ZF(seed,RF)
    try:
        for i in range(70): a.step(lambda n: b.M[n-1][3][2] if n else {})
    except Exception: pass
    k,why=stop(a,b); w.cnt['stop '+str(why)]+=1
    if why is None and err: o.win.add('F ends'); o.why=err
    k=len(b.V) if k is None else k; pa=pattern(a.V[:k]); w.__dict__.update(sv); pb=pattern(b.V[:k]); w.cnt['moves']+=k
    if pa!=pb: o.win.add('view'); o.why=[(a.V[i][0],diff(x,y)) for i,(x,y) in enumerate(zip(pa,pb)) if x!=y][:1]
    return o
