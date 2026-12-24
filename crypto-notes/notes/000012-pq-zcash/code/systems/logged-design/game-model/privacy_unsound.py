# the privacy game with unsound proofs: views up to the first halt (stray test run on all tips before each answer)
from privacy import *
import privacy,ideal
class IUnsound(Ideal):
    def Post(s,par,b):
        err=None
        try: n=Ideal.Post(s,par,b)
        except Halt as e: err=e; n=ok(par,b)
        if not n: return None
        s.fs=getattr(s,'fs',[]) if on('H.late') else []; kd=s.sim.read(par,b)[1]; st=None; nm=lambda i,f: s.List(i,f,False)
        for k,x in zip(kd,n.info):
            if k[0]=='a': continue
            f=x.f; tb=None
            if k[0]=='b':
                pid=s.inv[k[1]][1]; p=s.pll[pid]; tb=p['ins']
                if not set(range(p['I'].acc.t))<=s.rep[pid] or (on('H.chg') and f.cm[0] is not mkcm(s.sim.P[k[1]][2],mkal(f.a,0),0,p['I'].w-f.fee)): tb=None
                for J,i in enumerate(p['ins']):
                    if i is not None and ((on('H.dev') and ((f.nf0[J] is not nm(i,x.e) or (x.p and f.nf1[J] is not nm(i,x.e+1))))) or (on('H.leaf') and not any(wd(s.notes[i]['cm'],b_,1) in leafset(x.rt.a[1]) for b_ in range(FMAX+1)))): tb=None
            s.fs.append((f,tb))
        T={nm(i,f) for i in range(len(s.notes)) for f in range(FMAX+1)} if on('H.name') else set()
        for pid,p in enumerate(s.pll):
            if not p['mk']['open'] and on('H.dummy'): T|={s.Dname(pid,J,tr,f) for J in range(p['I'].n) for tr in (0,1) for f in range(FMAX+1)}
        L={v[0].a for v in s.sim.P.values()}
        for f,tb in s.fs:
            if any(y in T for J in range(f.n) if not tb or tb[J] is None for y in (f.nf0[J],)+((f.nf1[J],) if f.nf1 else ())): st='name'
            if on('H.B') and any(isT(a.a[0],'$xi') for a in f.a): st='B'
            if on('H.cm') and any(isT(c,'$xi') for c in f.cm): st='cm'
            if on('H.list') and f.a in L and not tb: st='list'
        c=[l.a[0] for _,_,l in leaves(n.rs[-1])]
        if on('H.rep') and len(set(c))<len(c): st='rep'
        if err and not st: st='spend' if str(err)[:4]=='post' else None
        if st: w.cnt['stray '+st]+=1; raise Halt('game')
        if err: raise err
        return n
class ZUnsound(Z):
    def corrupt(s):
        R=s.R; t=s.tip(); r=rule(t,t.t); F=[f for o in s.objs[-8:] for _,f,_ in o.forms]
        if not F: return Z.corrupt(s)
        f=R.choice(F); g=R.choice(F); l=s.anc(t); pb=pbit(r,l); nz=lambda: name(s.z()); J=R.randrange(f.n); k=R.randrange(9); sw=lambda u,y: u[:J]+(y,)+u[J+1:]
        N=[y for a,y in s.V if a in ('List','Dname') and y]+list(g.nf0)
        for (pk,v,rc) in s.pcs[-3:]:
            for a,y in s.V:
                if a=='Pak' and H('pk',y[0],H('nk',y[1],w.pid)) is pk:
                    for h in F:
                        for j,c in enumerate(h.cm):
                            if c is mkcm(H('ow',rc,pk),mkal(h.a,j//2),j%2,v): c=wd(c,0,1); N+=[name(H('nf',H('xor',H('k1',y[1],c),H('k2',rc,c)),w.pid,c,idx(r,l)))]*3
        if k<5 or f.tp: f=f._replace(a=tuple(nz() for _ in f.a),cm=tuple(s.z() for _ in f.cm),nf0=tuple(nz() for _ in f.cm),nf1=None,tp=None,vbal=0)
        if k<5 or R.random()<.3: f=f._replace(l=l,br=r.name)
        else: pb=pbit(r,f.l)
        f=f._replace(nf1=(f.nf1 or tuple(nz() for _ in f.cm)) if pb else None)
        if k in (0,5): f=f._replace(nf0=sw(f.nf0,R.choice(N)))
        if k==1 and pb: f=f._replace(nf1=sw(f.nf1,R.choice(N)))
        if k in (2,6): f=f._replace(cm=sw(f.cm,R.choice(g.cm)))
        if k==3: f=f._replace(a=(g.a[0],)+f.a[1:])
        if k==4 and g.n==f.n: f=f._replace(a=g.a,cm=g.cm,parts=g.parts)
        if k==7: f=f._replace(fee=f.fee+1)
        if OPT.get('eras') and k>=5 and f.nf1 and R.random()<.7: f=R.choice([f._replace(nf0=f.nf1,nf1=f.nf0),f._replace(nf0=sw(f.nf0,nz())),f._replace(nf1=sw(f.nf1,nz()))]); w.cnt['era moved']+=1
        if k==8: f=f._replace(nf0=sw(f.nf0,nz()),nf1=f.nf1 and sw(f.nf1,nz()))
        if f.l<=t.t: s.forge(t,f)
    def forge(s,t,f):      # stubs and bodies that pass with no witness
        r=rule(t,t.t); x=stm(t,f,r); st=[];bd={}; pc=s.z(); C=C_(f.n)
        if x.K is None: return
        for u in range(-(-C//SH)):
            d,b=commit(x,u,{h:(s.z(),adversary.World.tied(0,x,h),pc,0) for h in range(C) if h//SH==u}); st.append((('s',u),d)); bd.update(b)
            for h in b: w.proved[rec(x,u,d),h]=1
        ap={h:areg(f.br,x.m,h,ABody(s.z(),pc,0)) for h in range(f.R)}; s.got(release(fkey(f,release(0,f,st,bd,ap).forms[0][2]),f,st,bd,ap)); w.cnt['forged']+=1
    def tellm(s): (Z.tellm(s) if s.R.random()<.8 else s.corrupt())
import adversary
def play(seed,N=110):
    OFF.add('A.depkey'); OPT['sl']=1; PT.clear(); o=Res(); o.win=set(); o.why=''; b=ZUnsound(seed,IUnsound); err=None
    try: b.run(N)
    except Halt as e: err=str(e)
    except Exception as e: err='crash'
    k=len(b.V); pb=pattern(b.V); a=ZUnsound(seed,Real)
    try: a.run(N)
    except Exception: pass
    pa=pattern(a.V[:k]); w.cnt['moves']+=k
    for i in range(min(k,len(pa))):
        if pa[i]!=pb[i]: o.win.add('view '+a.V[i][0]); o.why=diff(pa[i],pb[i]); return o
    if len(pa)<k or err not in (None,'game'): o.win.add('F ends or crash'); o.why=err
    return o
