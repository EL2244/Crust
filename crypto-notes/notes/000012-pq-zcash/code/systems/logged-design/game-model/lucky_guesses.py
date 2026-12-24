# lucky guesses handed to Z in both worlds; the stops are tested on Real; invariant and views must agree up to the first stop
from invariant import *
class RL(Real):
    def Luck(s,k,a,z,al=None):
        if k=='str': return s.adl[a]['o']
        if k=='new': G(s.F[a.id].vr,'i','pA',z).rnd=0; return mkstr(s.F[a.id],'pA',z)
        if k=='obj': return s.h[a].o
        p=s.pll[a[0]]; f=p['P'].f; vr=s.F[p['I'].acc.id].vr
        if k=='chg': y=f.parts[0][1]; return p['P'].wits[0].ow[0],p['I'].w,al and (y[0],X(H('pd0',G(vr,'ok',p['I'].par),al,r2(y[2])),(p['I'].w,0)),y[2])
        if k=='plant': ok_=G(vr,'ok','pB'); return H('ow',H('ch0',ok_,H('eta',z,30,0)),mkpk(fkd(s.F[p['I'].acc.id]),*keys(vr,'pB','c',z))),30,al and (0,X(H('pd0',ok_,al,z),(30,0)),z)
        if k=='ct' and al: J=p['po'].index(0)+1; x=s.sget(p['I'].outs[0][0]); pt,rc=mkpart(x,f.parts[J][1][1].a[1],a[1],('y','y'),al,1); return pt,H('ow',rc,x.pk)
class IL(privacy_unsound.IUnsound):
    def Luck(s,k,a,z,al=None):
        u=lambda i: H('$u',k,i,z)
        if k=='str': d=s.adl[a]; y=s.op('rcmh',a); return vstr(s.x,s.sdd(a)) if d['kind']=='a' else (H('ow',s.x('rcm',y),vpk(s.x,s.add(a))) if d['mk']['rcm'] else s.x('ow',y),s.x('r',y))
        if k=='new': return Str('pA',u(0),H('ek',s.x('dk',s.op('key',a.id,'pA',0)),1),z,u(1))
        if k=='obj':
            L=s.mv[a][1]; sv=dict(w.proved),set(w.proveda),set(w.ground); o=Sim(s.x,lambda *a:0).tell(L).o; w.proveda=sv[1]
            if not L['op']: w.proved=sv[0]; w.ground.intersection_update(sv[2])
            return o
        p=s.pll[a[0]]; f,_,ow,_,_=s.sim.P[s.op('plan',a[0])]
        if k=='chg': y=f.parts[0][1]; return ow or u(0),p['I'].w,al and (y[0],u(1),y[2])
        if k=='plant': return u(0),30,al and (0,u(1),z)
        if k=='ct' and al:
            x=p['I'].outs[0][0]; J=p['po'].index(0)+1; c=f.parts[J][1][1]
            if not isT(c,'ct'): return (f.parts[J][0],(u(0),c,u(1))),u(2)
            x=x if isinstance(x,Str) else vstr(s.x,s.sdd(x[1])); pt,rc=mkpart(x,c.a[1],a[1],('y','y'),al,1); return pt,H('ow',rc,x.pk)
    def flags(s): g=lambda k:{v[1] for y,v in s.inv.items() if v[0]==k and y in s.told}; return dict(lb=g('lb'),pk=g('pk'),hn=set(s.han.values()),plan={i for i,p in enumerate(s.pll) if p['told']},rel={h for h,(k,L,_) in enumerate(s.mv) if k=='rel' and L['rel'] in s.stub.values()},rep={p:set(v) for p,v in s.rep.items()},a=s.__dict__.get('ka'))
    def Post(s,par,b): s.ka=[k[0]=='a' for k in s.sim.read(par,b)[1] or ()]; return privacy_unsound.IUnsound.Post(s,par,b)
class ZL(ZS[0][0]):
    def do(s,k,*a):
        y=ZS[0][0].do(s,k,*a); s.M=getattr(s,'M',[])+[(len(s.V),k,a,y,s.W.flags() if isinstance(s.W,IL) else (len(s.W.adl),len(s.W.pll),len(s.W.h),set(w.ground.seen)))]; return y
    def corrupt(s):
        R=s.R; t=s.tips[-1]; r=rule(t,t.t); k=R.choice(['str','str','new','obj','obj','chg','plant','ct']); z=s.z(); W_=s.W; w.cnt['luck '+k]+=isinstance(W_,Real)
        if k=='obj':
            c=[h for h in s.hs[-6:] if h in s.rc]
            if c:
                h=R.choice(c); o=W_.Luck(k,h,z); y=s.do('Take',o,t); x=s.do('Cut',h,[0],t)
                if y is not None and x is not None: y=s.do('Cut',y,[1,2,3][:s.W.ntops(y)-1],t); y is None or s.do('Join',x,y,t)
            return
        if k in ('str','new'):
            a=R.choice([x for x in s.am if not isinstance(x,tuple)]) if k=='str' else R.choice(s.A); h=[o[0][1] for p in s.told for o in s.pl[p][0].outs if not isinstance(o[0],Str) and not s.am[o[0][1]]['sa']]; a=R.choice(h) if h and k=='str' and R.random()<.5 else a; x=W_.Luck(k,a,z)
            if not isinstance(x,Str): s.han.append(x); s.post(t,EMPTY,3); return
            if R.random()<.3: f=R.choice(['pk','lb','sa']); x=s.zs[0]._replace(**{f:getattr(x,f)})
            s.zs.append(x); s.fc=x; (s.foreign if R.random()<.6 else s.plan)(); s.fc=None; return s.post(t)
        c=[p for p in s.told if k!='ct' or s.pl[p][0].outs]; sh={x:a for x,a in s.strs}; sh.update({('A',a):a for _,a in s.strs}); c=[p for p in c if k=='ct' and s.pl[p][0].outs[0][0] in sh] or c; co=[x for x in t.utxo.items() if x[1][1]>60]
        if not c or not co: return
        p=(R.choice(sorted(c)),); (cn,v),n=co[0],s.pl[p[0]][0].n; C=C_(n); y=W_.Luck(k,p,z); wv=30 if k=='ct' else y[1]; kk=s.z()
        if not 25<wv<=v[1]: return
        q=Req(0,None,'pA',r.name,0,n,min(C,r.Rs),-v[1],0,((cn+(v[2],),),()),(),(None,)*n,(('f',s.z(),(1,0),v[1]-wv),)+(('f',s.z(),(1,0),0),)*(n-2),wv,wv,LB-1,s.z(),tuple(s.z() for _ in range(C)),(0,)+(None,)*(C-1),0,0,0,(('ow0',s.z() if k=='ct' else y[0]),))
        al=mkal(build(q,s.ZF,fkd(s.ZF)).f.a,0)
        if k=='ct': pt,ow=W_.Luck(k,p+(v[1]-wv,),z,al); q=q._replace(outs=(('f',ow,pt,v[1]-wv),)+q.outs[1:])
        else: q=q._replace(over=q.over+(('part0',(n,W_.Luck(k,p,z,al)[2])),))
        P=build(q,s.ZF,fkd(s.ZF)); s.fin(t,P,s.anc(t),wv-1,{J:s.z() for J in range(n)},{g:(Fk(s.zz),0,kk) for g in range(C)},{g:aprove(r.name,P.m,g,s.zz,kk,s.z()) for g in range(q.R)}); s.post(t,close(t,s.objs[-1]) if passes(t,s.objs[-1]) else None)
    def string(s): return (s.fc,True) if getattr(s,'fc',None) else ZS[0][0].string(s)
    def tellm(s): (ZS[0][0].tellm(s) if s.R.random()<.6 else s.corrupt())
def stop(a,b):      # first index of Real's view at which a stop is met; flags of TELLs from the coupled run
    W_=a.W; given=[]; posts=[]; prev=None
    for (i,k,ar,y,(na,np_,nh,seen)),(_,_,_,_,fl) in zip(a.M,b.M):
        pf=prev or fl; prev=fl; AD=[(j,d) for j,d in enumerate(W_.adl[:na]) if d['kind']=='a']; PL_=W_.pll[:np_]
        if k=='Plan': given+=[(o[0],pf) for o in ar[0].outs if isinstance(o[0],Str)]
        if k=='Rebuild' and isinstance(ar[4],Str): given.append((ar[4],pf))
        for S,f in given:
            for j,d in AD:
                if (on('P.bpk') and S.pk is d['o'].pk and j not in f['pk']) or (on('P.blb') and S.lb is d['lb'] and j not in f['lb']) or (on('P.bsa') and S.sa is d['o'].sa and not d['mk']['sa']): return i,'Blind'
        for h,p in a.rc.items():
            if h<nh and {d for x,d in W_.h[h].o.forms[0][2] if x[0]=='s'}&seen and h not in pf['rel'] and on('P.stale') and (on('P.anystale') or (h in fl['rel'] and not a.pl[p][1]['open'])): return i,'Stale'
        if k=='Post' and y:
            posts.append((y,pf,fl['a'])); t=y.t-1
            if t>=MD and on('P.drop') and any(d['o']==m[:2] and j not in pf['hn'] for m in y.mints[t-MD] for j,d in enumerate(W_.adl) if d['kind']=='h'): return i,'Drop'
        if k not in ('Post','Addr','Plan'): continue
        own={(mkal(p['P'].f.a,J//2),J,p['P'].f.parts[J],p['P'].f.cm[J]):W_.sref(o[1]) for p in PL_ for J,o in enumerate(p['q'].outs,1) if o[0]=='s' and not isinstance(p['I'].outs[p['po'][J-1]][0],Str)}
        mv={x[2][1][1] for x,v in own.items() if (W_.adl[v[1]]['par'],a.am[v[1]]['i']) not in W_.adl[v[1]]['A'].dk}
        for n,f0,ka in (posts[-1:] if k=='Post' else posts):
            for (_,f,_),isa in zip(n.blk.forms,ka):
                for J,(A,par) in ((J,x) for J in range(f.n) for x in [(A,par) for A in a.A for par in PARS]):
                    F=W_.F[A.id]; al=mkal(f.a,J//2); pt=f.parts[J][1]
                    if (al,J,f.parts[J],f.cm[J]) in own or not isinstance(pt,tuple): continue
                    if J:
                        for j,d in AD:
                            if d['A']==A and d['par']==par and j not in f0['lb'] and on('P.early') and unX(G(decaps(d['o'].ek.a[0],pt[1]),'mask',par,H('he',d['o'].ek),al,J),pt[2])==(d['lb'],0): return i,'Early'
                    for ip,_,_ in trial(F,par,f,J,True,True):
                        fit=o_cm(Op(fkd(F),*keys(F.vr,par,ip.kind,ip.lab),*ip[3:])) is f.cm[J]
                        if J==0:
                            pe=[p for p in PL_ if p['I'].acc==A and p['P'].wits[0].ow[0].a[0].a[1] is ip.rcm.a[1]]; cl=not any(p['I'].par==par for p in pe)
                            if pe and on('P.guess') and not any((mkal(p['P'].f.a,0),p['q'].r)==(al,ip.lab) for x,p in enumerate(PL_) if p['I'].acc==A and x in fl['plan']): return i,'Guess'
                        else: j=W_.lab.get((A.id,par,'a',ip.lab),99); cl=j>=na or not W_.adl[j]['mk']['sa'] or (pt[1] in mv and on('P.moved'))
                        if fit and cl and on('P.meet' if isa else 'P.term'): return i,'Meet' if isa else 'Stray'
    return None,None
def play(seed):
    OFF.add('A.depkey'); OPT['sl']=1; PT.clear(); o=Res(); o.win=set(); o.why=''; ZL.R2=random.Random(1); b=ZL(seed,IL); err=None
    try: b.run(50)
    except Exception as e: err=str(e)
    sv=dict(w.__dict__); ZL.R2=random.Random(1); a=ZL(seed,RL)
    try: a.run(50)
    except Exception: pass
    k,why=stop(a,b); w.cnt['stop '+str(why)]+=1; k=len(b.V) if k is None else k-1; pa=pattern(a.V[:k]); w.__dict__.update(sv)
    if why is None and err not in (None,'game'): o.win.add('F ends'); o.why=err
    for x,y in zip(a.S,b.S):
        if x[0]<=k:
            w.cnt['state']+=1
            for i in ('I1','I2','I3','I4','I5','I6'):
                if x[:2]!=y[:2] or x[2][i]!=y[2][i]: o.win.add(i); o.why=x[1]; return o
    pb=pattern(b.V[:k])
    if pa!=pb: o.win.add('view'); o.why=[(a.V[i][0],diff(x,y)) for i,(x,y) in enumerate(zip(pa,pb)) if x!=y][:1]
    return o
