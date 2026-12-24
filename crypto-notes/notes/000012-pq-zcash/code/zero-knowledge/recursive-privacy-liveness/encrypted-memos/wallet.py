# Honest code of the memo game on a lazy oracle, an ideal toy KEM and a simplified ledger.
# off: switches that drop a test or an argument; bind: the mask under the outgoing key also reads the last descriptor.
import random
B64,B120,B127,B128,B192=1<<64,1<<120,1<<127,1<<128,1<<192
TL={1:1,2:2}; ROW={0:1,1:2}; E=2; SWITCH=5; VMAX=50   # text length by memo version; memo version by row
ep=lambda l:max(l-1,0)//E
brat=lambda h:0 if h<SWITCH else 1
class Cfg:
    def __init__(s,off=(),bind=False,C=2,NG=2,lam=2): s.off=set(off); s.bind=bind; s.C=C; s.NG=NG; s.lam=lam
class Orc:
    def __init__(s,rng,pre=None,weak=False): s.T=dict(pre or {}); s.pre=set(s.T); s.r=rng; s.hinted=set(); s.hv=set(); s.err=[]; s.weak=weak; s.log=None
    def H(s,*pt,hint=None,mod=None):
        if s.log is not None: s.log.append(pt)
        if pt in s.T:
            v=s.T[pt]
            if hint is not None and (v%mod if mod else v)!=hint: s.err.append(('conflict',pt[0]))
            return v
        v=s.r.getrandbits(256)
        if hint is not None:
            v=(v-v%mod+hint) if mod else hint
            if not mod or mod>99:
                if hint in s.hv: s.err.append(('dup',pt[0]))
                s.hv.add(hint)
            s.hinted.add(pt)
        if s.weak:   # contrived fixed hash: a mark (64 leading zeros) starts on equal parts and is handed from key to output
            t=pt[0]
            if (t=='vr' and len(pt)>3 and pt[2]==pt[3]) or (t in('key','nk') and pt[1]<B192) or (t=='pk' and pt[2]<B192): v%=B192
        s.T[pt]=v; return v
    def program(s,pt,v):
        if pt in s.T and s.T[pt]!=v: s.err.append(('stale',pt[0]))
        s.T[pt]=v
class Kem:
    def __init__(s,rng,cfg,T=None,inv=None): s.r=rng; s.cfg=cfg; s.T=dict(T or {}); s.inv=dict(inv or {}); s.moved=set()
    def K(s,*pt):
        if pt not in s.T: s.T[pt]=s.r.getrandbits(256)
        return s.T[pt]
    def ke(s,dk): return ('k',s.K('ke',dk[0]))
    def wf(s,ke): return isinstance(ke,tuple) and ke[0] in('k','flat','wrap') and not('wfbit' in s.cfg.off and ke[0]=='k' and ke[1]&1)
    def ss(s,ke,r): return 0 if 'ss0' in s.cfg.off else s.K('ss',ke,r)
    def enc(s,ke,r,hint=None):
        if ke[0]=='flat': return ke[1],ke[2]
        if ke[0]=='wrap': return s.enc(ke[1],r)
        pt=('ct',ke,r)
        if pt not in s.T:
            s.T[pt]=s.r.getrandbits(256) if hint is None else hint; s.inv[s.T[pt]]=(ke,r)
            if hint is not None: s.moved.add(hint)
        return s.T[pt],s.ss(ke,r)
    def dec(s,dk,ct):
        x=s.inv.get(ct)
        return (True,s.ss(*x)) if x and x[0]==s.ke(dk) else (False,s.K('J',dk[1],ct))
class Pub:
    "functions that anyone can run"
    def __init__(s,O,K,cfg): s.O,s.K,s.cfg=O,K,cfg; s.H=O.H
    def u(s,name,x): return 0 if name in s.cfg.off else x
    def hr(s,ke,pk,at): return s.H('hr',s.H('hke',ke),pk,s.u('hr.at',at))
    def fp(s,par,k,pk,hr): return s.H('fp',par,k,pk,hr)
    def sd(s,xi,fp,v,text,hr): return s.H('sd',xi,fp,v,s.H('txt',*text),s.u('sd.hr',hr))
    def sds(s,par,S,xi,v,text): hr=s.hr(S[3],S[1],S[2]); return s.sd(xi,s.fp(par,S[0],S[1],hr),v,text,hr)
    def cmpt(s,N): return ('cm',s.H('own',N[3],N[0]),N[2],N[1])
    def cm(s,N,hint=None): return s.H(*s.cmpt(N),hint=hint)
    def mu(s,ss,ke,hc): return s.H('mu',ss,s.H('hke',ke),hc)
    def p1(s,mu,**k): return s.H('P1',mu,**k)
    def p2(s,mu,cm,**k): return s.H('P2',mu,s.u('P2.cm',cm),**k)
    def p3(s,mu,cm,**k): return s.H('P3',mu,s.u('P3.cm',cm),**k)
    def p4pt(s,xi,hc,i): return ('P4',xi,hc,i)
    def p5(s,ovk,hc,A,**k): return s.H('P5',ovk,hc,A if s.cfg.bind else 0,**k)
    def p6(s,ovk,hc,cm,**k): return s.H('P6',ovk,hc,s.u('P6.cm',cm),**k)
    def p7(s,xk,A,i,**k): return s.H('P7',xk,s.u('P7.A',A),i,**k)
    def box(s,v,k,pl,text): return (v+B64*k+B192*pl,)+tuple(text)
    def e4(s,xi,hc,x,hint=None): return tuple(w^s.H(*s.p4pt(xi,hc,i),hint=None if hint is None else hint[i]^w) for i,w in enumerate(x))
    def gen(s,ik,par,g,hint=(None,None)): return (s.H('gen',ik,par,g,0,hint=hint[0]),s.H('gen',ik,par,g,1,hint=hint[1]))
    def whole(s,F):
        m=F['memo']
        if m[0] not in TL: return []
        return [e for e in m[2] if 'freelen' in s.cfg.off or len(e[4])==1+TL[m[0]]]
    def tail(s,F,e,xi,hc,k0,cm,pk,hr):
        x=s.e4(xi,hc,e[4]); v,k,pl=x[0]%B64,x[0]//B64%B128,x[0]//B192
        if pl>=len(F['pairs']) or F['pairs'][pl][0]!=cm or k0 not in(None,k): return
        psi=F['pairs'][pl][1]; N=(pk,v,psi,s.H('rcm',s.sd(xi,s.fp(F['memo'][0],k,pk,hr),v,x[1:],hr),psi))
        if s.cm(N)==cm: return (k,N)
    def In(s,F,e,dk,look):
        "look(k) gives None or (pk, hr) once k picks this key"
        par=F['memo'][0]; ok,ss=s.K.dec(dk,e[0])
        if not ok and 'valid' not in s.cfg.off: return
        hc=s.H('hc',e[0]); mu=s.mu(ss,s.K.ke(dk),hc); x=e[1]^s.p1(mu); k,pl=x%B128,x//B128
        if (k>=B127 and 'In.inner' not in s.cfg.off) or (k//B120%128!=par and 'In.ver' not in s.cfg.off) or pl>=len(F['pairs']): return
        g=look(k)
        if g is None: return
        cm=F['pairs'][pl][0]; pk=e[2]^s.p2(mu,cm)
        if pk!=g[0] and 'In.pk' not in s.cfg.off: return
        hr=g[1](pk); return s.tail(F,e,e[3]^s.p3(mu,cm),hc,k,cm,pk,hr)
class Chain:
    def __init__(s,blocks=()): s.b=tuple(blocks)
    def forms(s,l=None): return [(h,F) for h,b in enumerate(s.b[:l]) for F in b if 'mint' not in F]
    def mints(s): return [F for b in s.b for F in b if 'mint' in F]
    def leaves(s,l=None):
        d={}
        for h,b in enumerate(s.b[:l]):
            for F in b:
                for x in ([F['leaf']] if 'mint' in F else [p[0] for p in F['pairs']]+[F['cmx']]): d.setdefault(x,h)
        return d
    def filed(s,l=None): return {(h//E,p[h//E-F['e']]) for h,F in s.forms(l) for p in F['pairs']}
    def anchor(s,l): return (ep(l),tuple(tuple(F.get('leaf') or (tuple(p[0] for p in F['pairs']),F['cmx']) for F in b) for b in s.b[:l]),tuple(sorted(x for x in s.filed(l) if x[0]<ep(l))))
    def add(s,cand):
        "the candidates that stay valid, taken in order, as the next block; forms carry an ideal proof: 'an' (a release's anchor) or none (foreign, computed by the adversary)"
        h=len(s.b); y=h//E; fl=s.filed(); ids={F['id'] for b in s.b for F in b}; out=[]
        for F in cand:
            if F['id'] and F['id'] in ids: continue
            if 'mint' not in F:
                e=F['e']; w=[x for p in F['pairs'] for x in p]+[F['cmx']]
                if not(y-1<=e<=ep(h)) or len(set(w))<len(w) or F['br']!=brat(h): continue
                if 'an' in F and not any(s.anchor(l)==F['an'] for l in range(h+1)): continue
                if any((e,p[0]) in fl or (e+1,p[1]) in fl for p in F['pairs']): continue
                fl|={(y,p[y-e]) for p in F['pairs']}
            ids.add(F['id']); out.append(F)
        return Chain(s.b+(tuple(out),))
class NoHint:
    def __call__(s,*a): return None
class Real(Pub):
    def __init__(s,O,K,cfg,accts,rng,hz=None):
        Pub.__init__(s,O,K,cfg); s.r=rng; s.hz=hz or NoHint(); s.ac={}; s.rg={}; s.ad={}; s.pl={}; s.closed=set(); seeds={}; H=s.H
        for a,d in accts.items():
            for dev,_ in d[2]: seeds.setdefault(dev,rng.getrandbits(256))
            s1=lambda dev:H('s1',seeds[dev]); lv=tuple(sorted((H('leaf',H('acc',s1(dev),d[0],lab)),dev) for dev,lab in d[2]))
            vr=H('key',H('acc',s1(d[2][0][0]),d[0],d[2][0][1]),4) if d[0]=='single' else H('vr',d[1],*[H('part',s1(dev),d[1],d[3],*[x[0] for x in lv]) for _,dev in lv])
            s.ac[a]=dict(vr=vr,avk=H('pol',d[3],*[x[0] for x in lv],H('hv',vr)),thr=d[3],hk=H('key',vr,3))
            for par in TL:
                ik=H('mk',vr,par,0,hint=s.hz('ik',a,par)); s.rg[a,par]=dict(ik=ik,ovk=H('mk',vr,par,1),xk=H('mk',vr,par,2),dk=[s.gen(ik,par,g,s.hz('gen',a,par,g) or (None,None)) for g in range(cfg.NG)])
        for a,par in list(s.rg): s.issue(('A',a,par,'none'))
    def keys(s,a,k): c=s.ac[a]; return s.H('ak',c['avk'],s.H('key',c['vr'],1,k)),s.H('key',c['vr'],2,k)
    def pk(s,a,k,hint=None): ak,nk=s.keys(a,k); return s.H('pk',ak,s.H('nk',nk),hint=hint)
    def nf(s,a,k,N,f,hint=None): ak,nk=s.keys(a,k); return s.H('nf',s.H('mkk',nk,ak,N[3],N[2]),f,hint=hint)
    def issue(s,nm):
        if nm not in s.ad:
            hz=s.hz; a=nm[1]
            if nm[0]=='W': k=nm[2]; par=k//B120%128
            else:
                par=nm[2]; hk=hz('k',nm); k=s.H('idx',s.rg[a,par]['ik'],par,0 if nm[3]=='none' else s.r.getrandbits(256),hint=None if hk is None else hk%B120,mod=B120)%B120+B120*par
            R=s.rg[a,par]; pk=s.pk(a,k,hz('pk',nm)); g=s.H('pick',R['ik'],par,k,hint=hz('pick',nm),mod=s.cfg.NG)%s.cfg.NG
            s.ad[nm]=dict(a=a,k=k,pk=pk,at=s.H('at',R['ik'],par,k,pk,hint=hz('at',nm)),ke=s.K.ke(R['dk'][g]),par=par)
            for p2 in TL:
                x=hz('cross',nm,p2) if p2!=par else None
                if x: s.H('pick',s.rg[a,p2]['ik'],p2,k,hint=x[0],mod=s.cfg.NG); s.H('at',s.rg[a,p2]['ik'],p2,k,pk,hint=x[1])
        return s.ad[nm]
    def string(s,nm): x=s.issue(nm) if nm[0] in 'AW' else s.ad[nm]; return (x['k'],x['pk'],x['at'],x['ke'])
    def note(s,ref):
        if ref[0]=='w': return ref[1]
        if ref[0]=='F': p=s.pl[ref[1]]; return (p['pkc'],p['q']['cap']-ref[2],p['A'][-1],p['rcmx'])
        return s.pl[ref[1]]['out'][ref]
    def entry(s,R,par,S,own,xi,N,text,pl,A,h=None,coin=None,closed=False):
        k,pk,at,ke=S; cm=s.cm(N); hr=s.hr(ke,pk,at); r=s.H('kc',R['ovk'],s.fp(par,k,pk,hr),cm,pl,hint=coin)
        ct,ss=s.K.enc(ke,r,hint=h[0] if h and closed else None); hc=s.H('hc',ct); mu=s.mu(ss,ke,hc); z=lambda i,x:None if h is None else h[i]^x
        return (ct,(k+B128*pl)^s.p1(mu,hint=z(1,k+B128*pl)),pk^s.p2(mu,cm,hint=z(2,pk)),xi^s.p3(mu,cm,hint=z(3,xi)),s.e4(xi,hc,s.box(N[1],k,pl,text),h[4] if h and len(h[4])==1+len(text) else None),mu^s.p5(R['ovk'],hc,A,hint=z(5,mu)),hr^s.p6(R['ovk'],hc,cm,hint=z(6,hr)))
    def plan(s,n,q,closed):
        "host plan, then the device's tests; None is a refusal. closed[j] only labels ciphertexts for the rule"
        H,cfg,hz=s.H,s.cfg,(s.hz if n is not None else NoHint()); a=q['a']; c_=s.ac[a]; par=ROW[q['br']]; R=s.rg[a,par]; z=s.r.getrandbits(256); co=lambda *i,**k:H('co',c_['hk'],z,*i,**k)
        ins=[(s.ad[x] if x[0] in 'CO' else s.issue(x),s.note(N)) for x,N in q['ins']]; i,m=len(ins),len(q['pay'])
        vs=[N[1] for _,N in ins]+[v for _,v,_ in q['pay']]+[q['vret'],q['cap']]
        if any(not 0<=v<=VMAX for v in vs) or sum(N[1] for _,N in ins)-sum(v for _,v,_ in q['pay'])-q['vret']-q['cap']!=q['vb'] or not(i or q['id']): return
        if len({s.cm(N) for _,N in ins})<i or any(N[0]!=s.pk(a,x['k']) for x,N in ins): return
        c=max(m,-(-(i+m+1)//cfg.C),-(-c_['thr']//cfg.lam)); nn=cfg.C*c; ad={}
        kc=co('kc')%B120+B120*par+(0 if 'kc.public' in cfg.off else B127); pkc=s.pk(a,kc,hz('pk',('C',n))); ad['C',n]=dict(a=a,k=kc,pk=pkc,par=par,at=0,ke=('none',)); ys=[]
        for j,(t,v,text) in enumerate(q['pay']):
            if t=='own':
                nm=('O',n,j); hk=hz('k',nm); k=co('ko',j,hint=None if hk is None else hk%B120,mod=B120)%B120+B120*par+B127; g=hz('okey',nm) or (None,None)
                ad[nm]=dict(a=a,k=k,pk=s.pk(a,k,hz('pk',nm)),at=co('ao',j,hint=hz('at',nm)),ke=s.K.ke((co('go',j,0,hint=g[0]),co('go',j,1,hint=g[1]))),par=par); S=tuple(ad[nm][f] for f in('k','pk','at','ke'))
            else: S=s.string(t[1]) if t[0]=='name' else t[1]
            if not s.K.wf(S[3]): return
            ys.append((S,t=='own',co('xi',j,hint=hz('xi',('P',n,j))),v,tuple(text)))
        acts=[('I',n,j) for j in range(i)]+[('R',n)]+[('P',n,j) for j in range(m)]+[('V',n,j) for j in range(nn-i-m-1)]
        oc=hz('order',n,acts); order=sorted(acts,key=lambda x:co('ord',x[0],x[-1],hint=oc and oc[x])); rho=H('rho',co('tau'),q['id'] or s.cm(ins[0][1])); out={}; al=[]
        for x in order:
            if x[0]=='I': al.append(H('sp',co('th',*x[::2]),s.cm(ins[x[2]][1]))); continue
            psi=H('pad',rho,co('s',x[0],x[-1]),hint=hz('psi',x)); hr_=hz('rcm',x)
            if x[0]=='R': N=(pkc,q['vret'],psi,H('rcm',H('rsd',R['xk'],par,kc,q['vret']),psi,hint=hr_))
            elif x[0]=='V': N=(0,0,psi,co('rv',x[2],hint=hr_))
            else: S,o,xi,v,text=ys[x[2]]; N=(S[1],v,psi,H('rcm',s.sds(par,S,xi,v,text),psi,hint=hr_))
            out[x]=N; al.append(H('out',co('th',x[0],x[-1]),s.cm(N,hz('cm',x))))
        rcmx=co('rx',hint=hz('rcm',('F',n))); A=[H('cell',H('rk',co('ze',j),c_['avk']),H('rest',rho,*al[j*cfg.C:(j+1)*cfg.C],H('fee',H('own',rcmx,pkc),q['cap']) if j==c-1 else 0),hint=hz('A',n,j)) for j in range(c)]
        es=[s.entry(R,par,S,o,xi,out['P',n,j],text,order.index(('P',n,j)),A[-1],hz('ent',n,j),hz('coin',n,j),closed[j]) for j,(S,o,xi,v,text) in enumerate(ys)]; cl={e[0] for j,e in enumerate(es) if closed[j]}
        for j in range(c-m):
            h=hz('fil',n,j); w=[co('fl',j,t,hint=h and h[0][t]) for t in range(3)]; ct,_=s.K.enc(s.K.ke(w[:2]),w[2]); g=lambda t,i=0:co('fw',j,t,i,hint=h and (h[1][t][i] if t==4 else h[1][t]))
            es.append((ct,g(1),g(2),g(3),tuple(g(4,t) for t in range(1+TL[par])),g(5),g(6))); cl.add(ct)
        if 'sort' not in cfg.off: es.sort(key=lambda e:H('hc',e[0]))
        hf=hz('field',n); fx=(rcmx,q['cap']+B64*kc+B192*q['vret']); memo=(par,tuple(w^s.p7(R['xk'],A[-1],t,hint=hf and hf[t]^w) for t,w in enumerate(fx)),tuple(es))
        # the device's tests on counts, field and entries
        if c_['thr']>cfg.lam*c or len(s.whole(dict(memo=memo)))!=c: return
        f=[w^s.p7(R['xk'],A[-1],t) for t,w in enumerate(memo[1])]; k1,v1=f[1]//B64%B128,f[1]//B192; own=0
        if (f[0],f[1]%B64,s.pk(a,k1))!=(rcmx,q['cap'],pkc): return
        for pl,x in enumerate(order):
            if x[0]=='I': continue
            N=out[x]
            if N==(pkc,v1,N[2],H('rcm',H('rsd',R['xk'],par,k1,v1),N[2])): own+=N[1]>0; continue
            if N[0]==0==N[1]: continue
            y=next((y for y in ys if N==(y[0][1],y[3],N[2],H('rcm',s.sds(par,y[0],y[2],y[3],y[4]),N[2]))),None)
            if y is None or s.entry(R,par,y[0],y[1],y[2],N,y[4],pl,A[-1]) not in es or y[0][0]//B120!=par+128*y[1] or (y[1] and y[0][1]!=s.pk(a,y[0][0])): return
            own+=y[1] and N[1]>0
        if own>2: return      # toy cap on own outputs
        if n is not None:
            s.ad.update(ad); s.pl[n]=dict(q=q,A=A,order=order,ins=ins,out=out,pkc=pkc,rcmx=rcmx,memo=memo,ys=ys,cl=cl)
            for fee in range(q['cap']+1): s.cm(s.note(('F',n,fee)),hz('cmx',n,fee))
        return True
    def nfr(s,x,ref,f): d=s.ad[x] if x[0] in 'CO' else s.issue(x); return s.nf(d['a'],d['k'],s.note(ref),f,s.hz('nf',x,ref,f))
    def accept(s,x,ref,ch):
        d=s.ad[x] if x[0] in 'CO' else s.issue(x); N=s.note(ref)
        return N[0]==d['pk'] and s.cm(N) in ch.leaves() and not any(p[0]==s.nfr(x,ref,F['e']) for _,F in ch.forms() for p in F['pairs'])
    def release(s,n,ch,l,fee,commit=True):
        p=s.pl[n]; q=p['q']; e=ep(l); lv=ch.leaves(l); fl=ch.filed(l)
        if e>q['ebar'] or not 0<=fee<=q['cap']: return
        for x,ref in q['ins']:
            cm=s.cm(s.note(ref))
            if not s.accept(x,ref,ch) or cm not in lv or any((f,s.nfr(x,ref,f)) in fl for f in range(lv[cm]//E,e)): return
        if not commit: return True
        s.closed|={(p['memo'][0],x) for x in p['cl']}
        return dict(A=tuple(p['A']),e=e,fee=fee,br=q['br'],id=q['id'],vb=q['vb'],memo=p['memo'],cmx=s.cm(s.note(('F',n,fee))),an=ch.anchor(l),
            pairs=tuple((s.nfr(*q['ins'][x[2]],e),s.nfr(*q['ins'][x[2]],e+1)) if x[0]=='I' else (s.cm(p['out'][x]),p['out'][x][2]) for x in p['order']))
    def scan(s,a,ch):
        L=set(); H=s.H
        for _,F in ch.forms():
            par=F['memo'][0]
            if par not in TL: continue
            R=s.rg[a,par]
            for e in s.whole(F):
                for g,dk in enumerate(R['dk']):
                    look=lambda k:(s.pk(a,k),lambda pk:s.hr(s.K.ke(dk),pk,H('at',R['ik'],par,k,pk))) if H('pick',R['ik'],par,k)%s.cfg.NG==g else None
                    L.add(s.In(F,e,dk,look))
                hc=H('hc',e[0]); mu=e[5]^s.p5(R['ovk'],hc,F['A'][-1]); pl=(e[1]^s.p1(mu))//B128
                if pl<len(F['pairs']):
                    cm=F['pairs'][pl][0]; hr=e[6]^s.p6(R['ovk'],hc,cm); g=s.tail(F,e,e[3]^s.p3(mu,cm),hc,None,cm,e[2]^s.p2(mu,cm),hr)
                    if g and g[0]>=B127 and g[1][0]==s.pk(a,g[0]): L.add(g)
            f=[w^s.p7(R['xk'],F['A'][-1],t) for t,w in enumerate(F['memo'][1])]; w,k,v=f[1]%B64,f[1]//B64%B128,f[1]//B192; pk=s.pk(a,k)
            for cm,N in [(F['cmx'],(pk,w-F['fee'],F['A'][-1],f[0]))]+[(p[0],(pk,v,p[1],H('rcm',H('rsd',R['xk'],par,k,v),p[1]))) for p in F['pairs']]:
                if s.cm(N)==cm: L.add((k,N))
        for F in ch.mints():
            for par in TL:
                xk=s.u('mint.xk',s.rg[a,par]['xk']); k=H('mi',xk,F['d'])%B120+B120*par+B127; r=H('mr',xk,F['d']); pk=s.pk(a,k)
                if H('own',r,pk)==F['mint']: L.add((k,(pk,F['v'],H('mint',F['id']),r)))
        L.discard(None); return L
