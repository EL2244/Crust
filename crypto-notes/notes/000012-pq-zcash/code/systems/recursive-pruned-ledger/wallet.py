# Devices, accounts, memos, shares and drafts. tk is the token key of a place, tw the witness (a, tk) of a token, ek the KEM key of an address.
from chain import *
B64,B120,B128,B192=1<<64,1<<120,1<<128,1<<192
class Memo:
    def __init__(s,P,ver): s.P,s.ver=P,ver; s.t=2 if ver==4 else 1; s.w=7+s.t; s.par=ver+B64*P.g+B128*s.t+B192
    def key(s,k,*a): return s.P.H('mkey',k,s.P.u('i_k_par',s.par),*a)
    def pad(s,a,i,*x): return s.P.H('mpad',*[s.P.u('pad%d.%d'%(a,n),y) for n,y in enumerate(x)],a+8*i)
    def dk(s,ik,i): return (s.key(ik,3,i),s.key(ik,4,i))
    def ek(s,dk): return s.P.H('kek',*dk)
    def enc(s,ek,m): c=s.P.H('kct',ek,m); s.P.kem[c]=(ek,m); return c,s.P.H('kK',ek,m)
    def dec(s,dk,c): x=s.P.kem.get(c); ok=bool(x) and x[0]==s.ek(dk); return ok,(s.P.H('kK',*x) if ok else s.P.H('kJ',dk[1],c))
    def idx(s,x,inner=0): return x%B120+B120*(s.ver+128*inner)
    def hr(s,ek,pk,tau): return s.P.H('hr',s.P.u('i_hr_ek',s.P.H('he',ek)),pk,s.P.u('hr.at',tau))
    def fp0(s,j,pk,hr): P=s.P; return P.H('fp',P.u('i_fp_par',s.par),P.u('i_fp_j',j),pk,P.u('i_fp_hr',hr))
    def hra(s,a): return s.hr(a.ek,a.pk,a.tau)
    def fp(s,a): return s.fp0(a.j,a.pk,s.hra(a))
    def pkj(s,avk,vr,j): P=s.P; return P.pk(P.ak(avk,P.H('key',vr,1,j)),P.H('key',vr,2,j))
    def adr(s,avk,vr,j): ik=s.key(vr,0,0); pk=s.pkj(avk,vr,j); return Rec(j=j,pk=pk,tau=s.key(ik,9,j,pk),ek=s.ek(s.dk(ik,s.key(ik,5,j)%s.P.g)))
    def seed(s,r,fp,v,text,hr): P=s.P; return P.H('seed',r,P.u('i_sd_fp',fp),P.u('i_sd_v',v),P.u('i_sd_tx',P.H('stx',*text)),P.u('seed.hr',hr))
    def note(s,pk,psi,r,fp,v,text,hr): return Note(pk=pk,v=v,psi=psi,rcm=s.P.H('rcm',s.seed(r,fp,v,text,hr),psi))
    def coin(s,ovk,a,cm,p): return s.P.H('kcoin',s.P.u('kc.0',ovk),s.P.u('kc.1',s.fp(a)),s.P.u('kc.2',cm),s.P.u('kc.3',p))
    def entry(s,ovk,y,N,p,m=None,K=None,ct=None):
        P=s.P; cm=ncm(P,N); c,K0=s.enc(y.a.ek,m or s.coin(ovk,y.a,cm,p)); c=ct or c; h=P.H('hct',c); k=s.pad(5,0,K or K0,P.H('he',y.a.ek),h); hr=s.hr(y.a.ek,y.a.pk,y.a.tau)
        return ((y.a.j+B128*p)^s.pad(0,0,k),y.r^s.pad(6,0,k,cm),k^s.pad(1,0,ovk,h),y.a.pk^s.pad(7,0,k,cm),hr^s.pad(2,0,ovk,h,cm))+tuple(x^s.pad(3,i,y.r,h) for i,x in enumerate((N.v+B64*y.a.j+B192*p,)+tuple(y.text)))+(c,)
    def record(s,vr,A,rcm,w,j,v): return tuple(x^s.pad(4,i,s.key(vr,2,0),s.P.u('i_rec_A',A)) for i,x in enumerate((rcm,w+B64*j+B192*v)))
    def seedC(s,vr,j,v): return s.key(s.key(vr,2,0),6,j+B128*v)
    def parse(s,m): return (m[1:3],[m[3+i*s.w:3+(i+1)*s.w] for i in range((len(m)-3)//s.w)]) if len(m)>=3 and m[0]==s.par else None
    def mine(s,avk,vr,h):
        m=s.parse(h.memo)
        if not m or not h.As: return None
        rcm,x=s.record(vr,h.As[-1],m[0][0],m[0][1],0,0); w,j,v=x%B64,x//B64%B128,x//B192; pk=s.pkj(avk,vr,j)
        return j,Note(pk=pk,v=w,psi=s.P.chgpsi(h.As[-1]),rcm=rcm),lambda psi:Note(pk=pk,v=v,psi=psi,rcm=s.P.H('rcm',s.seedC(vr,j,v),psi))
    def opn(s,prs,r,e,j0,cm,pk,hr):
        P=s.P; h=P.H('hct',e[-1]); x,*text=[u^s.pad(3,i,r,h) for i,u in enumerate(e[5:6+s.t])]; v,j,p=x%B64,x//B64%B128,x//B192
        if p>=len(prs) or not('sBox' in P.off or(j0 in(None,j) and prs[p][0]==cm)): return
        f=s.fp0(j,pk,hr); N=s.note(pk,prs[p][1],r,f,v,text,hr)
        if 'sCm' in P.off or ncm(P,N)==prs[p][0]: return (j,N,f,tuple(text))
    def scan(s,avk,vr,b,view=False):
        P=s.P; m=s.parse(b.memo); out=[]
        if not m: return out
        ik,ovk=s.key(vr,0,0),s.key(vr,1,0)
        for e in m[1]:
            h=P.H('hct',e[-1])
            for i in range(P.g):
                dk=s.dk(ik,i); ok,K=s.dec(dk,e[-1]); k=s.pad(5,0,K,P.H('he',s.ek(dk)),h); x=e[0]^s.pad(0,0,k); j,p=x%B128,x//B128
                if not((ok or 'sValid' in P.off) and (j//B120==s.ver or 'sVer' in P.off) and (s.key(ik,5,j)%P.g==i or 'sKey' in P.off) and p<len(b.pairs)): continue
                cm=b.pairs[p][0]; pk=e[3]^s.pad(7,0,k,cm)
                if view or 'sPk' in P.off or pk==s.pkj(avk,vr,j): hr=s.hr(s.ek(dk),pk,s.key(ik,9,j,pk)); out.append(s.opn(b.pairs,e[1]^s.pad(6,0,k,cm),e,j,cm,pk,hr))
            k=e[2]^s.pad(1,0,ovk,h); p=(e[0]^s.pad(0,0,k))//B128
            if p<len(b.pairs) and not view:
                cm=b.pairs[p][0]; hr=e[4]^s.pad(2,0,ovk,h,cm); g=s.opn(b.pairs,e[1]^s.pad(6,0,k,cm),e,None,cm,e[3]^s.pad(7,0,k,cm),hr)
                if g and ('sOut' in P.off or (g[0]//B120==s.ver+128 and g[1].pk==s.pkj(avk,vr,g[0]))) and 'sentOwn' not in P.off: out.append(g)   # sentOwn: receipts are kept also in forms with no own input
        y=s.mine(avk,vr,b)
        if y and not view: out+=[(y[0],N,0,()) for cm,N in [(b.cmx,Note(y[1],v=y[1].v-b.fee))]+[(g[0],y[2](g[1])) for g in b.pairs] if ncm(P,N)==cm]
        return [x for x in out if x]
    def line(s,ys,avk,vr,es,N,p,m=None):
        P=s.P; y=next((y for y in ys if 'mFit' in P.off or N==s.note(y.a.pk,N.psi,y.r,s.fp(y.a),N.v,y.text,s.hra(y.a))),None)
        if y is None: raise Refuse('mFit')
        P.need('mIdx',y.a.j//B120==s.ver+128*y.own and len(y.text)==s.t); e=s.entry(s.key(vr,1,0),y,N,p,m); cut=lambda e:e if m is None else e[:2]+e[3:4]+e[5:]
        P.need('mEntry',cut(e) in map(cut,es)); P.need('mOwn',not y.own or y.a.pk==s.pkj(avk,vr,y.a.j)); return ('own' if y.own else 'to',s.fp(y.a),N,tuple(y.text))
    def chk(s,q,avk,vr):
        P=s.P; es=s.parse(q.hd.memo)[1]; y=s.mine(avk,vr,q.hd); fn=q.cells[-1].fn; L=[]; z=lambda N:Note(pk=N.pk,v=N.v,psi=N.psi,rcm=N.rcm)
        if fn: X=Note(pk=fn[0],v=fn[2],psi=P.chgpsi(q.hd.As[q.lo+len(q.cells)-1]),rcm=fn[1]); P.need('mFee',y[1]==X)
        for i,c in enumerate(q.cells):
            for p,(k,N,_) in enumerate(c.acts):
                if k=='o': N=z(N); L.append(('own',0,N,()) if y[2](N.psi)==N else ('void',0,N,()) if (N.v==0 or 'voidV' in P.off) and (N.pk==0 or 'voidPk' in P.off) else s.line(q.ys,avk,vr,es,N,(q.lo+i)*P.C+p))
        for c in q.get('conds',()): l=s.line([c.y],avk,vr,es,z(c.N),c.j*P.C+c.i,c.m); P.need('shNotOwn',l[0]!='own'); L.append(l)
        return L+([('fee',0,X,fn[3])] if fn else [])
    def mintn(s,avk,vr,d,id,v): c=s.key(vr,2,0); j=s.idx(s.key(c,7,d),1); return j,Note(pk=s.pkj(avk,vr,j),v=v,psi=s.P.H('mint',id),rcm=s.key(c,8,d))
def shw(P,s,l): return P.H('shr',s,*[(P.u('i_sh_seat',a),P.u('i_sh_amt',x),P.u('i_sh_amt',y)) for a,x,y in l])
def tableok(P):
    R=P.rows
    for a,b in zip(R,R[1:]): P.need('rowTmax',a.tmax<=b.tmax); P.need('rowK',a.K<=b.K)
    P.need('rowBr',len({r.br for r in R})==len(R)); P.need('rowPin',len({r.pin for r in R})==len(R))
    for r in R: P.need('rowSlots',0<r.r<=r.tmax<=r.r*(r.nmax//r.C) and (r.tmax==r.r or r.au in('spread','e'))); P.need('rowSum',(r.nmax+2)*P.M<P.MOD); P.need('rowM',r.C<=r.m); P.need('rowJoint',not r.joint)
class Dev:
    def __init__(s,P,honest=True): s.P=P; s.seed=P.fresh(); s.honest=honest; s.mine=[]
    def sub(s,k,*x): return s.P.H('acct',s.P.H('base',s.seed),k,*x)
    def pair(s,single,lb):
        P=s.P; y=(P.H('vk',P.H('key',s.sub(P.u('i_sk_kind',1-single),P.u('i_sk_lb',lb)),5,1)),P.H('tk',P.H('ask',P.H('eo',s.seed),P.u('i_ask_kind',1-single),1,P.u('i_ask_lb',lb))))
        if s.honest: P.hkey[y[0]]=P.htk[y[1]]=s
        s.mine.append(y); return y
    def corrupt(s):
        s.honest=False
        for k,e in s.mine: s.P.hkey.pop(k,0); s.P.htk.pop(e,0)
    def part(s,ro): P=s.P; return s.sub(2,P.u('i_pt_lb',ro.label),P.u('i_pt_lz',ro.lz),P.u('i_pt_t',ro.t),P.u('i_pt_lv',tuple(P.kl(*k) for k in ro.ks)))
    def view(s,c): return s.P.H('key',s.sub(0,c.label),4) if c.single else c.vr
    def avk(s,c): return s.P.pol(c.t,c.root,s.P.H('hv',s.view(c)))
    def tag(s,c): P=s.P; return P.H('acct',s.sub(3),3,P.u('i_tg_1',c.single),P.u('i_tg_avk',s.avk(c)),P.u('i_tg_lb',c.label),P.u('i_tg_n',c.n),P.u('i_tg_pl',c.place),P.u('i_tg_key',c.key),P.u('i_tg_lz',c.lz))
    def one(s,i):
        P=s.P; P.need('scanMax',0<=i<2); k=s.pair(1,i); c=Rec(single=1,label=i,t=1,n=1,place=0,root=P.T('kn',P.dk,[P.kl(*k)]),vr=0,key=k[0],lz=1); return c,s.tag(c)
    def enrol(s,ro):
        P=s.P; k=s.pair(0,ro.label); ks=ro.ks; i=ks.index(k) if k in ks else len(ks)
        P.need('enThr',1<ro.t); P.need('enTmax',ro.t<=min(r.tmax for r in P.rows)); P.need('enSize',ro.t<=len(ks)<=2**P.dk and len(ro.parts)==len(ks)); P.need('enSort',all(a[0]<b[0] for a,b in zip(ks,ks[1:]))); P.need('enDist',len({x[1] for x in ks})==len(ks))
        P.need('enPart',i<len(ro.parts) and ro.parts[i]==s.part(ro)); c=Rec(single=0,label=ro.label,t=ro.t,n=len(ks),place=i,root=P.T('kn',P.dk,[P.kl(*x) for x in ks]),vr=P.H('vr',ro.label,ro.lz,*ro.parts),key=k[0],lz=ro.lz); return c,s.tag(c)
    def press(s,c,tag,q,acct=None):
        P=s.P; h=q.hd; R=P.row(h.br)
        if R is None: P.need('dBranch',False); R=P.rows[-1]
        P.use(R); hi=q.lo+len(q.cells); n=len(h.As); k=s.pair(c.single,c.label); avk=s.avk(c); tmp=q.get('tmp'); au=tmp or avk; whole=q.lo==0 and hi==n; ln=q.get('ln')
        P.need('dMac',tag==s.tag(c)); P.need('dShared',c.single or c.t>1); P.need('dKey',c.key==k[0] and (not c.single or c.root==P.T('kn',P.dk,[P.kl(*k)]))); P.need('scanMax',not c.single or 0<=c.label<2)
        if not(0<=q.lo<hi<=n) or any(len(x.acts)>P.C or len(x.bes)!=P.C for x in q.cells) or any(min(e)<0 for _,l in q.get('op',[]) for e in l): raise Refuse('Dshape')
        P.need('D1',all(M0.Acct.recompute(Rec(P=P,avk=au),q,i)==h.As[q.lo+i] for i in range(len(q.cells)))); acts=[a for x in q.cells for a in x.acts]
        P.need('dTmp',not tmp or all(a[0]=='o' for a in acts)); P.need('dEnd',h.exp!=0 or any(x.eb!=INF for x in q.cells)); P.need('dThr',c.t<=R.tmax and (c.t<=R.r or whole and c.t<=R.r*n))
        fn=q.cells[-1].fn; ins=sum(N.v for a,N,_ in acts if a=='s'); net=ins-sum(N.v for a,N,_ in acts if a=='o')-(fn[2] if fn else 0); cd=q.get('conds',[]); rest=max(h.n-len(acts)-len(cd),0)+(not fn); pays=None
        if P.dev=='range': P.need('D2fee',not fn or net<=h.vb); P.need('D2id',h.id==0 or net<=h.vb); P.need('D2none',fn or net<=0)
        else:
            P.need('dRange',whole or R.joint); op=q.get('op',[]); tl=q.get('tl'); sh=lambda th:next((l for z,l in op if shw(P,z,l)==th),None); sg=-1 if h.vb<0 else 1
            X=lambda th,i,lo=None:sum(e[i] for e in sh(th) or () if lo in(None,e[0])); outs=[(N,th) for a,N,th in acts if a=='o']; fees=[f for f in(fn,tl and tl.fn) if f]
            P.need('shOut',whole or all(sh(th) is not None for N,th in outs)); P.need('shFee',whole or not fn or sh(fn[1]) is not None)
            P.need('dFor',all(0<=x.j<n and 0<=x.i<len(x.al) and P.cell(x.op)==h.As[x.j] and x.op[1]==P.H('acts',*x.al) and x.al[x.i]==P.alpha('o',x.th,ncm(P,x.N)) for x in cd)); P.need('dDup',all(not q.lo<=x.j<hi for x in cd) and len({(x.j,x.i) for x in cd})==len(cd))
            P.need('shTail',not tl or(not fn and P.cell(tl.op)==h.As[-1] and tl.op[1]==P.H('acts',*tl.al) and tl.al[-1]==P.afee(P.kap(tl.fn[1],tl.fn[0]),*tl.fn[2:])))
            P.need('shCap',all(X(th,1)<=N.v for N,th in outs+[(x.N,x.th) for x in cd])); P.need('shFeeZero',all(X(f[1],1)==0 for f in fees)); P.need('shVb',all(X(f[1],2)<=abs(h.vb) for f in fees))
            pays=[(N,N.v-X(th,1)) for N,th in outs]+[(x.N,X(x.th,1,q.lo)) for x in cd]; tail=(fn[2]-X(fn[1],1),h.vb-sg*X(fn[1],2)) if fn else (X(tl.fn[1],1,q.lo),sg*X(tl.fn[1],2,q.lo)) if tl else (0,0)
            P.need('dNet',ins==sum(x for _,x in pays)+sum(tail)); P.need('shLane',not ln or tail[1]==h.vb); pays=(pays,tail)
            if whole: P.need('dWhole',not op and rest==0)
            elif not c.single: P.need('dBind',not ln and any(q.cells[0].ze==P.H('bind',z,tail,tuple(sorted((x.N.pk,x.N.v,X(x.th,1,q.lo)) for x in cd))) for z,_ in op))
        L=None
        if P.memo_on:
            X_=next((Memo(P,v) for v in (R.vers if 'dVer' not in P.off else (2,3,4)) if h.memo[:1]==(Memo(P,v).par,)),None)
            if not X_ or len(h.memo)<3: raise Refuse('dVer')
            P.need('mLen',h.n==P.C*n and len(h.memo)==3+X_.w*n); L=X_.chk(q,avk,s.view(c)); P.need('dOwnMax',sum(l[0]=='own' and l[2].v>0 or l[0]=='fee' and l[2].v>l[3] for l in L)<=2)
        tx=P.tx(h); m=P.msg(tx,q.lo,hi)
        if ln: P.lsig.add((h.id,tx))
        if not tmp and not R.eo: P.sigs.add((k[0],m))
        if R.eo and (not tmp or 'eTmp' in P.off): P.rowlog.add((P.uk(P.H('al',q.eta,P.u('i_al_A',h.As[0])),k[1]),P.u('i_lb_f',q.get('f') if 'eF' in P.off and 'f' in q else P.fS(h,0))))
        P.runs.append(Rec(dev=s,acct=acct,avk=avk,au=au,key=k[0],q=q,tx=tx,lo=q.lo,hi=hi,eff=eff(h),net=net,m=m,tmp=tmp,lines=L,pays=pays,vr=s.view(c),C=P.C,ln=ln,card=c))
class Acct(M0.Acct):
    def __init__(s,P,honest=True,t=None,n=None,bad=None,devs=None,label=None,ks=None,i=0):
        c=CFG if honest else dict(t=1,n=1,bad=1); t,n,bad=[c[k] if x is None else x for k,x in(('t',t),('n',n),('bad',bad))]; s.P,s.t=P,t
        s.devs=devs or [Dev(P,j>=bad) for j in range(n)]
        if len(s.devs)==1 and t==1 and ks is None: d=s.devs[0]; s.cards=[d.one(i)]; s.ks=[d.pair(1,i)]; s.vr=d.view(s.cards[0][0])
        else:
            lb=label or P.fresh()*256+1
            if ks is None: s.devs.sort(key=lambda d:d.pair(0,lb))
            s.ks=ks(lb) if ks else [d.pair(0,lb) for d in s.devs]; s.ro=ro=Rec(label=lb,lz=0,t=t,ks=s.ks); ro.parts=[d.part(ro) if d else 5 for d in s.devs]; s.vr=P.H('vr',lb,0,*ro.parts); s.cards=[d.enrol(ro) if d and d.honest else None for d in s.devs]
        s.lv=[P.kl(*k) for k in s.ks]; s.root=P.T('kn',P.dk,s.lv); s.hv=P.H('hv',s.vr); s.avk=P.pol(t,s.root,s.hv); s.hk=P.H('key',s.vr,3); P.accts.setdefault(s.avk,s)
        if honest: P.honest[s.avk]=s
    def bad(s): return [i for i,d in enumerate(s.devs) if not(d and d.honest)]
    def safe(s): return len(s.bad())<max(s.t,1)
    def Q(s): b=s.bad(); return sorted((b+[i for i in range(len(s.devs)) if i not in b])[:max(s.t,1)])
    def rw(s,i): i%=len(s.ks); return Rec(key=s.ks[i][0],tk=s.ks[i][1],path=s.P.pth('kn',s.P.dk,s.lv,i))
    def press(s,q,who=None):
        for i in (q.get('Q') or s.Q()) if who is None else who:
            if i<len(s.devs) and s.devs[i] and s.devs[i].honest: s.devs[i].press(*s.cards[i],q.cp(),s)
    def plan(s,ins,outs,chg,vb=0,id=0,ext=0,memo=0,eb=99,z=None,exp=0,br=None,Q=None,ys=(),sign=True):
        P=s.P; R=P.use(P.row(br or P.cur)); s._k=dict(exp=exp,br=R.br,Q=Q,ys=ys,memo=memo,sign=sign,seeds=[o[2] if len(o)>2 else None for o in outs],outs=outs)
        if s.t>R.r and R.au!='cycle' and not P.memo_on: outs=list(outs)+[(0,0)]*max(0,(-(-s.t//R.r)-1)*P.C+1-len(ins)-len(outs))
        M0.Draft=lambda P,cells,fn,vb,id,ext,memo,mask:s._d(cells,fn,vb,id,ext,mask,not ins); s.press=lambda q:None
        z=P.fresh() if z is None else z; z=P.H('z',z,R.br,exp,tuple(s._k['seeds']),P.u('i_z_Q',tuple(Q or ())))
        try: pl=M0.Acct.plan(s,ins,[o[:2] for o in outs],chg,vb,id,ext,0 if callable(memo) else memo,eb,z)
        finally: del s.press
        if sign: s.press(pl.req(0,len(pl.cells)))
        return pl
    def _d(s,cells,fn,vb,id,ext,mask,tmp):
        P=s.P; k=s._k; sd=list(zip(k['outs'],k['seeds'])); T=Acct(P,False,devs=[Dev(P,False)]) if tmp and P.dev!='range' else None
        for c in cells:
            c.Q=k['Q']; c.avk=T.avk if T else c.avk
            for a in c.acts:
                x=next((x for x in sd if a.kind=='o' and x[1] and tuple(x[0][:2])==(a.pk,a.v)),None)
                if x: sd.remove(x); a.rcm=P.H('rcm',x[1],P.pad(c.rho,a.s))
        d=Draft(P,cells,fn,vb,id,ext,k['memo'],mask,br=k['br'],exp=k['exp']); d.ys=k['ys']; d.tmp=T and T.avk; d.ln=bool(id) and P.lown.get(id) is s; return d
    def prove(s,pl,ch,l,fee):
        if l>len(ch) or not all(s.accept(a.N.k,a.N,ch) for c in pl.cells for a in c.acts if a.kind=='s'): raise Refuse('prove')
        f=pl.form(ch,l,fee)
        for j in range(len(f.As)): V(s.P,ch.anc[l][0],f,j,f.VW[j])
        return f
    def adr(s,ver=2,y=0): X=Memo(s.P,ver); return X.adr(s.avk,s.vr,X.idx(X.key(X.key(s.vr,0,0),6,y)))
    def pay(s,ins,to,cap,own=(),vb=0,id=0,exp=0,eb=99,br=None,z=None,Q=None,ver=None,sign=True,edit=None):
        "plan with a memo: to = (address, v, text)"
        P=s.P; R=P.use(P.row(br or P.cur)); X=Memo(P,ver or R.vers[0]); z=z or P.fresh(); v=sum(N.v for _,N in ins)-vb-cap-sum(y[1] for y in to)-sum(own); chg=X.key(s.vr,2,0)
        ck=P.H('ck',s.hk,z,R.br,exp,eb,vb,id,cap,tuple(ncm(P,N) for _,N in ins),tuple((X.fp(a),u,t) for a,u,t in to),tuple(own),P.u('i_z_Q',tuple(Q or ()))); co=lambda *a:P.H('sco',ck,*a); to=list(to)
        for a,u in enumerate(own): y=co(a,0,0,0); j=X.idx(P.H('sco',chg,y,0),1); to.append((Rec(j=j,pk=s.pk(j),tau=P.H('sco',chg,y,3),ek=X.ek((P.H('sco',chg,y,1),P.H('sco',chg,y,2)))),u,(0,)*X.t))
        ys=[Rec(a=a,r=co(i+1),text=t,own=a.j>=128*B120,v=u) for i,(a,u,t) in enumerate(to)]; j=X.idx(co(0),1); c=max(len(to),-(-(len(ins)+len(to)+1)//P.C),-(-s.t//R.r) if ins or 'padAll' not in P.off else 0)
        outs=[(s.pk(j),v,X.seedC(s.vr,j,v))]+[(y.a.pk,y.v,X.seed(y.r,X.fp(y.a),y.v,y.text,X.hra(y.a))) for y in ys]; outs+=[(0,0,co(a,0,0)) for a in range(c*P.C-len(ins)-len(outs))]
        def memo(d):
            es=[X.entry(X.key(s.vr,1,0),y,a.N,i*P.C+p) for i,ce in enumerate(d.cells) for p,a in enumerate(ce.acts) if a.kind=='o' for y in ys if a.N==X.note(y.a.pk,a.N.psi,y.r,X.fp(y.a),a.v,y.text,X.hra(y.a))]; A=d.hd.As[-1]
            for a in range(c-len(es)): f=lambda b:P.H('sco',co(a,b),P.u('fil.A',A)); es.append(tuple(f(3+b) for b in range(6+X.t))+(X.enc(X.ek((f(0),f(1))),f(2))[0],))
            m=[(X.par,),X.record(s.vr,A,d.fn[1],d.fn[2],j,v)]+sorted(es,key=lambda e:P.H('hct',e[-1])); m=edit(X,d,m) if edit else m; return tuple(x for e in m for x in e)
        return s.plan(ins,outs,(s.pk(j),cap,cap),vb,id,0,memo,eb,z,exp,R.br,Q,ys,sign)
    def found(s,ch,vr=None,view=False):
        P=s.P; vr=vr or s.vr; vs=sorted({v for r in (P.rows if 'allVers' not in P.off else P.rows[-1:]) for v in r.vers}); o=[x for _,f in ch.forms() for v in vs for x in Memo(P,v).scan(s.avk,vr,f,view)]; X=Memo(P,1)
        for ms in ch.mints:
            for m in ms:
                if len(m)>4: j,N=X.mintn(s.avk,vr,m[4],m[0],m[2]); o+=[(j,N,0,())] if P.kap(N.rcm,N.pk)==m[1] or 'sMint' in P.off else []
        return o
D0=M0.Draft
class Draft(D0):
    def __init__(s,P,cells,fn,vb=0,id=0,ext=0,memo=0,mask=0,o0=0,n=None,br=None,exp=0):
        s.R=R=P.use(P.row(br or P.cur) or P.rows[-1]); r=R.r; s.ys,s.tmp,s.ln=(),None,False
        for j,c in enumerate(cells):
            a=c.A=P.accts[c.get('savk',c.avk)]; c.setdefault('z0',c.ze); c.q=c.get('Q') or a.Q(); c.wide=a.t>r and R.au=='spread'; c.bd=c.get('b',c.q[min(r*j+r-1,len(c.q)-1)])
            if c.wide and not c.get('raw'): c.ze=P.sq(c.z0,c.get('sj',j),c.bd)
        D0.__init__(s,P,cells,fn,vb,id,ext,0,mask,o0,n); h=s.hd; h.br,h.exp,h.memo0=br or P.cur,exp,memo; m=memo(s) if callable(memo) else memo if isinstance(memo,tuple) else (memo,); s.eta=P.H('eta',cells[0].z0 if cells else 0); al=P.H('al',s.eta,P.u('i_al_A',h.As[0] if cells else 0))
        for j,c in enumerate(cells):
            q=c.q; k=r*j if c.wide else 0
            if R.au=='cycle': c.rs=[c.A.rw(i) for i in q]
            elif not R.eo: c.rs=[c.A.rw(q[min(k+i,len(q)-1)]) for i in range(r)]
            else: c.rs=[c.A.rw(i).cp(a=al) for i in q]
        lk=next((c for c in cells if R.eo and (c.get('link') or len(c.A.devs)==1 and not c.A.bad()) and not c.get('inside') and c.rs),None); s.tw=Rec(a=al,tk=lk.rs[-1].tk) if lk else Rec(a=P.H('al',s.eta,9),tk=P.H('tk',s.eta,9))
        for c in cells:
            if lk and c.A is lk.A and c.rs: c.rs[-1].lk=True
        h.memo=m
    def req(s,lo,hi): s.P.use(s.R); return D0.req(s,lo,hi).cp(eta=s.eta,ys=s.ys,tmp=s.tmp,ln=s.ln,Q=None if s.tmp else s.cells[lo].q)
    def form(s,ch,l,fee=0,e=None,last=False):
        P=s.P; P.use(s.R); a=ch.anc[l]; f=D0.form(s,Rec(anc={l:a[:3]},path=ch.path,read=ch.read),l,fee,e,last)
        for j,(c,w,v) in enumerate(zip(s.cells,f.SW,f.VW)):
            p=s.cells[j-1]; v.span=a[3]; v.top=min(f.e,P.ep(l)); w.update(t=c.A.t,root=c.A.root,hv=c.A.hv,rows=[x.cp() for x in c.rs],z=c.z0,b=c.bd,ze=c.ze,zP=p.z0,bP=p.bd,zeP=p.ze,restP=P.rest(*s.ops[j-1][1:]),beP=p.bes[0],besP=p.bes,aksP=s.ws[j-1].aks[1:])
        f.ot,f.tw=s.P.uk(s.tw.a,s.tw.tk),s.tw
        return f
