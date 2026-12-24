# ideal world: the simulator, which reads cells at told symbols only, and the objects of F
from real import *
AcD=NT('AcD','s t keys'); AD=NT('AD','s bl nk ac'); ND=NT('ND','ad rcm v al j'); SD=NT('SD','par ad key lb sa')
def vleaf(x,k): l=leaf(x('Y',k),UW); l.rnd=x('ord',k); return l
def vlv(x,a): return sorted((vleaf(x,k) for k in a.keys),key=lambda l:l.rnd)
def vseat(x,a): return tree(vlv(x,a)),x('hv',a.s),2**a.t-1
def vak(x,d): return H('ak',x('bl',d.s),mkkd(*vseat(x,d.ac))) if d.bl else x('ak',d.s)
def vpk(x,d): return H('pk',vak(x,d),H('nk',x('nk',d.s),w.pid) if d.nk else x('nkh',d.s))
def vrcm(x,r): return r if isinstance(r,Tm) else x('rcm',r)
def vc(x,n): return wd(mkcm(H('ow',vrcm(x,n.rcm),vpk(x,n.ad)),n.al,n.j,n.v),0,1)
def vy(x,n,f): c=vc(x,n); return H('nf',H('xor',H('k1',x('nk',n.ad.s),c),H('k2',vrcm(x,n.rcm),c)),w.pid,c,f)
def vstr(x,d): return d if isinstance(d,Str) else Str(d.par,vpk(x,d.ad),H('ek',x('dk',d.key),PARS[d.par]),x('lb',d.lb),x('sa',d.sa))
def vsl(x,L,J,d):
    sy,nd=L['sl'][J][d]
    if not nd and L['op'] and J not in L['op']['tr']: raise Halt('Sim lacks the note of an open input')
    return vy(x,*nd) if nd else d_y(x('s',L['plan'],J,L['op']['tr'][J]),L['e']+d) if L['op'] else x('y',sy)
class Sim:
    def __init__(s,xi,file): s.x=xi; s.file=file; s.P={}; s.byc={}; s.bym={}; s.pay={}; s.skip=set(); s.c={}
    def plan(s,L):
        x=s.x; p=L['plan']; n=L['n']; C=C_(n); O=L['op']
        if p in s.P: return s.P[p]
        ow0=H('ow',x('rcm',L['chg'][1]),vpk(x,L['chg'][0])) if L['chg'] else x('ow',p,0) if O else None; wi=se=None
        if O:
            ac=O['ac']; st=vseat(x,ac); kd=mkkd(*st); lv=vlv(x,ac); vo=[O['w']]+O['vals']+[0]; nd=[a[0][1] and a[0][1][0] for a in L['sl']]+[None]; sm=a=0; r=st[2]; T=[]; se={}
            for g in range(C):
                k=O['seat'][g] if g<len(O['seat']) else None; ps=lv.index(vleaf(x,k)) if k is not None else None
                se[g]=Seat(*st,k is not None,x('Y',k) if k is not None else Fk(x('z',p,g)) if g<L['R'] else 0,UW,ps or 0,x('k',p,g))
                wl=(vo[2*g],O['cap'] if g==0 else 0,O['lmax']); sm=(sm+sum(y.v for y in nd[2*g:2*g+2] if y)-vo[2*g]-vo[2*g+1]-(L['vbal'] if g==0 else 0))%MOD
                if k is not None: a|=1<<ps; r//=2
                T.append((x('th',p,g),sm,a,r,mkD(ow0 if g==0 else 0,*wl,tid(L['tp']),*[vc(x,y) if y else 0 for y in nd[2*g:2*g+2]]),wl))
            B=[mkB(*T[g][:5],kd,n,g) for g in range(C)]
        else: B=[x('B',p,g) for g in range(C)]
        A=tuple(map(name,B)); pa=[(n,(x('p1',p,0),x('p2',p,0),x('p3',p,0) if OPT.get('narrow') else (x('p4',p,0),x('p3',p,0))))]; ows=[ow0]; cm=[None]
        for J,(kind,d,note) in enumerate(L['out'],1):
            al=mkal(A,J//2); pt=(L['pl'][J],(x('p1',p,J),x('p2',p,J),x('p3',p,J))); v=O['vals'][J-1] if O else None; ow=x('ow',p,J) if O else None; rc=None
            if kind=='half': ek=H('ek',x('dk',d[1]),PARS[d[0]]); co=x('coin',p,J); pt=(pt[0],(pt[1][0],H('ct',ek,co),X(G(H('kk',ek,co),'mask',d[0],H('he',ek),al,J),(x('lb',d[2]),0))))
            if kind=='open':
                st_=vstr(x,d[0]); v=d[2]; pt,rc=mkpart(st_,x('coin',p,J),v,d[1],al,J); ow=H('ow',rc,st_.pk)
                if isinstance(d[0],SD): s.pay[d[0]]=st_; s.file('str',st_,d[0].sa)
            elif note: v=note[2]; ow=H('ow',x('rcm',note[1]),vpk(x,note[0]))
            cm.append(mkcm(ow,al,J%2,v) if ow else x('cm',p,J)); pa.append(pt); ows.append(ow); s.file('out',(p,J),(cm[J],rc,al))
            if not (kind=='open' and isinstance(d[0],Str)) or not on('I.skip'): s.skip.add((al,J,pt,cm[J]))
        f=Form(L['br'].name,n,L['R'],L['vbal'],L['exp'],L['tp'],A,tuple(cm),tuple(pa),None,None,None,None,()); m=mk_m(f); ap={}
        for g in range(L['R']):
            if O and not se[g].on: ap[g]=aprove(f.br,m,g,x('z',p,g),se[g].k,x('ft',p,g))
            else: ap[g]=areg(f.br,m,g,ABody(x('ab1',p,g),Lk(se[g].k,se[g].Y) if O else x('pc',p,g),x('ab2',p,g)))
        if O: s.bym[m]=(p,O['cap'],O['lmax']); ows.append(0); wi=[Wit(kd,*T[g][:4],*T[g-1][:5],*T[g][5],tuple(ows[2*g:2*g+2]),tuple(vo[2*g:2*g+2]),se[g],None,0,0) for g in range(C)]
        s.P[p]=(f,B,ow0,ap,wi); return s.P[p]
    def tell(s,L,job=False):
        x=s.x; f0,B,ow0,ap,wi=s.plan(L); p=L['plan']; O=L['op']; n=f0.n; e,pb,fee=L['e'],L['p'],L['fee']; al=mkal(f0.a,0); rt_,nr_,z_=L['roots']; C=C_(n)
        c0=mkcm(ow0,al,0,O['w']-fee if O else L['chg'][2]) if ow0 else x('cm',p,0,fee); s.file('out',(p,0,fee),(c0,None,al))
        ys=[[vsl(x,L,J,d) for J in range(n)]+[d_y(0,e+d)] for d in range(pb+1)]
        f=f0._replace(cm=(c0,)+f0.cm[1:],l=L['l'],fee=fee,nf0=tuple(map(name,ys[0][:n])),nf1=tuple(map(name,ys[1][:n])) if pb else None)
        c=core(f); K=step(L['br'],e); X_=Stm(f,c,rt_,nr_,z_,e,pb,H('ty',f.br,K),H('nx',c,rt_,z_),mk_m(f),K); r=L['rel']
        if O:
            ls=leafset(rt_.a[1]); ins=[]
            for J in range(n):
                y=L['sl'][J][0][1]
                if y: y=y[0]; cm=vc(x,y).a[0]; ins.append(In(True,x('bl',y.ad.s),x('nk',y.ad.s),vrcm(x,y.rcm),y.v,y.al,y.j,[b for b in range(FMAX+1) if wd(cm,b,1) in ls][0],0))
                else: ins.append(In(False,0,0,0,0,0,0,e,x('s',p,J,O['tr'][J])))
            ins.append(In(False,0,0,0,0,0,0,e,0)); wi=[W_._replace(ins=tuple(ins[2*g:2*g+2]),vo=(W_.w-fee,W_.vo[1]) if g==0 else W_.vo) for g,W_ in enumerate(wi)]
            if job: return (f0,wi,{g:a for g,a in ap.items() if not wi[g].seat.on})
            st,bd=provef(X_,wi,x('ck1',r))
        else:
            st=[];bd={}
            for u in range(-(-C//SH)):
                d,b=commit(X_,u,{g:(x('k1',r,g),(tuple(ys[0][2*g:2*g+2]),tuple(ys[1][2*g:2*g+2]) if pb else (0,0),B[g],B[g-1],(x('nu',r,g),x('tg',r,g),x('ce',r,g)) if z_!=0 else 0),x('pc',p,g),x('k2',r,g)) for g in range(C) if g//SH==u})
                st.append((('s',u),d)); bd.update(b)
                for g in b: w.proved[rec(X_,u,d),g]=1
        k=fkey(f,release(0,f,st,bd,ap).forms[0][2]); s.file('stub',k,r); s.byc[X_[1:5]]=r; return CO(release(k,f,st,bd,ap),{k:X_},{})
    def read(s,par,b):
        n=ok(par,b)
        if not n: return None,0,0
        kd=[];rep=[]
        for i,X_ in enumerate(n.info):
            f=X_.f; y=s.bym.get(X_.m); kd.append(('a',s.byc[X_[1:5]]) if X_[1:5] in s.byc else ('b',y[0]) if y and f.fee<=y[1] and f.l<=y[2] else ('c',))
            for J in range(1,f.n):
                ln,p=f.parts[J]; al=mkal(f.a,J//2)
                if (al,J,f.parts[J],f.cm[J]) in s.skip or not (isinstance(p,tuple) and len(p)==3): continue
                for d,t in s.pay.items():
                    K1=decaps(t.ek.a[0],p[1])
                    if ln==PARS[t.par] and unX(G(K1,'mask',t.par,H('he',t.ek),al,J),p[2])==(t.lb,0):
                        K=kK(t.par,K1,p[1],t.ek,t.pk,t.lb,t.sa); z=unX(H('pd',K,al,J),p[0]); rc=H('ch',K,al,lam(f.parts[J]),J)
                        if z and rng_(z[0],VB) and mkcm(H('ow',rc,t.pk),al,J%2,z[0]) is f.cm[J]: rep.append((i,J,d.sa,rc,z))
        return n,kd,rep
    def move(s,h,k,a):
        c=s.c
        if k=='rel': c[h]=s.tell(a)
        if k=='join': c[h]=c_join(c[a[0]],c[a[1]])
        if k=='cut': c[h]=c_cut(c[a[0]],a[1])
        if k=='unite': c[h]=c_unite(c[a[0]],c[a[1]])
        if k=='seal': c[h]=c_seal(a[1],c[a[0]])
        if k=='merge' and h not in c: c.update(zip(a[6],c_merge(a[0],[c[i] for i in a[1]],*a[2:6])))
SN=NT('SN','key lst S dep sl')       # F's node: symbol, list, weight, uncut depth, slots
FO=NT('FO','forms tops tk')          # forms {id: (shadow form, roots)}, tops SN or ('c',id,g,list)
def fbelow(t,N=None):
    if not isinstance(t,SN): return [t]
    if N is not None: N.append(t.key)
    return [c for x in t.sl if x for c in fbelow(x,N)]
def fcut(t,ks):
    if not isinstance(t,SN): return None if t in ks else t
    sl=tuple(x and fcut(x,ks) for x in t.sl); return t._replace(sl=sl) if any(sl) else None
def fun(a,b): return a or b if not (a and b) else a._replace(sl=tuple(map(fun,a.sl,b.sl))) if isinstance(a,SN) else a
