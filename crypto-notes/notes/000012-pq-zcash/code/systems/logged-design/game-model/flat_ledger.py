# flat ledger: memo, copies, twins, change; validator without proofs; Real, F, Sim
from real import *
Fm=NT('Fm','a tp cm ent y l fee nf'); J=3
class Tp:
    def __init__(s,p,b): s.p=p; s.b=b; s.t=p.t+1 if p else 0; s.ch=(p.ch if p else [])+[s]; s.rt=H('rt',p.rt,tuple(f.cm for f in b)) if b else (p.rt if p else 0); s.F=dict(p.F) if p else {}; s.co=set(p.co) if p else set()
def er(t): return t//4
def mm(f): return H('tx',f.a,f.tp,f.cm[1:],f.ent,f.y)
def stx(t,f): return (f,t.ch[f.l].rt,tuple(t.F.get(e,frozenset()) for e in range(er(f.l))))
def V(p,b):
    n=Tp(p,b)
    for f in b:
        if f.l>p.t or er(f.l)!=er(p.t) or (f.tp and f.tp in n.co): return None
        n.co.add(f.tp)
        for x in f.nf:
            if x in n.F.get(er(p.t),()): return None
            n.F[er(p.t)]=n.F.get(er(p.t),frozenset())|{x}
    return n
def enc(ek,pt,c): return (H('ct',ek,c),X(H('kk',ek,c),pt))
def dec(d,E): return unX(decaps(d,E[0]),E[1])
def yy(nk,rc,cm,f): return H('nf',H('xor',H('k1',nk,cm),H('k2',rc,cm)),cm,f)
def ports(f,ys,B,nu,k,sg,ws): return (f,ys,B,nu,tuple(X(m,k) if o else m for o,m in ws),X(H('st',k),sg) if sg else k)
def wm(bl,nk,rc,cm,nu,i): return H('xor',H('w1',yy(nk,rc,cm,0).a[0],nu,i),H('w2',bl,nu,i))
class RF:
    def __init__(s,seed,mk): s.seed=seed; s.mk=mk; s.sd=[new(),new()]; s.pl=[]; s.pk_={}; s.nid={}; s.nt=[]
    def k(s,r,u): return G(G(s.sd[u[0]],'vr'),r,u[1] if r not in ('ok','hk') else 0)
    def ak(s,u): return H('ak',s.k('bl',u),H('kd',H('vk',G(s.sd[u[0]],'sk'))))
    def pair(s,u): return (H('pk',s.ak(u),H('nk',s.k('nk',u))),H('ek',s.k('dk',u),1))
    def tri(s,f,j,A):
        if j:
            for u in range(J):
                x=dec(s.k('dk',(A,u)),f.ent[j])
                if x: yield (A,u),x[1],x[0],x[2]
        else:
            x=unX(H('pd',s.k('ok',(A,0)),f.a),f.y)
            if x is not None: yield (A,0),H('ch',s.k('ok',(A,0)),H('en',f.ent[1][1])),x-f.fee,None
    def cr(s,n): return [((n.t,i,j),u,rc,v,tx,f.cm[j]) for i,f in enumerate(n.b) for j in range(len(f.cm)) for A in (0,1) for u,rc,v,tx in s.tri(f,j,A) if v>=0 and mkcm(H('ow',rc,s.pair(u)[0]),f.a,j,v) is f.cm[j]]
    def Post(s,p,b):
        n=V(p,b)
        for c in (s.cr(n) if n else ()):
            if c[5] not in s.nid: s.nid[c[5]]=len(s.nt); s.nt.append(c[1:4]+(n.b[c[0][1]].a,c[0][2],c[5]))
        return n
    def Scan(s,t): return [(p,s.nid.get(cm),u,v,tx,not any(name(yy(s.k('nk',u),rc,cm,f)) in F for f,F in t.F.items() if f>=er(p[0]-1))) for n in t.ch[1:] for p,u,rc,v,tx,cm in s.cr(n)]
    def good(s,t,ins,l=99): c={x[1]:x for x in s.Scan(t)}; return all(i in c and c[i][5] and c[i][0][0]<=l for i in ins)
    def Plan(s,t,A,ins,outs,tp,wv,fr,mk):
        if not s.good(t,ins): return None
        outs=tuple((s.pair(a) if isinstance(a[0],int) else a,v,x) for a,v,x in outs); hk=s.k('hk',(A,0)); ck=G(hk,fr,tuple(s.nt[i] for i in ins),outs,tp,wv)
        if ck in s.pk_: return s.pk_[ck]
        p=s.pk_[ck]=len(s.pl); po=perm(s.seed,p,'o',2); ent=[0]; ow=[0]; vo=[wv]; sl=[(list(ins)+[None]*3)[i] for i in perm(s.seed,p,'i',3)]
        for j,i in enumerate(po,1):
            if i<len(outs): (pk,ek),v,x=outs[i]; pt=(v,G(ck,'rcm',j),x); ent.append(enc(ek,pt,G(G(ck,'ec'),ek,pt))); ow.append(H('ow',pt[1],pk)); vo.append(v)
            else: ent.append((H('ct',H('ek',G(ck,1,j),1),G(ck,2,j)),G(ck,3,j))); ow.append(G(ck,4,j)); vo.append(0)
        ok_=s.k('ok',(A,0)); ow[0]=H('ow',H('ch',ok_,H('en',ent[1][1])),s.pair((A,0))[0]); B=H('B',G(ck,'th'),ow[0],wv,tp,tuple(s.nt[i][5] if i is not None else 0 for i in sl)); a=name(B)
        f=Fm(a,tp,(0,)+tuple(mkcm(ow[j],a,j,vo[j]) for j in (1,2)),tuple(ent),X(H('pd',ok_,a),wv),0,0,0); s.pl.append(dict(A=A,f=f,B=B,ow=ow,vo=vo,sl=sl,ck=ck,hk=hk,mk=mk,po=po,outs=outs,sk=G(s.sd[A],'sk') if ins else G(ck,'sk'))); return p
    def ss(s,p,i,tr): return G(p['hk'],p['B'].a[0],mm(p['f']),i,tr)
    def Release(s,q,t,fee,fr,job):
        p=s.pl[q]; f=p['f']; e=er(t.t); N=[i is not None and s.nt[i] for i in p['sl']]
        if any(mm(g) is mm(f) for n in t.ch[1:] for g in n.b) or not s.good(t,[i for i in p['sl'] if i is not None]): return None
        S=[o or [x for x in (s.ss(p,i,r) for r in range(9)) if name(d_y(x,e)) not in t.F.get(e,())][0] for i,o in enumerate(N)]; ys=tuple(yy(s.k('nk',o[0]),o[1],o[5],e) if N[i] else d_y(o,e) for i,o in enumerate(S))
        g=f._replace(cm=(mkcm(p['ow'][0],f.a,0,p['vo'][0]-fee),)+f.cm[1:],l=t.t,fee=fee,nf=tuple(map(name,ys))); sg=H('sig',p['sk'],mm(f)); c=G(p['hk'],fr,stx(t,g),sg)
        if job: return (f,H('vk',p['sk']),sg,p['B'].a[0],p['ow'],p['vo'],[(s.k('bl',o[0]),s.k('nk',o[0]))+o[1:] if N[i] else o for i,o in enumerate(S)])
        return ports(g,ys,p['B'],G(c,'nu'),G(c,'k'),sg,[(1,wm(s.k('bl',o[0]),s.k('nk',o[0]),o[1],o[5],G(c,'nu'),i)) if o else (0,G(c,'wr',i)) for i,o in enumerate(N)])
    def Show(s,k,u): return s.pair(u) if k==0 else s.k('dk',u) if k==1 else (s.ak(u),s.k('nk',u))
    def Tell(s,i): o=s.nt[i]; return s.pair(o[0])[0],o[2],o[1]
    def List(s,i,f): o=s.nt[i]; return name(yy(s.k('nk',o[0]),o[1],o[5],f))
    def Luck(s,k,u,a): return H('pd',s.k('ok',u),a) if k else s.pair(u)
class IF:      # F; the methods s_* are Sim's and read told symbols only
    def __init__(s,seed,mk): s.seed=seed; s.mk=mk; s.told=set(); s.pl=[]; s.pk_={}; s.nt=[]; s.nid={}; s.ts={}; s.P={}; s.rel={}; s.sh={}; s.back={}; s.ka=[]
    def x(s,r,y,*a,free=False):
        if y not in s.told and not free: raise Halt('untold '+r)
        return H('$xi',r,y,*a)
    def ad(s,u,tell=True):
        d=(('u',u),s.mk[u],('A',u[0]) if s.mk[u]['bl'] else None)
        if tell: s.told|={d[0],d[2]}; s.sh[d[0]]=d
        return d
    def s_ak(s,d,fr=False): return H('ak',s.x('bl',d[0],free=fr),H('kd',H('vk',s.x('sk',d[2],free=fr)))) if d[1]['bl'] else s.x('ak',d[0],free=fr)
    def s_pair(s,d,fr=False): return (H('pk',s.s_ak(d,fr),H('nk',s.x('nk',d[0],free=fr)) if d[1]['nk'] else s.x('nkh',d[0],free=fr)),H('ek',s.x('dk',d[0],free=fr),1))
    def s_rc(s,r):
        if isinstance(r,Tm): return r
        s.told.add(r); y=s.x('rcm',r); s.back[y]=r; return y
    def note(s,i): u,r,v,a,j,cm,ro=s.nt[i]; d=s.ad(u); r=s.s_rc(r); return d,r,v,a,j,mkcm(H('ow',r,s.s_pair(d)[0]),a,j,v)
    def nm(s,i,f):
        if s.nt[i][6] and s.mk[s.nt[i][0]]['nk']: o=s.note(i); return yy(s.x('nk',o[0][0]),o[1],o[5],f),o
        s.told.add(('nf',i,f)); return s.x('y',('nf',i,f)),None
    def Scan(s,t): sp=s.ts.get(id(t),({},[],()))[0]; return [(p,i,s.nt[i][0],s.nt[i][2],tx,i not in sp) for p,i,tx in s.ts.get(id(t),(0,[]))[1]]
    good=RF.good
    def Plan(s,t,A,ins,outs,tp,wv,fr,mk):
        if not s.good(t,ins): return None
        fl={s.s_pair(d):k[1] for k,d in s.sh.items()}; outs=tuple((fl.get(a,a),v,x) for a,v,x in outs); k=(A,fr,ins,outs,tp,wv)
        if k not in s.pk_: p=s.pk_[k]=len(s.pl); po=perm(s.seed,p,'o',2); s.pl.append(dict(A=A,o=[((A,0),wv,None)]+[outs[i] if i<len(outs) else None for i in po],ro=[mk['rcm'][0]]+[mk['rcm'][i+1] for i in po],tp=tp,op=mk['open'],sl=[(list(ins)+[None]*3)[i] for i in perm(s.seed,p,'i',3)]))
        return s.pk_[k]
    def Release(s,q,t,fee,fr,job):
        p=s.pl[q]; e=er(t.t); y=('p',q); x=s.x; op=p['op']
        if q in s.ts.get(id(t),(0,0,()))[2] or not s.good(t,[i for i in p['sl'] if i is not None]): return None
        s.told.add(y); N=[i is not None and s.nm(i,e) for i in p['sl']]; wv=p['o'][0][1]; ac=[o[1][0][2] for o in N if o and o[1] and o[1][0][2]]
        if q not in s.P:
            ent=[0];ow=[];vo=[];u0=s.ad((p['A'],0))[0] if op or p['ro'][0] else None; hon=[]
            for j,o in enumerate(p['o']):
                z=o and not isinstance(o[0][0],int); pr=(o[0] if z else s.s_pair(s.ad(o[0]))) if o and p['ro'][j] else None; tx=z or (o and j and s.mk[o[0]]['dk'])
                ow.append(H('ow',s.s_rc(('r',q,j)),pr[0]) if pr else x('ow',y,j) if op else None); vo.append((o[1] if o else 0) if op or pr else None); hon.append(None if z else ('u',o[0]) if tx else 1)
                if j: ent.append(enc(pr[1],(o[1],s.s_rc(('r',q,j)),o[2]),x('c',y,j)) if tx else (x('e1',y,j),x('e2',y,j)))
            B=H('B',x('th',y),ow[0],wv,p['tp'],tuple(o[1][5] if o else 0 for o in N)) if op else x('B',y); a=name(B)
            s.P[q]=(Fm(a,p['tp'],(0,)+tuple(mkcm(ow[j],a,j,vo[j]) if ow[j] else x('cm',y,j) for j in (1,2)),tuple(ent),X(x('pad',u0,a if on('f.pad') else y),wv) if op else x('y',y),0,0,0),B,ow,vo,u0,hon,op)
        f,B,ow,vo=s.P[q][:4]; S=[o or ([c for c in (x('s',y,i,r) for r in range(9)) if name(d_y(c,e)) not in t.F.get(e,())][0] if op else 0) for i,o in enumerate(N)]
        ys=tuple(o[0] if N[i] else d_y(o,e) if op else x('y',y,i,e) for i,o in enumerate(S)); g=f._replace(cm=(mkcm(ow[0],f.a,0,wv-fee) if ow[0] else x('cm',y,0,fee),)+f.cm[1:],l=t.t,fee=fee,nf=tuple(map(name,ys)))
        sk=x('sk',ac[0]) if ac else x('sk',y) if op else None; sg=sk and H('sig',sk,mm(f)); st=stx(t,g); c=lambda *r: x('c1',y,fr,st,*r)
        if job: return (f,H('vk',sk),sg,B.a[0],ow,vo,[(x('bl',o[1][0][0]),x('nk',o[1][0][0]))+o[1][1:] if N[i] else o for i,o in enumerate(S)])
        s.rel[st]=q; return ports(g,ys,B,c('nu'),c('k'),sg if ac else None,[(1,wm(x('bl',o[1][0][0]),x('nk',o[1][0][0]),o[1][1],o[1][5],c('nu'),i)) if o and o[1] and o[1][0][2] else (0,c('wr',i)) for i,o in enumerate(N)])
    def s_read(s,f,own):
        tb={P[0].ent[j]:(q,j) for q,P in s.P.items() for j in (1,2) if P[5][j]}
        for q,P in s.P.items():
            wv=P[2][0] and q!=own and P[0].ent[1][1] is f.ent[1][1] and on('f.chg') and unX(s.x('pad',P[4],f.a),f.y)
            if wv and mkcm(P[2][0],f.a,0,wv-f.fee) is f.cm[0] and wv>=f.fee: yield 0,q,0,wv-f.fee,None
        for j in (1,2):
            q,i=tb.get(f.ent[j],(None,0)); P=s.P.get(q)
            if P and q!=own and P[2][i] and on('f.copy') and mkcm(P[2][i],f.a,j,P[3][i]) is f.cm[j]: yield j,q,i,P[3][i],None
            for u,d in s.sh.items():
                z=(not P or (P[5][i] not in (1,u) and f.cm[j] is not P[0].cm[i])) and (own is None or on('f.zpair')) and dec(s.x('dk',u),f.ent[j])
                if z and z[0]>=0 and mkcm(H('ow',z[1],s.s_pair(d)[0]),f.a,j,z[0]) is f.cm[j]: yield j,None,(u[1],s.back.get(z[1],z[1])),z[0],z[2]
    def Post(s,p,b):
        n=V(p,b)
        if not n: return None
        sp,cr,pl=s.ts.get(id(p),({},[],())); sp=dict(sp); cr=list(cr); pl=set(pl); s.ka=[]
        for i,f in enumerate(b):
            q=s.rel.get(stx(p,f)); s.ka.append(q is not None); c=[]
            if q is None: q=([k for k,P in s.P.items() if P[6] and (mm(P[0]) is mm(f) if on('f.m') else P[0].a is f.a) and f.fee<=9]+[None])[0]
            if q is not None:
                P=s.pl[q]; ins=[k for k in P['sl'] if k is not None]
                if q in pl or any(k in sp for k in ins): raise Halt('refused')
                pl.add(q); sp.update(dict.fromkeys(ins)); c=[(j,q,j,o[1]-(0 if j else f.fee),None) for j,o in enumerate(P['o']) if o and isinstance(o[0][0],int)]
            for j,k,z,v,tx in sorted(c+list(s.s_read(f,q)),key=lambda x:x[0]):
                if k is not None:
                    o=s.pl[k]['o'][z]
                    if not o: continue
                    z,tx=(o[0],('r',k,z)),o[2]; w.cnt['copy' if k!=q and j else 'chg copy' if k!=q else 'own']+=1
                if f.cm[j] not in s.nid: s.nid[f.cm[j]]=len(s.nt); s.nt.append(z+(v,f.a,j,f.cm[j],isinstance(z[1],Tm) or s.pl[z[1][1]]['ro'][z[1][2]]))
                cr.append(((n.t,i,j),s.nid[f.cm[j]],tx))
        s.ts[id(n)]=(sp,cr,pl); return n
    def Show(s,k,u): d=s.ad(u); return s.s_pair(d) if k==0 else s.x('dk',d[0]) if k==1 else (s.s_ak(d),s.x('nk',d[0]))
    def Tell(s,i): o=s.note(i); return s.s_pair(o[0])[0],o[2],o[1]
    def List(s,i,f): return name(s.nm(i,f)[0])
    def Luck(s,k,u,a): return s.x('pad',('u',u),a,free=True) if k else s.s_pair(s.ad(u,False),True)
