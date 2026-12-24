# Toy of the ranked compiler with ideal tools: injective naming table as hash, pad cipher as cells, table as batch argument.
# Wires carry words (W bytes); Acc and Sec are fan-in-2 trees of 'cat' gates plus one out gate that un-names its input.
# Usage: L=3 [DEEP=1] python3 compiler.py FLAG LOCAL_TRIALS GRAPH_STEPS FULL_CHECK_SHARE SEED
# The values of FLAG are listed in compiler_table.py. DEEP=1 favors inputs with many nested layers.
import hashlib, random, sys, os
L=int(os.environ.get('L',3)); R=2; W=256; KAP=4; CC=4; SK=4
FL=set()   # control flags
sys.setrecursionlimit(10000)
names={}; inv={}
def name(b,keep=False):
    key=hashlib.sha256(b).digest(); v=names.get(key)
    if v is None: v=(len(names)+1).to_bytes(KAP,'big'); names[key]=v
    if keep: inv[v]=b
    return v
def H(x): return name(b'H'+x.rstrip(b'\0'))          # zero padding, one H for leaves and nodes
def wd(b): assert len(b)<=W; return b.ljust(W,b'\0')
ZW=wd(b''); ONE=wd(b'\1'); TN=wd(b''); TR=wd(b'\1')
def rb(n): return random.randbytes(n)
# ---- sizes (fixed point in del)
for DEL in range(4,12):
    T=1<<DEL; PA=DEL*KAP; CT={L+1:1}; LL={}
    for i in range(L,0,-1): LL[i]=W+PA+CT[i+1]; CT[i]=LL[i]+CC
    NU=2+8+PA+6*(PA+CT[1]); NW=-(-NU//W)
    if 2+(3+NW)+(NW+4)+1+4+3<=T: break
U0=[0,1]; TY=2; NUP=list(range(3,3+NW)); KP=3+NW; YP=4+NW
Wir={}
def ent(kind,u,v,flag=0): return bytes([kind,flag])+u.to_bytes(2,'big')+v.to_bytes(2,'big')+b'\0\1'
def pe(e): return e[0],int.from_bytes(e[2:4],'big')%T,int.from_bytes(e[4:6],'big')%T,e[1]
FREE,CAT,ACC,SEC,DG,KK,YY=range(7)
Wir[0]=ent(FREE,0,0); Wir[1]=ent(DG,1,1)
for p in [TY]+NUP: Wir[p]=ent(FREE,p,p)
Wir[KP]=ent(KK,KP,KP); Wir[YP]=ent(YY,YP,YP)
SIN=[0,1,TY]+NUP+[KP,YP]; nx=YP+1; cur=SIN[0]
for p in SIN[1:]: Wir[nx]=ent(CAT,cur,p); cur=nx; nx+=1
SO=nx; Wir[SO]=ent(SEC,cur,cur,1); U2=list(range(2,SO+1)); PI=SO+1
Wir[PI]=ent(FREE,PI,PI); Wir[PI+1]=ent(CAT,0,1); Wir[PI+2]=ent(CAT,PI+1,PI); AO=PI+3; Wir[AO]=ent(ACC,PI+2,PI+2,1)
for p in range(AO+1,T): Wir[p]=ent(FREE,p,p)
U1=list(range(PI,T)); sU0,sU1,sU2=set(U0),set(U1),set(U2)
def tree(arr):
    lv=[[H(x) for x in arr]]
    while len(lv[-1])>1: a=lv[-1]; lv.append([H(a[j]+a[j+1]) for j in range(0,len(a),2)])
    return lv[-1][0],[b''.join(lv[h][(p>>h)^1] for h in range(DEL)) for p in range(T)]
def opens(root,p,pa,leaf):
    x=H(leaf)
    for h in range(DEL):
        s=pa[h*KAP:(h+1)*KAP]; x=H(s+x) if (p>>h)&1 else H(x+s)
    return x==root
DGS,DGP=tree([Wir[p] for p in range(T)])
def xor(a,b): return (int.from_bytes(a,'big')^int.from_bytes(b,'big')).to_bytes(len(a),'big')
def pad(k,n,l): return hashlib.shake_128(k+n).digest(l)
def cut(d,n): return d[:n].ljust(n,b'\0')
def Dec(S,i,d):
    d=cut(d,CT[i]); x=xor(d[CC:],pad(S,d[:CC],LL[i])); return (x[:W],x[W:W+PA],x[W+PA:])
def Enc(S,i,cell,n): x=b''.join(cell); assert len(x)==LL[i]; return n+xor(x,pad(S,n,LL[i]))
# ---- keys, ranked system (secret heights: ht = t xor mask)
random.seed(0)
TD=bytes([0xb5,5]); S={i:rb(SK) for i in range(1,L+1)}; CH={i:rb(SK) for i in range(1,L+1)}; REAL=True
KALL=wd(TD+b''.join(S[i] for i in range(1,L+1)))
def kcut(k,i): return wd(k[:2+SK*(i-1)])
def kS(k,i): return k[2+SK*(i-1):2+SK*i]
def rk(t): return L+1 if t==0 else (t&-t).bit_length()
def mi(t): return t&(t-1)
def sub(s,t): return s&~t==0
def adm(s,t):
    if 'eq' in FL: return sub(s>>rk(t)<<rk(t),mi(t))
    return sub(s>>(rk(t)-1)<<(rk(t)-1),mi(t))
def ht(k,y): return (y[0]^k[1])&((1<<L)-1)
def gb(k,y): return bin(y[1]&k[0]).count('1')&1
def Bad(k,y): return ht(k,y)>=1 and gb(k,y)
def mky(t,g): return bytes([t^TD[1],g])
def Jf(k,m,ys):
    for j in range(min(m,R)):
        if gb(k,ys[j]): return j+1
    return 0
def Link(m,y,ys):   # public circuit that enforces descent of heights; it holds at height 0
    if 'noD' in FL: return True
    return ht(TD,y)==0 or all(ht(TD,ys[j])>=1 and adm(ht(TD,ys[j]),ht(TD,y)) for j in range(m))
def mkhd(b,m,y,ys,hs): return wd(bytes([b,m])+y+b''.join(ys)+b''.join(hs[i] for i in range(1,L+2)))
def ph(hd):
    o=4+2*R; return hd[0]&1,hd[1],hd[2:4],[hd[4+2*j:6+2*j] for j in range(R)],{i:hd[o+KAP*(i-1):o+KAP*i] for i in range(1,L+2)}
def th(k,hd): return ht(k,hd[2:4]) if hd[0]&1 else 0
def BadS(k,hd):
    b,m,y,ys,_=ph(hd)
    return Bad(k,y) if b else (gb(k,y) and m<=R and Jf(k,m,ys)==0)
def ophd(k,hd,p,pa,d): i=rk(th(k,hd)); return opens(ph(hd)[4][i],p,pa,cut(d,CT[i]))
VT={}; CMP=set()
def vkey(dg,hd,pi): b,m,y,ys,hs=ph(hd); return (dg,y,tuple(hs[i] for i in range(1,L+1)),pi)
def ckey(hd,pi): b,m,y,ys,hs=ph(hd); return (m,y[1],tuple(ys[j][1] for j in range(min(m,R))),hs[L+1],pi)
def Acc(dg,hd,pi):
    b,m,y,ys,hs=ph(hd)
    if b: return vkey(dg,hd,pi) in VT
    return (m==1 and ys[0][1]==y[1]) or ckey(hd,pi) in CMP
def cat(a,b): return wd(name(b'C'+a+b,True))
def unc(a,n):
    out=[]
    for _ in range(n-1):
        x=inv.get(a[:KAP])
        if x is None or a[KAP:]!=ZW[KAP:]: return None
        out.append(x[1+W:]); a=x[1:1+W]
    return [a]+out[::-1]
def gate(kind,a,b):
    if kind==CAT: return cat(a,b)
    if kind==ACC: x=unc(a,3); return ONE if x and Acc(x[1][:KAP],x[0],x[2]) else ZW
    x=unc(a,len(SIN))
    return ONE if x and Sec(x[-2],x[1][:KAP],x[-1][:2],x[0],x[2],b''.join(x[3:-2])[:NU]) else ZW
def wirerule(k,dg,y,g,e,a):
    kind,u,v,fl=pe(e)
    if fl and a(g)!=ONE: return False
    if kind==FREE: return True
    if kind==DG: return a(g)==wd(dg)
    if kind==KK: return a(g)==k
    if kind==YY: return a(g)==wd(y)
    return a(g)==gate(kind,a(u),a(v))
def isN(a): return not a[0]&1
def Nl(g,e): _,u,v,_=pe(e); return [g,u,v,TY]+U0
def Con(k,dg,y,g,e,X):
    if not wirerule(k,dg,y,g,e,lambda p:X(p)[0]): return False
    if 'noII' in FL or not isN(X(TY)[0]): return True
    return all(ophd(k,X(0)[0],p,X(p)[1],X(p)[2]) for p in Nl(g,e)[:3])
def mknu(g,e,pa,Y): return g.to_bytes(2,'big')+e+pa+b''.join(Y(p)[1]+cut(Y(p)[2],CT[1]) for p in Nl(g,e))
def Viol(k,dg,hd,nu):
    i=rk(th(k,hd)); g=int.from_bytes(nu[:2],'big'); e=nu[2:10]
    if i>L or g>=T or not opens(dg,g,nu[10:10+PA],e): return False
    o=10+PA; X={}
    for p in Nl(g,e):
        pa,d=nu[o:o+PA],nu[o+PA:o+PA+CT[1]]; o+=PA+CT[1]
        if not ophd(k,hd,p,pa,d): return False
        X[p]=Dec(kS(k,i),i,d)
    return not Con(kcut(k,i),dg,hd[2:4],g,e,X.__getitem__)
def Sec(k,dg,y,hd,ty,nu):
    if not BadS(k,hd): return False
    if isN(ty): return 'noH' in FL or sub(th(k,hd),mi(ht(k,y)))
    return ('noR' in FL or rk(th(k,hd))<rk(ht(k,y))) and Viol(k,dg,hd,nu)
def secrun(k,y,a0,a1,ty,nu):
    a={0:a0,1:a1,TY:ty,KP:k,YP:wd(y)}; x=nu.ljust(NW*W,b'\0')
    for j,p in enumerate(NUP): a[p]=x[j*W:(j+1)*W]
    for p in range(YP+1,SO+1): kind,u,v,_=pe(Wir[p]); a[p]=gate(kind,a[u],a[v])
    return a
def accrun(dg,hd,pi):
    a={p:ZW for p in range(T)}; a[0]=hd; a[1]=wd(dg); a[PI]=pi
    for p in (PI+1,PI+2,AO): kind,u,v,_=pe(Wir[p]); a[p]=gate(kind,a[u],a[v])
    return a
# ---- public data and slot circuits; View raises if a circuit reads outside its declared positions
class Pub:
    def __init__(s,dg,hds,Wb,D): s.dg,s.hds,s.Wb,s.D=dg,hds,Wb,D; s.c={}; s.yc={}; s.fc={}; s.oc={}
    def w(s,j,p): return s.hds[j] if p==0 else wd(s.dg) if p==1 else ZW if p in sU2 else s.Wb[j][p]
    def dig(s,ps):
        h=hashlib.sha256(s.dg+b''.join(s.hds))
        for p in sorted(ps):
            if p not in s.c:
                s.c[p]=hashlib.sha256(p.to_bytes(2,'big')+b''.join(s.w(j,p)+b''.join(b''.join(s.D[j][r][p]) for r in sorted(s.D[j])) for j in range(len(s.hds)))).digest()
            h.update(s.c[p])
        return h.digest()
class View:
    def __init__(s,i,pub,ok): s.i,s.pub,s.ok=i,pub,ok; s.k=kcut(KALL,i); b,m,y,ys,_=ph(pub.hds[0]); s.y=y; s.J=Jf(s.k,m,ys)
    def Y(s,st,p):
        assert p in s.ok,('read outside',p)
        c=s.pub.yc.get((s.i,st,p))
        if c is None:
            if st==0:
                r=rk(th(s.k,s.pub.hds[s.J])); a=s.pub.D[s.J].get(r)
                c=(s.pub.w(s.J,p),)+(a[p] if a else (bytes(PA),b''))
            else: r=s.r(st-1); assert r<s.i; c=Dec(kS(s.k,r),r,s.Y(st-1,p)[2])
            s.pub.yc[(s.i,st,p)]=c
        return c
    def hd(s,st): return s.Y(st,0)[0]
    def r(s,st): return rk(th(s.k,s.hd(st)))
    def live(s,st): return all(s.r(x)<s.i for x in range(st+1))
def lenc(i,lev,val,n): return n+(xor(val,pad(CH[i]+bytes([lev]),n,len(val))) if REAL else pad(b'u',n,len(val)))
def ldec(i,lev,c): x=xor(c[CC:],pad(CH[i]+bytes([lev]),c[:CC],len(c)-CC)); return [x[s*NU:(s+1)*NU] for s in range(i)]
def Lf(i,g,e,pub,dgp):
    Q=set(Nl(g,e))|sU2; V=View(i,pub,Q); out=[]
    for st in range(i):
        nu=bytes(NU)
        if REAL and V.live(st):
            kk=kcut(V.k,V.r(st)); yy=V.hd(st)[2:4]; X=lambda p:V.Y(st+1,p); bad=None
            if not Con(kk,pub.dg,yy,g,e,X): bad=(g,e)
            else:
                if (i,st) not in pub.fc: pub.fc[(i,st)]=next((q for q in (U0 if 'noU2' in FL else U2 if 'noU0' in FL else U0+U2) if not Con(kk,pub.dg,yy,q,Wir[q],X)),None)
                q=pub.fc[(i,st)]
                if q is not None: bad=(q,Wir[q])
            if bad: nu=mknu(bad[0],bad[1],dgp[bad[0]],lambda p:V.Y(st,p))
        out.append(nu)
    return lenc(i,0,b''.join(out),name(b'L'+bytes([i])+g.to_bytes(2,'big')+e+pub.dig(Q)))
def Jn(i,lev,pub,a,b):
    V=View(i,pub,sU0); out=bytes(NU*i)
    if REAL:
        x,z=ldec(i,lev,a),ldec(i,lev,b)
        out=b''.join(x[st] if 'left' in FL or (st==0 or V.live(st-1)) and Viol(V.k,pub.dg,V.hd(st),x[st]) else z[st] for st in range(i))
    return lenc(i,lev+1,out,name(b'J'+bytes([i,lev])+a+b+pub.dig(sU0)))
def Out(i,p,pub,lam,xi):
    ok=sU0|sU2|{p}; n=name(b'O'+bytes([i])+p.to_bytes(2,'big')+lam+xi+pub.dig(ok))
    if not REAL: return n+pad(b'v',n,LL[i])
    V=View(i,pub,ok)
    if (i,lam) not in pub.oc:
        nus=ldec(i,DEL,lam); case=None
        for st in range(i):
            if V.r(st)>=i: case=('NEST',st,TN,bytes(NU)); break
            if Viol(V.k,pub.dg,V.hd(st),nus[st]): case=('REC',st,TR,nus[st]); break
            if not isN(V.Y(st+1,TY)[0]): case=('CARRY',st+1,TR,b''.join(V.Y(st+1,q)[0] for q in NUP)[:NU]); break
        pub.oc[(i,lam)]=case and case+(secrun(V.k,V.y,V.Y(case[1],0)[0],V.Y(case[1],1)[0],case[2],case[3]),)
    case=pub.oc[(i,lam)]
    if not case: return Enc(S[i],i,(ZW,bytes(PA),bytes(CT[i+1])),n)
    a,pa,d=V.Y(case[1],p)
    return Enc(S[i],i,(case[4][p] if p in sU2 else a,pa,cut(d,CT[i+1])),n)
def fold(i,g,e,pub,dgp,sib):
    x=Lf(i,g,e,pub,dgp)
    for h in range(DEL): x=Jn(i,h,pub,sib[h],x) if (g>>h)&1 else Jn(i,h,pub,x,sib[h])
    return x
SU={}   # SU[(j,g)]: datum sent in operand slot u of instance g; the output cells read the place once, from slot v
def slotrule(pub,j,g,e):
    kind,u,v,fl=pe(e); su=SU.get((j,g),pub.w(j,u))
    if 'noEq' not in FL and su!=pub.w(j,u): return False          # equal places carry equal data
    if fl and pub.w(j,g)!=ONE: return False
    return kind==FREE or pub.w(j,g)==gate(kind,su,pub.w(j,v))
def pre(y,g,e,pub,dgp):   # format, link, path and wire-rule tests of the index circuit
    b,m,y0,ys,h0=ph(pub.hds[0])
    if b or y0!=y or m>R or len(pub.hds)!=m+1 or not Link(m,y,ys): return False
    if any(ph(pub.hds[j])[0]!=1 or ph(pub.hds[j])[2]!=ys[j-1] for j in range(1,m+1)): return False
    if not opens(pub.dg,g,dgp[g],e) or not all(opens(pub.dg,q,dgp[q],Wir[q]) for q in U0+U2): return False
    for j in range(m+1):
        hs=ph(pub.hds[j])[4]
        for r in ([L+1] if j==0 else range(1,L+1)):
            for p in set(Nl(g,e))|sU2:
                pa,d=pub.D[j][r][p]
                if len(d)!=CT[r] or not opens(hs[r],p,pa,d): return False
        if g in sU1 and not slotrule(pub,j,g,e): return False
    return True
def restrict(pub,g,e):
    Q=set(Nl(g,e))|sU2
    return Pub(pub.dg,pub.hds,[{p:w[p] for p in Nl(g,e)[:3] if p in sU1} for w in pub.Wb],[{r:{p:a[p] for p in Q} for r,a in d.items()} for d in pub.D])
def inst(y,hs,g,e,pub,dgp,sib,xi,hp):
    if not pre(y,g,e,pub,dgp): return False
    for i in range(1,L+1):
        lam=fold(i,g,e,pub,dgp,sib[i])
        if not all(opens(hs[i],p,hp[i][p],Out(i,p,pub,lam,xi[i][p])) for p in set(Nl(g,e))): return False
    return True
class Obj:
    def __init__(s,b,m,y,ys,D,pi):
        s.D={}; hs={i:bytes(KAP) for i in range(1,L+2)}
        for r,a in D.items(): hs[r],pa=tree(a); s.D[r]={p:(pa[p],a[p]) for p in range(T)}
        s.hd=mkhd(b,m,y,ys,hs); s.pi=pi; s.y=y; s.hs=hs
Z2=[bytes(2)]*R
def stepobj(y,ys,ident=False):
    o=Obj(0,len(ys),y,(ys+Z2)[:R],{L+1:[bytes(1) if ident else rb(1) for _ in range(T)]},wd(rb(8)))
    if not ident: CMP.add(ckey(o.hd,o.pi))
    return o
CNT={}
def inc(k,n=1): CNT[k]=CNT.get(k,0)+n
def Step(so,ch,check):
    os_=[so]+ch; pub=Pub(DGS,[o.hd for o in os_],[accrun(DGS,o.hd,o.pi) for o in os_],[o.D for o in os_])
    D={}; lv={}; xi={i:{p:rb(2) for p in range(T)} for i in range(1,L+1)}
    for i in range(1,L+1):
        l=[[Lf(i,g,Wir[g],pub,DGP) for g in range(T)]]
        for h in range(DEL): a=l[-1]; l.append([Jn(i,h,pub,a[j],a[j+1]) for j in range(0,len(a),2)])
        lv[i]=l; D[i]=[Out(i,p,pub,l[-1][0],xi[i][p]) for p in range(T)]
    o=Obj(1,0,so.y,Z2,D,wd(rb(8)))
    for g in check:
        ok=inst(so.y,o.hs,g,Wir[g],restrict(pub,g,Wir[g]),DGP,{i:[lv[i][h][(g>>h)^1] for h in range(DEL)] for i in lv},xi,{i:{p:o.D[i][p][0] for p in range(T)} for i in lv})
        inc('cmp_inst'); inc('cmp_fail',0 if ok else 1)
    if REAL and Bad(TD,so.y): c=pub.oc[(rk(ht(TD,so.y)),lv[rk(ht(TD,so.y))][-1][0])]; inc('step_'+(c[0]+str(c[1]) if c else 'none'))
    VT[vkey(DGS,o.hd,o.pi)]='honest'; return o
def Ext(o):
    hd,pi=o.hd,o.pi; pairs=o.D[rk(th(KALL,hd))]
    for _ in range(L+1):
        i=rk(th(KALL,hd)); X={p:Dec(S[i],i,pairs[p][1]) for p in range(T)}
        for g in range(T):
            if not Con(kcut(KALL,i),DGS,hd[2:4],g,Wir[g],X.__getitem__):
                return ('brk',hd,pi,mknu(g,Wir[g],DGP[g],lambda p:(None,)+pairs[p]))
        hd,pi=X[0][0],X[PI][0]
        if not isN(X[TY][0]): return ('brk',hd,pi,b''.join(X[q][0] for q in NUP)[:NU])
        pairs={p:X[p][1:] for p in range(T)}
        if not hd[0]&1: return ('flt',hd,pi,[cut(pairs[p][1],1) for p in range(T)])
    return ('loop',)
def extok(r):
    if r[0]=='flt': return Acc(DGS,r[1],r[2]) and BadS(KALL,r[1]) and tree(r[3])[0]==ph(r[1])[4][L+1] and ckey(r[1],r[2]) in CMP
    return r[0]=='brk' and r[1][0]&1 and VT.get(vkey(DGS,r[1],r[2]))=='hostile' and Bad(TD,r[1][2:4]) and Viol(KALL,DGS,r[1],r[3])
# ---- hostile objects: nested claims, forged, mutated, entered in the table
def gam(bad):
    while True:
        g=random.randrange(256)
        if gb(TD,bytes([0,g]))==bad: return g
def findnu(o):
    r=Ext(o); return r if r[0]=='brk' else None
def hostile(t,g,foc,depth=0,mut=.25):
    y=mky(t,g); D={i:[rb(CT[i]) for _ in range(T)] for i in range(1,L+1)}; i=rk(t); md=random.random()
    if i<=L and md>.08:
        ty,nu=TN,bytes(NU); x=random.random()
        if i>1 and random.random()<.35: x=.7
        if x<.55 and depth<L:
            t2=mi(t) if random.random()<.7 else random.randrange(1<<L)
            if random.random()<.3: t2&=random.randrange(1<<L)
            inn=hostile(t2,gam(random.random()<.9),foc,depth+1) if t2 or random.random()<.1 else None
        elif x<.8 and depth<L:
            t2=random.choice([s for s in range(1,1<<L) if rk(s)<i] or [t]) if random.random()<.8 else random.randrange(1,1<<L)
            for _ in range(3):
                inn=hostile(t2,gam(1),foc,L if random.random()<.7 else depth+1,.9); ty=TR; r=findnu(inn)
                if r and r[1]==inn.hd: break
            nu=r[3] if r and r[1]==inn.hd and random.random()<.9 else rb(NU)
        else: inn=None
        if depth<L and random.random()<.12:   # false record: an opening of a clean object of any rank
            inn=hostile(random.randrange(1,1<<L),gam(1),foc,L,0); ty=TR; q=random.randrange(T); sl=inn.D[rk(th(KALL,inn.hd))]
            nu=mknu(q,Wir[q],DGP[q],lambda p:(None,)+sl[p])
        if inn is None:
            m=random.randrange(R+1); inn=stepobj(mky(random.randrange(1<<L),gam(random.random()<.9)),[mky(1,gam(random.random()<.1)) for _ in range(m)])
            if random.random()<.1: CMP.discard(ckey(inn.hd,inn.pi))
        if inn.hd[0]&1 and random.random()<.2: inn.hd=inn.hd[:1]+rb(1)+inn.hd[2:4]+rb(2*R)+inn.hd[4+2*R:]
        dg=DGS if random.random()<.88 else rb(KAP)   # wrong dg used consistently
        a=accrun(dg,inn.hd,inn.pi); a.update(secrun(kcut(KALL,i if random.random()<.95 else L+1),y,inn.hd,wd(dg),ty,nu))
        if random.random()<.5: a[SO]=ONE; a[AO]=ONE
        src=inn.D.get(rk(th(KALL,inn.hd))) or {p:(rb(PA),rb(1)) for p in range(T)}
        X={p:[a[p],src[p][0],cut(src[p][1],CT[i+1])] for p in range(T)}
        if random.random()<.15:
            n=CT.get(rk(th(KALL,inn.hd)))
            for p in range(T): X[p][2]=cut(X[p][2][:n]+rb(CT[1]),CT[i+1])    # junk beyond the cut
        if random.random()<mut:
            p=random.choice(foc) if random.random()<.6 else random.randrange(T); f=random.randrange(3); X[p][f]=rb(len(X[p][f]))
        D[i]=[Enc(S[i],i,X[p],rb(CC)) for p in range(T)]
    o=Obj(1,0,y,Z2,D,wd(rb(8)))
    if depth==0 or random.random()<.92: VT[vkey(DGS,o.hd,o.pi)]='hostile'
    return o
def pickt(t):
    c=[s for s in range(1,1<<L) if 'noD' in FL or adm(s,t)]; return (t-1 if t>1 and os.environ.get('DEEP') and random.random()<.6 else random.choice(c)) if c else None
def local_trials(n):
    pool=[]
    for _ in range(n):
        t=random.choice([1<<(L-1)]*9+list(range(1,1<<L))); y=mky(t,gam(1)); i=rk(t)
        g=random.choice([SO,SO,SO,AO,PI+1,PI+2,0,1,TY,KP,YP,random.choice(U2),random.choice(U1),random.randrange(T)]); e=Wir[g]
        foc=Nl(g,e)+[SO,KP,YP,random.choice(U2)]; m=random.choice([0,1,1,1,2,2]) if pickt(t) else 0
        ch=[hostile(pickt(t),gam(random.random()<(.95 if os.environ.get('DEEP') else .75)),foc,0,.1 if os.environ.get('DEEP') else .25) for _ in range(m)]
        so=stepobj(y,[c.y for c in ch]); os_=[so]+ch; Wb=[]
        for o in os_:   # only rule g is met; elsewhere junk; the run may be another object's
            w={p:rb(W) for p in range(T)}; kind,u,v,_=pe(e)
            if g in sU1:
                if kind==ACC: q=random.choice(os_); rr=accrun(DGS,q.hd,q.pi); w[u]=rr[u]; w[g]=ONE
                elif kind==CAT: f=lambda p:o.hd if p==0 else wd(DGS) if p==1 else w[p]; w[g]=cat(f(u),f(v))
            Wb.append(w)
        if random.random()<.3 and g!=AO: CMP.discard(ckey(so.hd,so.pi))
        pub=restrict(Pub(DGS,[o.hd for o in os_],Wb,[o.D for o in os_]),g,e)
        assert pre(y,g,e,pub,DGP)
        for c in ch:
            if Bad(TD,c.y) and random.random()<.5:
                r=findnu(c)
                if r: pool.append(r[3])
        def sb(h):
            x=random.random()
            if x<.3: return rb(CC+NU*i)
            return lenc(i,h,b''.join(random.choice(pool[-4:]) if pool and x>.8 else bytes(NU) for _ in range(i)),rb(CC))
        lam=fold(i,g,e,pub,DGP,[sb(h) for h in range(DEL)])
        X={p:Dec(S[i],i,Out(i,p,pub,lam,rb(2))) for p in set(Nl(g,e))}
        c=pub.oc[(i,lam)]; inc('L_'+(c[0]+str(c[1]) if c else 'none')); inc('L_n'); inc('L_fail',0 if Con(kcut(KALL,i),DGS,y,g,e,X.__getitem__) else 1)
def lift(o,s2,ck):
    s=ht(TD,o.y)
    while s!=s2:
        b=(s^s2).bit_length()-1; n=s2>>b<<b; y=mky(n,o.y[1]); assert Link(1,y,[o.y]); o=Step(stepobj(y,[o.y],True),[o],ck()); s=n; test(o)
    return o
def test(o):
    if REAL and Bad(TD,o.y): r=Ext(o); inc('ext_n'); inc('ext_'+r[0]); inc('ext_fail',0 if extok(r) else 1)
def dag(n,full):
    ck=lambda:(range(T) if random.random()<full else random.sample(range(T),2)+[SO,AO]); pool=[]
    for _ in range(n):
        x=random.random(); low=[o for o in pool[-8:] if ht(TD,o.y)<(1<<L)-1]
        if x<.25: o=hostile(random.randrange(1,1<<L),gam(random.random()<.8),[SO,AO,0,TY,PI,KP])
        elif x<.4 or not low: o=Step(stepobj(mky(random.choice([1,1,2,3]),gam(random.random()<.5)),[]),[],ck())
        else:
            ch=[random.choice(low) for _ in range(random.randint(1,R))]; t=1+max(ht(TD,c.y) for c in ch)
            if FL&{'noD','eq'}:
                t=random.choice([s for s in range(1,1<<L) if Link(len(ch),mky(s,0),[c.y for c in ch])] or [0])
                if not t: continue
            elif random.random()<.5 or not Link(len(ch),mky(t,0),[c.y for c in ch]): ch=[lift(c,t-1,ck) for c in ch]
            y=mky(t,gam(random.random()<.7)); assert Link(len(ch),y,[c.y for c in ch]); o=Step(stepobj(y,[c.y for c in ch]),ch,ck())
        test(o); pool.append(o)
if __name__=='__main__':
    if len(sys.argv)!=6 or sys.argv[1] not in 'none unif noU0 noU2 noII noH noR noD noEq eq left'.split():
        sys.exit('usage: L=3 [DEEP=1] python3 compiler.py FLAG LOCAL_TRIALS GRAPH_STEPS FULL_CHECK_SHARE SEED')
    fl,nl,nd,full,seed=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5])
    random.seed(seed)
    if fl=='unif': REAL=False
    elif fl!='none': FL.add(fl)
    local_trials(nl); dag(nd,full)
    print('L',L,'T',T,'CT1',CT[1],'NW',NW,fl,dict(sorted(CNT.items())))
