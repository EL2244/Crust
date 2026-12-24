# Events (charged at each fresh call) and the extractor (reads the log only).
# Events: B1 digest meets an older digest or name, B2 bad challenge, B3 guessed pair, B4 below.
# The simulation trapdoor lets a prover who knows a preimage of a public constant claim any root. Hitting that constant is event B4.
from provers import *
def lag(xs):
    n=len(xs); g=A([1])
    for x in xs: g=(np.concatenate([[0],g])-np.concatenate([g,[0]])*x)%P
    X=A(xs); L=A([0]*(n*n)).reshape(n,n); q=A([1]*n); ev=A([0]*n)
    for j in range(n-1,-1,-1): L[:,j]=q; ev=(ev*X+q)%P; q=(q*X+g[j])%P
    return L*A([inv(int(e)) for e in ev]).reshape(n,1)%P,g
L0=lag(range(1,K+1))[0]; LN,GN=lag(range(1,N+1)); RC=A([random.Random(9+i).randrange(P) for i in range(1<<M1)])
def trim(a):
    n=len(a)
    while n and a[n-1]==0: n-=1
    return a[:n]
def pdiv(a,b):
    a=a.copy(); q=A([0]*max(len(a)-len(b)+1,1)); iv=inv(int(b[-1]))
    for j in range(len(a)-len(b),-1,-1): q[j]=a[j+len(b)-1]*iv%P; a[j:j+len(b)]=(a[j:j+len(b)]-b*q[j])%P
    return q,trim(a)
def decode(U):
    "rows within E columns of U, or None"
    near=lambda r:r if ((enc(r)-U)%P!=0).any(axis=0).sum()<=E else None
    r=near(U[:,:K].dot(L0)%P)
    if r is not None: return r
    w=RC[:len(U)].dot(U)%P; a,b,u,v=GN,trim(w.dot(LN)%P),A([0]),A([1])
    while len(b)>(N+K)//2:
        q,r=pdiv(a,b); t=np.convolve(q,v); t[:len(u)]-=u; a,b,u,v=b,r,v,-t%P
    f,r=pdiv(b,trim(v)); f=trim(f)
    if len(r) or len(f)>K: return None
    g=[x for x,e in enumerate((f.dot(VM[:len(f)])-w)%P if len(f) else w) if e==0][:K]
    return near(U[:,g].dot(lag([x+1 for x in g])[0])%P)
LEN=lambda n:2+(4 if n==1 else 1 if n==2 else K+1 if n==QS else 2)
class Mon:
    def __init__(s,G,off=()): s.G=G;s.O=G.O;s.dig={};s.bar={};s.ev=[];s.st={};s.pend={};s.off=off;s.charge=0;s.dc={};s.O.mon=s
    def cls(s,z):
        t,n,w=z
        if t=='step': return (t,w[0],n) if w[0] in s.G.K and len(w)==LEN(n) else None
        if t in('tree','root'): return (t,w[0],n) if w[0] in s.G.K else None
        if t=='fold': return (t,w[0],n) if w[0] in s.G.KF else None
        return t if t in('hdr','rec','fp','fc','app') else None
    def get(s,c,d): return s.dig.get(c,{}).get(d)
    def b(s,c,*v): s.bar.setdefault(c,set()).update(v)
    def table(s,kk,root):
        U=A([0]*(N<<M1)).reshape(1<<M1,N); z=s.get(('root',kk,0),root); lv=list(z[2][1:]) if z else []
        for i in range(DD-1,0,-1): lv=[u for d in lv for e in [s.get(('tree',kk,i),d)] for u in (e[2][1:] if e else (None,None))]
        for x,d in enumerate(lv):
            e=s.get(('tree',kk,0),d)
            if e and e[2][-1]==x: U[:,x]=e[2][1:-1]
        k=tuple(U.flat)
        if k not in s.dc: r=decode(U); s.dc[k]=None if r is None else r.T.reshape(NW)
        return U,s.dc[k]
    def chain(s,z):
        c=[z]
        while c[-1] and c[-1][1]>1: c.append(s.get(('step',z[2][0],c[-1][1]-1),c[-1][2][1]))
        w=c[-1] and c[-1][2]; return c[::-1] if w and w[1]==s.G.reg and w[4]==s.G.K[w[0]] and 0<=w[3]<len(s.G.c) else None
    def record(s,w):
        e=s.get('rec',w[5]); return list(e[2][1:]) if e and e[2][0]==w[3] and len(e[2])==1+s.G.c[w[3]]['nR'] else False
    def __call__(s,z,y):
        G=s.G;t,n,w=z;c=s.cls(z)
        if y in s.pend.pop(z,()): s.ev.append('B3')
        if t=='td' and y==G.tau: s.ev.append('B4')
        if c is None: return
        D,B=s.dig.setdefault(c,{}),s.bar.setdefault(c,set()); s.charge+=(len(D)+len(B))/2**s.O.nb(t,n)
        if y[0] in D or y[0] in B: s.ev.append('B1:'+t)
        D.setdefault(y[0],z)
        if t=='tree' and n: s.b((t,w[0],n-1),*w[1:])
        if t=='step': s.step(z,y)
        if t=='step' and n==LAST:      # B3 at the last step: one candidate, the table read once its value is drawn
            ch=s.chain(z)
            if ch and s.record(ch[0][2]) is not False:
                i=ch[0][2][3]; W=s.table(w[0],ch[1][2][2])[1]
                for p,a in ([] if W is None else G.pairs(i,list(mv(G.c[i]['m'][3],W)))):
                    if p!=z and p not in s.O.D: s.pend.setdefault(p,set()).add(a); break
        if t=='fold': s.fold(z,y)
    def step(s,z,y):
        G=s.G;_,n,w=z;kk=w[0];x=y[1];h=w[2:]
        if n==1:
            s.b('hdr',w[2]); s.b('rec',w[5]); R=s.chain(z) and s.record(w); s.st[z]=None if R is False or not s.chain(z) else dict(i=w[3],x=w[2:5],R=R); return
        s.b(('step',kk,n-1),w[1])
        if n==2:
            s.b(('root',kk,0),w[2]); r=s.get(('root',kk,0),w[2])
            if r: s.b(('tree',kk,DD-1),*r[2][1:])
        p=s.st.get(s.get(('step',kk,n-1),w[1]))
        if p is None or p.get('m') in('ok','dead'): s.st[z]=p; return
        q=s.st[z]=dict(p); was=True
        if n==2:
            q['U'],W=s.table(kk,w[2]); q['U0']=q['U']; q.update(W=W,m='far' if W is None else 'doom',c=0,xs=[],r=[pow(x,1<<i,P) for i in range(M)])
            if W is not None:
                q['T']=G.valid(p['i'],p['x'],p['R'],W); a,b,C,l,u=q['T']; was=bool(((a*b-C)%P).any() or l.any() or u.any())
        far=q['m']=='far'
        if M+3<n<QS: q['U']=fold(q['U'],x)
        if n==QS and (far or (q['W']!=A(h[:-1])).any()):
            f=A(h[:-1]); ix=[(j<<DD)+sum(u<<t for t,u in enumerate(y[3+j*DD:3+(j+1)*DD])) for j in range(TQ)]
            doom=not(y[2]==0 and all(dot(f,VM[:,v])==q['U'][0,v] for v in ix)); q['m']='dead'
        elif far: doom=not(M+3<n and decode(q['U']) is not None)
        elif n<=M+2:
            if n>2: j=n-3; q['c']=(q['c']-q['r'][j]*(h[0]+h[1])+x*h[0]+x*x*h[1])%P; q['T']=[fold(v,x) if len(v)>1 else v for v in q['T']]; q['xs']=q['xs']+[x]
            a,b,C,l,u=q['T']; doom=q['c']!=dot(eqt(q['r'][n-2:]),(a*b-C)%P) or l.any() or u.any()
        else:
            if n==M+3:
                e=eqt(q['xs']); ms=[vm_(m,e) for m in G.c[q['i']]['m']]; wt=sum(m*pow(x,k,P) for k,m in enumerate(ms))%P; e4=eqt(q['xs'][:2]); wt[:4]=(wt[:4]+e4*x**4)%P
                v0=mle(q['R'],q['xs']); q['wt']=wt; q['c']=(h[0]*h[1]-q['c']+x*h[0]+x*x*h[1]+x**3*v0+x**4*dot(e4,A((1,)+q['x'])))%P
            elif n!=QS: q['c']=(h[0]+x*(q['c']-2*h[0]-h[1])+x*x*h[1])%P; q['wt'],q['W']=fold(q['wt'],x),fold(q['W'],x)
            doom=q['c']!=dot(q['wt'],q['W'])
        if not doom:
            q['m']='ok'
            if was: s.ev.append('B2')
    def fold(s,z,y):
        G=s.G;_,n,w=z;x=y[1]
        if n:
            s.b(('fold',w[0],n-1),w[1]); p=s.st.get(s.get(('fold',w[0],n-1),w[1])); s.st[z]=None
            if p is None or len(w)!=4 or n>NV: return
            F,t,eta=p; F=F.copy(); x=(x+eta[n-1])%P; F.bind(x); t=(w[2]+x*(t-2*w[2]-w[3])+x*x*w[3])%P
        else:
            s.st[z]=None
            if len(w)!=5+4*AR[G.KF[w[0]]]: return
            T,k,d=w[-3:]; s.b('fc',d); e=s.get('fc',d); a=e and (e[2][0]-k-T*e[2][1])%P
            if e: s.b('fp',a)
            eta=e and s.get('fp',a); cl=[]; vs=[]
            for j in range(2,len(w)-3,4):
                kk=G.Kr.get(w[j+1]>>2); 'last' in s.off or s.b(('step',kk,LAST),w[j]); l=s.get(('step',kk,LAST),w[j]); ch=l and s.chain(l); hd=ch and s.get('hdr',ch[0][2][2])
                if not hd: eta=None; continue
                co=[s.O.D[u][0][1] for u in ch]; ac=list(hd[2][-NV-1:]); cl.append((ac,co[2:M+2]+co[M+3:QS-1]+co[QS:],co[M+2],w[j+1]&3)); vs+=[ac[NV],w[j+2],w[j+3]]
            if not eta or w[1]!=G.reg: return
            if vs==[u for ac,p,al,i in cl for u in (G.mu(ac[:NV]),)+G.tv(i,p[:M],p[M:],al)]: return
            F=FP(G,cl,x); t=sum(v*pow(x,j,P) for j,v in enumerate(vs))%P; eta=eta[2]
        if F.cur()==t: s.ev.append('B2f')
        else: s.st[z]=(F,t,eta)
def extract(m,o):
    "reads the log only. Returns (fault or None, nodes, kinds of sources)"
    G=m.G;D=m.O.D;todo=[(o['last'],o['root'],len(D)+1)];seen={};kinds=set()
    while todo:
        z,root,tm=todo.pop(); ch=z in D and m.cls(z) and m.chain(z)
        if not ch: return 'chain',len(seen),kinds
        if D[z][1]>=tm: return 'order',len(seen),kinds
        if seen.get(z)==root: continue
        seen[z]=root; w=ch[0][2]; i=w[3]; R=m.record(w); U,W=m.table(w[0],ch[1][2][2])
        if R is False or W is None: return 'read',len(seen),kinds
        q=m.st.get(ch[1])
        if q is None or (q['U0']!=U).any(): return 'changed',len(seen),kinds
        a,b,C,l,u=G.valid(i,w[2:5],R,W)
        if ((a*b-C)%P).any() or l.any() or u.any(): return 'invalid',len(seen),kinds
        R=list(mv(G.c[i]['m'][3],W)); pr=G.pairs(i,R); t=D[z][1]; mk=G.c[i]['mark']
        if any(p not in D or D[p][0]!=a for p,a in pr): return 'false call',len(seen),kinds
        if any(D[p][1]>t for p,a in pr): return 'order',len(seen),kinds
        own=pr[mk['own']][0][2]
        if own[3]!=root or own[2]!=G.reg: return 'header',len(seen),kinds
        if W[mk['tb']]: kinds.add('trap')
        if i==0: kinds.add('witness')
        todo+=[(pr[mk['k%dlast'%j]][0],pr[mk['h%d'%j]][0][2][3],t) for j in range(AR[i])]
    return None,len(seen),kinds
def setup(seed,bits=None,off=(),b=61):
    O=Oracle(seed,bits,b); G=Reg(O); G.rnd=random.Random(seed+99); return G,Mon(G,off)
leaf=lambda G,a:node(G,0,[],dict(a=a,b=a*a%P))
