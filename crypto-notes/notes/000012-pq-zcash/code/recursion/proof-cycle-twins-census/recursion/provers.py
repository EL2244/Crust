# Circuit set (Reg), provers, outer verifier
from circuits import *
class Z:
    def msg(s): return [0,0]
    def bind(s,x): pass
def sp(rows):
    r,c,v=[],[],[]
    for i,d in enumerate(rows):
        for k,x in d.items():
            if x: r.append(i);c.append(k);v.append(x)
    return np.array(r,dtype=int),np.array(c,dtype=int),A(v)
def mv(m,z):
    o=A([0]*NW); np.add.at(o,m[0],m[2]*z[m[1]]); return o%P
def vm_(m,e):
    o=A([0]*NW); np.add.at(o,m[1],m[2]*e[m[0]]); return o%P
W0=dict(a=0,b=0,l=0,r=0,p=0,q=0,eta=[0]*NV,tks=[0,0,0])
_c={}
class Reg:
    def __init__(s,O,mut=(),tau=(5,7)):
        s.O=O;s.mut=set(mut);s.tau=tuple(tau);s.reg=123456;s.rnd=random.Random(1);s.vc={}
        k=(tuple(sorted(s.mut)),s.tau)
        if k not in _c:
            l=[]
            for i in range(3):
                c=Cx(Oracle(0),True); c.rows.append(({},{},{}))
                d=[dict(id=0,rank=1,root=0,acc=[0]*(NV+1),lam=0,pf=[0]*PLEN)]*AR[i]
                build(c,s,i,d,W0,0,lambda *a:Z(),{'hint%d'%j:(lambda t,*a:0 if t=='v0' else (0,0)) for j in range(2)})
                assert max(len(c.W),len(c.rows),len(c.R))<=NW,(i,len(c.W),len(c.rows),len(c.R))
                l.append(dict(m=[sp([r[2] for r in c.rows]),sp([r[0] for r in c.rows]),sp([r[1] for r in c.rows]),sp(c.lam)],g=c.g,links=c.links,mark=c.mark,nR=len(c.R),nW=len(c.W),nr=len(c.rows)))
            _c[k]=l
        s.c=_c[k]; s.K={O('kdf',0,[r,s.reg])[0]:r for r in(1,2)}; s.KF={O('kdf',1,[i,s.reg])[0]:i for i in(1,2)}; s.Kr={r:k for k,r in s.K.items()}
    def mat(s,i,xs,sy):
        k=(i,tuple(xs),tuple(sy))
        if k not in s.vc:
            ex,ey=eqt(xs),eqt(sy); s.vc[k]=[dot(m[2]*ex[m[0]]%P,ey[m[1]]) for m in s.c[i]['m']] if i<len(s.c) else [0]*4
        return s.vc[k]
    def tv(s,i,xs,sy,al): m=s.mat(i,xs,sy); return (al*m[1]+al*al*m[2])%P,(m[0]+al**3*m[3])%P
    def mu(s,p): e=eqt(p[2*M:]); return sum(e[4*i+j]*v for i in range(len(s.c)) for j,v in enumerate(s.mat(i,p[:M],p[M:2*M])))%P
    def decide(s,a): return s.mu(a[:NV])==a[NV]
    def hint(s,o): return lambda t,xs,sy=None,al=None: mle(o['R'],xs) if t=='v0' else s.tv(o['id'],xs,sy,al)
    def pairs(s,i,R): return [((t,n,tuple(R[a:a+b])),tuple(R[a+b:a+b+d])) for t,n,a,b,d in s.c[i]['g']]
    def valid(s,i,x,R,W):
        C,a,b,L=[mv(m,W) for m in s.c[i]['m']]; lin=(L-pad(R))%P
        return a,b,C,lin,(W[:4]-A([1]+list(x)))%P
pad=lambda R:A(list(R)+[0]*(NW-len(R)))
mle=lambda R,xs:dot(pad(R),eqt(xs))
def sc(a,b): return [dot(a[0::2],b[0::2]),dot((a[1::2]-a[0::2])%P,(b[1::2]-b[0::2])%P)]
class FP:
    "honest prover of the fold; cur() is the true partial sum"
    def __init__(s,G,cl,mu):
        s.G=G;s.n=0;s.ro=[];s.T=[]
        for j,(ac,xs,al,i) in enumerate(cl):
            s.T.append((ac[:M],ac[M:2*M],eqt(ac[2*M:NV])*pow(mu,3*j,P)%P)); e=A([0]*16); u,v=pow(mu,3*j+1,P),pow(mu,3*j+2,P)
            e[4*i:4*i+4]=[v,u*al%P,u*al*al%P,v*al**3%P]; s.T.append((xs[:M],xs[M:],e))
        s.ms=[(4*i+j,m) for i,c in enumerate(G.c) for j,m in enumerate(c['m'])]; s.p=[]
        for x,y,e in s.T:
            ey=eqt(y); s.p.append([eqt(x),sum(mv(m,ey)*e[k] for k,m in s.ms if e[k])%P+A([0]*NW)])
    def cur(s): return sum(dot(a,b) for a,b in s.p)%P
    def msg(s): q=[sc(a,b) for a,b in s.p]; return [sum(x[i] for x in q)%P for i in(0,1)]
    def bind(s,x):
        s.p=[[fold(a,x),fold(b,x)] for a,b in s.p]; s.ro=s.ro+[x]; s.n+=1
        if s.n==M:
            e=eqt(s.ro); s.L=[(k,vm_(m,e)) for k,m in s.ms]
            s.p=[[eqt(t[1])*p[0][0]%P,sum(l*t[2][k] for k,l in s.L)%P] for t,p in zip(s.T,s.p)]
        if s.n==2*M:
            e=eqt(s.ro[M:]); v=A([0]*16)
            for k,l in s.L: v[k]=dot(l,e)
            s.p=[[sum(t[2]*p[0][0] for t,p in zip(s.T,s.p))%P,v]]
    def copy(s): o=object.__new__(FP); o.__dict__=dict(s.__dict__); return o
def commit(O,kk,U):
    f=lambda i,w:O('tree',i,[kk]+w)[0]
    lv=[[f(0,list(U[:,x])+[x]) for x in range(N)]]
    for i in range(1,DD): lv.append([f(i,lv[-1][j:j+2]) for j in range(0,len(lv[-1]),2)])
    return lv
def prove(G,i,x,lam,R,W,ch={}):
    O=G.O; key=G.reg; kk=O('kdf',0,[x[2],key])[0]; W=pad(W); U=enc(W.reshape(K,1<<M1).T)
    lv=commit(O,kk,U); tops=lv[-1]
    S=[key,0]; pf=[]
    def step(m,send=True):
        S[1]+=1; y=O('step',S[1],[kk,S[0]]+list(m)); S[0]=y[0]
        if send: pf.extend(m)
        return y
    root=O('root',0,[kk]+tops)[0]; step(list(x)+[lam],False); r=[step([root])[1]]
    for _ in range(M-1): r.append(r[-1]**2%P)
    C,a,b,_=[mv(m,W) for m in G.c[i]['m']]; xs=[]; cl=0
    for j in range(M):
        e=eqt(r[j+1:]); da,db=(a[1::2]-a[0::2])%P,(b[1::2]-b[0::2])%P
        h=[dot(e,(a[0::2]*db+da*b[0::2]-C[1::2]+C[0::2])%P),dot(e,da*db%P)]; y=step(h)[1]; xs.append(y); a,b,C=fold(a,y),fold(b,y),fold(C,y); cl=(cl-r[j]*(h[0]+h[1])+y*h[0]+y*y*h[1])%P
    a,b=int(a[0]),int(b[0]); al=step([a,b])[1]; e=eqt(xs); wt=sum(vm_(m,e)*pow(al,k,P) for k,m in enumerate(G.c[i]['m']))%P; e4=eqt(xs[:2]); wt[:4]=(wt[:4]+e4*al**4)%P
    cl=(a*b-cl+al*a+al*al*b+al**3*mle(R,xs)+al**4*dot(e4,A([1]+list(x))))%P; sy=[]
    if 'cw' in ch: wt=wt*0; wt[:4]=e4*al**4%P; G.V=(cl-dot(wt,W))*inv(int(W.sum()))%P; wt=(wt+G.V)%P
    if ch.get('cw')==2: return []
    for j in range(M1): h=sc(wt,W); y=step(h)[1]; sy.append(y); wt,W=fold(wt,y),fold(W,y); cl=(h[0]+y*(cl-2*h[0]-h[1])+y*y*h[1])%P
    keep=list(S); n=ch.get('n0',0)
    while True:
        S[:]=keep; y=step(list(W)+[n],False); q=[(j<<DD)+sum(u<<t for t,u in enumerate(y[3+j*DD:3+(j+1)*DD])) for j in range(TQ)]
        if y[2]==0: break
        n+=1
    pf.extend(list(W)+[n])
    for v in q:
        pf.extend(list(U[:,v])+[lv[t][v>>t^1] for t in range(DD)])
    for j in range(M2):
        h=sc(wt,W)
        y=step(h)[1]; wt,W=fold(wt,y),fold(W,y)
    return [int(u) for u in pf]
def node(G,i,kids,w,ch={}):
    "one step. ch: n0 first nonce, hint0 matrix hints, cw weights that hide a false sum behind one hint"
    g=G.rnd; w={**W0,'eta':[g.randrange(P) for _ in range(NV)],'tks':[g.randrange(P) for _ in range(3)],'ts':g.randrange(P),**w}
    root=G.O('app',0,[w['b']])[0] if i==0 else G.O('app',1,[k['root'] for k in kids])[0] if i==1 else (w['l'] if w['p'] else w['r'] if w['q'] else kids[0]['root'])
    c=Cx(G.O); acc=build(c,G,i,kids,w,root,lambda cl,mu,t:FP(G,cl,mu),ch)
    lam=G.O('rec',0,[i]+c.R)[0]
    pf=prove(G,i,c.W[1:4],lam,c.R,c.W,ch); recs={lam:(i,c.R)}
    for k in kids: recs={**k['recs'],**recs}
    return dict(id=i,rank=RK[i],root=root,acc=acc,lam=lam,pf=pf,R=c.R,recs=recs,W=c.W,w=w)
def check(G,o):
    "the twin's verifier: top proof, decider, then a closed SET of records (no order test); stops at the first failure"
    O=G.O;i=o['id']
    def rec(i,lam):
        e=o['recs'].get(lam); return e[1] if e and e[0]==i and 0<=i<len(G.c) and len(e[1])==G.c[i]['nR'] and O('rec',0,[i]+list(e[1]))[0]==lam else None
    R=rec(i,o['lam'])
    if R is None or o['rank']!=RK[i] or len(o['pf'])!=PLEN or len(o['acc'])!=NV+1: return False
    c=Cx(O); k=c.k; h=header(c,k(i),k(o['rank']),k(G.reg),k(o['root']),[k(u) for u in o['acc']])
    verify(c,k(G.reg),(h,k(i),k(o['rank'])),k(o['lam']),o['pf'],G.hint({'id':i,'R':R})); g=c.g[c.mark['last']]; o['last']=('step',LAST,tuple(c.R[g[2]:g[2]+g[3]])); G.kV=len(c.g)-1
    if not c.ok or not G.decide(o['acc']): return False
    todo=[(i,R)]; seen={o['lam']:R}
    while todo:
        i,R=todo.pop()
        for z,y in G.pairs(i,R):
            if O(*z)!=y: return False
        for l,ci,xp,v0 in G.c[i]['links']:
            Rc=rec(R[ci],R[l])
            if Rc is None or mle(Rc,[R[p] for p in xp])!=R[v0]: return False
            if R[l] not in seen: seen[R[l]]=Rc; todo.append((R[ci],Rc))
    return True
