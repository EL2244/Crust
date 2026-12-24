# exact small runs: cells with classes/names, plain vs pinched, history tree. digest = value, p=1/N. Arguments: N SEED
# Tested: the pinched run stays clean, pinched steps commute with measured walks, sum b <= q. The bounds printed after 'of' are too large to fail at N = 3, 4.
import numpy as np, itertools, sys
from scipy.stats import unitary_group as UG
N=int(sys.argv[1]); rng=np.random.default_rng(int(sys.argv[2]))
# cells: 0,1 class 'lo' (no names); 2,3 class 'hi', naming (lo,0),(lo,1). root set = name (hi,0). coin cell = 2,3: Bad = {value N-1} if walk finds cell 0, {N-2} if cell 1
cls=[0,0,1,1]; names={2:(0,0),3:(0,1)}; M=4; B=N
Z=list(itertools.product(range(N+1),repeat=M)); Za=np.array(Z); sh=(N+1,)*M
phi=np.ones(N+1)/np.sqrt(N); phi[N]=0; a=phi.copy(); a[N]=-1; S=np.eye(N+1)-np.outer(a,a)
def match(z,nm): return next((x for x in range(M) if cls[x]==nm[0] and z[x]==nm[1]),None)
def walk(z,root):
    nms=[root]; ins=[]; x=match(z,root)
    while x is not None:
        ins.append(x)
        if x not in names: break
        nms.append(names[x]); x=match(z,names[x])
    return nms,tuple(ins)
def mk(fn): return np.array([[fn(x,z) for z in Z] for x in range(M)]).reshape((M,)+sh)
def drop(z,x): return z[:x]+(B,)+z[x+1:]
L1=mk(lambda x,z: z[x]!=B and any(u!=x and z[u]!=B and ((cls[u]==cls[x] and z[u]==z[x]) or names.get(u)==(cls[x],z[x])) for u in range(M)))
Lw=mk(lambda x,z: z[x]!=B and (cls[x],z[x]) in walk(drop(z,x),(1,0))[0])
ws=sorted({walk(z,(1,0))[1] for z in Z}); Wp=[np.array([walk(z,(1,0))[1]==w for z in Z]).reshape(sh) for w in ws]
def bad(z):
    if any(cls[u]==cls[v] and z[u]==z[v]!=B for u in range(M) for v in range(u)): return True
    for c in (2,3):
        m=match(z,names[c])
        if z[c]!=B and m is not None and z[c]==N-1-m: return True
    return False
Bad=np.array([bad(z) for z in Z]).reshape(sh)
Wd=N  # work register, answer added mod N in a random basis
def apS(v,x): return np.moveaxis(np.tensordot(S,v,axes=([1],[x+1])),0,x+1)   # v: (work,)+sh
def apO(v,x):
    o=v.copy()
    for y in range(N):
        ix=[slice(None)]*(M+1); ix[x+1]=y; o[tuple(ix)]=np.roll(v[tuple(ix)],y,axis=0)
    return o
def query(psi,H,L):
    o=np.empty_like(psi)
    for x in range(M):
        v=psi[x]
        if x in H: o[x]=apO(v,x)
        elif L is None: o[x]=apS(apO(apS(v,x),x),x)
        else: l=L[x]; o[x]=apO(v*l,x)+apS(apO(apS(v*~l,x),x),x)*~l
    return o
def call(psi,x,L):
    o=np.empty_like(psi)
    for r in range(M):
        v=psi[r]; o[r]=apS(v,x) if L is None else v*L[x]+apS(v*~L[x],x)*~L[x]
    return o
def run(prog,L,meas,Us,when):
    psi=np.zeros((M,Wd)+sh,complex); psi[(0,0)+(B,)*M]=1; br={((),()):(psi,frozenset())}; sb=0; done={}
    for i,s in enumerate(prog):
        l=L if i>=when else None; nb={}
        for (h,w),(v,H) in br.items():
            if s=='q':
                k=(i,h)
                if k not in Us: Us[k]=UG.rvs(M*Wd,random_state=rng)
                v=(Us[k]@v.reshape(M*Wd,-1)).reshape(v.shape); nb[(h,w)]=(query(v,H,l),H)
            elif s=='m':
                if meas:
                    for j,P in enumerate(Wp):
                        u=v*P
                        if (abs(u)**2).sum()>1e-18: nb[(h,w+(j,))]=(u,H)
                else: nb[(h,w)]=(v,H)
            else:  # call: measure the point register into the history, then call it
                for x in range(M):
                    u=np.zeros_like(v); u[x]=v[x]
                    if (abs(u)**2).sum()<1e-18: continue
                    if x in H: nb[(h+((x,-1),),w)]=(u,H); continue
                    sb+=(abs(u)**2*(Za[:,x]!=B).reshape(sh)).sum(); u=call(u,x,l)
                    for y in range(N+1):
                        t=u*(Za[:,x]==y).reshape(sh)
                        if (abs(t)**2).sum()<1e-18: continue
                        k=(i,'c',h+((x,y),))
                        if k not in Us: Us[k]=UG.rvs(M*Wd,random_state=rng)
                        t=(Us[k]@t.reshape(M*Wd,-1)).reshape(t.shape)
                        (done if y==B else nb)[(h+((x,y),),w)]=(t,H|{x})
        br=nb
    br.update(done); return br,sb
def dist(A,Bq): return np.sqrt(sum((abs((A[k][0] if k in A else 0)-(Bq[k][0] if k in Bq else 0))**2).sum() for k in set(A)|set(Bq)))
def law(A):
    d={}
    for (h,w),(v,H) in A.items(): d[h]=d.get(h,0)+(abs(v)**2).sum()
    return d
for prog in ('qqc','qcq','qmqc','qqmcq','qmcc','qcmqc'):
    q=prog.count('q'); c=prog.count('c'); Us={}; when=max(prog.find('m'),0)
    P,sb=run(prog,None,False,Us,0); P1,_=run(prog,L1,False,Us,0)
    uncl=np.array([any(cls[u]==cls[v] and z[u]==z[v]!=B for u in range(M) for v in range(u)) for z in Z]).reshape(sh)
    eta=(q+c)/N; d1=4*q*np.sqrt(eta)+4.3*np.sqrt((q+1)*c*eta); v=1/N; d2=4*q*np.sqrt(v)+2.9*np.sqrt((q+1)*c*v)
    gz=np.sqrt(sum((abs(x[0])**2*Bad).sum() for x in P1.values()))
    out=[prog,'sum b',round(sb,3),'<=',q,'| pinch on repeats',round(dist(P,P1),3),'of',round(d1,2),'unclean in pinched',f"{sum((abs(x[0])**2*uncl).sum() for x in P1.values()):.1e}",'g amp',round(gz,3),'of',round((2*q+np.sqrt(c))/np.sqrt(N),3)]
    if 'm' in prog:
        R1p,_=run(prog,Lw,False,Us,when); R2,sb2=run(prog,None,True,Us,0); R2p,_=run(prog,Lw,True,Us,when)
        MR={}
        for (h,w),(x,H) in R1p.items():
            pre=sum(1 for s in prog[:when] if s=='c'); halted=any(e[1]==B for e in h[:pre])
            if halted: MR[(h,())]=(x,H)
            else:
                for j,Pj in enumerate(Wp): MR[(h,(j,))]=(x*Pj,H)
        l1,l2=law(P),law(R2); bot=sum(w for h,w in l2.items() if any(e[1]==B for e in h))
        out+=['| pinch on walks',round(dist(P,R1p),3),round(dist(R2,R2p),3),'of',round(d2,2),'commute err',f"{dist(MR,R2p):.1e}",'TV(R1,R2)',round(.5*sum(abs(l1.get(h,0)-l2.get(h,0)) for h in set(l1)|set(l2)),3),'bot in R2',round(bot,4),'sum b',round(sb2,3)]
    print(*out,flush=True)
