# Algebra check of Pack and Copy at toy dimensions (no security meaning): bootstrap, key switch, block rounding,
# total decryption, arbitrary input strings.
import random
R=random.Random(7)
def bits(y,w): return [(v>>j)&1 for v in y for j in range(w)]
def lwe(S,n,cols,q,B,mode):   # [A; -SA+E], columns as lists
    out=[]
    for _ in range(cols):
        a=[R.randrange(q) for _ in range(n)]
        e=[{'+':B,'-':-B,'r':R.randint(-B,B)}[mode] for _ in S]
        out.append(a+[(-sum(x*y for x,y in zip(s,a))+ee)%q for s,ee in zip(S,e)])
    return out
def mul(M,b,q):
    r=[0]*len(M[0])
    for col,x in zip(M,b):
        if x:
            for i,v in enumerate(col): r[i]+=v
    return [v%q for v in r]
def gsw(s,n,w,B,mu,mode):
    q=1<<w; M=lwe([s],n,(n+1)*w,q,B,mode)
    for l in range(n+1):
        for j in range(w): M[l*w+j][l]=(M[l*w+j][l]+mu*(1<<j))%q
    return M
def boot(C,c,lam,w,p0,p1,w2):   # branching-program bootstrap, labels mod 2^w2
    q=1<<w; q2=1<<w2
    lab=[p1 if q//4<=v<3*q//4 else p0 for v in range(q)]
    for k in reversed(range(lam*w)):
        d=(c[k//w]<<(k%w))%q; new=[]
        for v in range(q):
            v0,v1=lab[v],lab[(v+d)%q]
            if v0==v1: new.append(v0); continue
            t=mul(C[k],bits([(a-b)%q2 for a,b in zip(v1,v0)],w2),q2)
            new.append([(a+b)%q2 for a,b in zip(v0,t)])
        lab=new
    return lab[c[lam]]
def run(mode,ctrl,trials):
    lam,w=2,4; q=1<<w; ns=lam*w; n2=n1=2; B2=B1=2; l=12; blk=4
    w2=1
    while (1<<w2)<=8*blk*ns*(n2+1)*w2*B2: w2+=1
    w1=w2
    while (1<<w1)<=8*blk*(l*(n2+1)*w2+3*(n1+l)*w1)*B1: w1+=1
    q2,q1=1<<w2,1<<w1; k2=(n2+1)*w2; col=l*k2+3*(n1+l)*w1
    B0=(q1//q2)*ns*k2*B2+col*B1; assert q1>4*blk*B0
    rd=lambda x: int(q1//4<=x%q1<3*q1//4)
    bad=tot=0; mx=0
    for _ in range(trials):
        s=[R.randrange(q) for _ in range(lam)]; sk=bits(s,w)
        s2=[R.randrange(q2) for _ in range(n2)]; S=[[R.randrange(q1) for _ in range(n1)] for _ in range(l)]
        C=[gsw(s2,n2,w2,B2,b,mode) for b in sk]
        tG=[(t<<j)%q2 for t in s2+[1] for j in range(w2)]
        Sw=[]
        for j in range(l):
            A=lwe(S,n1,k2,q1,B1,mode)
            for x in range(k2): A[x][n1+j]=(A[x][n1+j]+(q1//q2)*tG[x])%q1
            Sw.append(A)
        M=lwe(S,n1,3*(n1+l)*w1,q1,B1,mode)
        cs=[[R.randrange(q) for _ in range(lam+1)] for _ in range(l)]
        pt=[int(q//4<=(c[lam]+sum(a*b for a,b in zip(c,s)))%q<3*q//4) for c in cs]
        acc=mul(M,[R.randrange(2) if mode=='r' else 1 for _ in M],q1)
        for j in range(l):
            v=boot(C,cs[j],lam,w,[0]*(n2+1),[0]*n2+[q2//2],w2)
            acc=[(a+b)%q1 for a,b in zip(acc,mul(Sw[j],bits(v,w2),q1))]
        a,b=acc[:n1],acc[n1:]
        for j0 in range(0,l,blk):
            js=range(j0,j0+blk)
            ok=lambda z: all(not any((t-B0<=(b[j]+z)%q1<=t+B0-1) for t in (q1//4,3*q1//4)) for j in js)
            cand=sorted({0}|{(t+B0-b[j])%q1 for j in js for t in (q1//4,3*q1//4)})
            z=next(z for z in cand if ok(z))
            if ctrl: z=(q1//4-b[j0])%q1      # control: a shift on the boundary
            for j in js:
                Sa=sum(x*y for x,y in zip(S[j],a))
                err=(b[j]+Sa-pt[j]*q1//2)%q1; err=min(err,q1-err); mx=max(mx,err/B0)
                tot+=1; bad+= (rd(b[j]+z)^rd(z-Sa))!=pt[j]
    return dict(mode=mode,ctrl=ctrl,w2=w2,w1=w1,bad=bad,tot=tot,maxerr_over_B0=round(mx,3))
def cp(mode,trials):
    lam,w=2,4; q=1<<w; ns=lam*w; n=2; B=2; wq=1
    while (1<<wq)<8*((n+1)*wq*ns+3)*(n+1)*wq*B: wq+=1
    Q=1<<wq; x0=(n+1)*wq; bad=0; mx=0
    for _ in range(trials):
        s=[R.randrange(q) for _ in range(lam)]; al=[R.randrange(Q) for _ in range(n)]
        C=[gsw(al,n,wq,B,b,mode) for b in bits(s,w)]; M=lwe([al],n,3*x0,Q,B,mode)
        cs=[[R.randrange(q) for _ in range(lam+1)] for _ in range(x0)]
        pt=[int(q//4<=(c[lam]+sum(a*b for a,b in zip(c,s)))%q<3*q//4) for c in cs]
        v=[sum(pt[l*wq+j]<<j for j in range(wq)) for l in range(n+1)]
        acc=mul(M,[1]*len(M),Q)
        for x in range(x0):
            g=[0]*(n+1); g[x//wq]=1<<(x%wq)
            acc=[(a+b)%Q for a,b in zip(acc,boot(C,cs[x],lam,w,[0]*(n+1),g,wq))]
        ph=lambda y:(y[n]+sum(a*b for a,b in zip(y,al)))%Q
        e=(ph(acc)-ph(v))%Q; e=min(e,Q-e); mx=max(mx,8*e/Q); bad+= 8*e>Q
    return dict(cp=mode,wq=wq,bad=bad,tot=trials,max_over_Q8=round(mx,3))
for m in '+-r': print(run(m,False,60))
print(run('+',True,30))
for m in '+-r': print(cp(m,12))
