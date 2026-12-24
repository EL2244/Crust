#!/usr/bin/env python3
"""A model of the inner proof's test on the committed table of matrices, over F_q[X]/(X^9-2), q = 8380417.

Command: python3 recursion-table-row.py
If all opened rows of the table carry one set of weighted values, any false value of the claim on the table passes.
The verifier reads each query's point from the power columns of its row. In the mode "tail" the later power columns
hold arbitrary values. The control takes rows with the true powers of their own points."""
import random
q=8380417
def add(a,b): return tuple((x+y)%q for x,y in zip(a,b))
def sub(a,b): return tuple((x-y)%q for x,y in zip(a,b))
def sc(k,a): return tuple(k*x%q for x in a)
def mul(a,b):
    c=[0]*17
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): c[i+j]+=x*y
    return tuple((c[i]+2*(c[i+9] if i<8 else 0))%q for i in range(9))
ONE=(1,)+(0,)*8; ZERO=(0,)*9
def pw(a,e):
    r=ONE
    while e:
        if e&1: r=mul(r,a)
        a=mul(a,a); e>>=1
    return r
def inv(a): return pw(a,q**9-2)
def K(x): return (x%q,)+(0,)*8
def eqt(p):
    t=[ONE]
    for z in p:
        hi=[mul(v,z) for v in t]; t=[sub(v,h) for v,h in zip(t,hi)]+hi
    return t
def dot(a,b):
    r=ZERO
    for x,y in zip(a,b): r=add(r,mul(x,y))
    return r
def run(n,mode,rnd,t=34):
    F=lambda: tuple(rnd.randrange(q) for _ in range(9))
    S=1<<n; h=n//2; G=1<<h; N=64*S; s=S-3
    xs=[F() for _ in range(n)]; r=F(); eh=eqt(xs); eh=[eh[k] if k<s else ZERO for k in range(S)]
    rl=[ONE]
    for _ in range(63): rl.append(mul(rl[-1],r))
    target=F()                                   # sum phi_i A_i with A chosen to pass check 1: any value
    def powers(x): return [[1]+[pow(x,j<<o,q) for j in range(1,c)] for o,c in ((0,8),(3,8),(6,G),(6+h,G))]
    x0=rnd.randrange(2,q); y0=F()                # the one row: power columns at x0, folded pair columns y0
    rows=[]
    for _ in range(t):
        if mode=='const': rows.append((powers(x0),y0))
        elif mode=='tail':                       # groups 2 (from j = 3) and 3 (from j = 1) hold arbitrary values
            p=powers(x0); p[2]=p[2][:3]+[rnd.randrange(q) for _ in range(G-3)]; p[3]=[1]+[rnd.randrange(q) for _ in range(G-1)]; rows.append((p,y0))
        else: rows.append((powers(rnd.randrange(2,q)),None))     # control: true powers of the query's own point
    W=lambda p,key,l: p[0][l&7]*p[1][l>>3]*p[2][key%G]*p[3][key//G]%q
    # f is fixed before mq: support on key 0, entries l = 0, 1, from two linear equations
    p0=powers(x0); a,b,c,d=mul(eh[0],rl[0]),mul(eh[0],rl[1]),K(W(p0,0,0)),K(W(p0,0,1))
    det=inv(sub(mul(a,d),mul(b,c))); f={(0,0):mul(det,sub(mul(target,d),mul(b,y0))),(0,1):mul(det,sub(mul(a,y0),mul(c,target)))}
    if mode=='control':                          # an honest table fixes y_q = g(x_q) for its own g, with a true value other than target
        g={(k,l):F() for k in range(2) for l in range(3)}
        rr=[]
        for p,_ in rows:
            y=ZERO
            for (k,l),v in g.items(): y=add(y,sc(W(p,k,l),v))
            rr.append((p,y))
        rows=rr
    mq=F(); co=[pw(mq,t-i) for i in range(t)]
    claim=add(target,dot(co,[y for _,y in rows]))
    # sumcheck over (l bits 5..0, key bits n-1..0); f is sparse, so the prover keeps f and the weight on the support's cube
    xl=[None]*6; xk=[None]*n
    def wt(key,l,bl,bk):                         # the weight's extension with the bound coordinates set
        def part(tab,idx,bits,bound):
            free=[i for i in range(bits) if bound[i] is None]; tot=ZERO
            B=[i for i in range(bits) if bound[i] is not None]; e=eqt([bound[i] for i in B])
            for m,ev in enumerate(e):
                j=sum((idx>>i&1)<<i for i in free)+sum((m>>u&1)<<i for u,i in enumerate(B)); tot=add(tot,mul(ev,tab[j]))
            return tot
        v=mul(part(eh,key,n,bk),part(rl,l,6,bl))
        for cq,(p,_) in zip(co,rows):
            z=mul(mul(part([K(x) for x in p[0]],l&7,3,bl[:3]),part([K(x) for x in p[1]],l>>3,3,bl[3:])),
                  mul(part([K(x) for x in p[2]],key%G,h,bk[:h]),part([K(x) for x in p[3]],key//G,h,bk[h:])))
            v=add(v,mul(cq,z))
        return v
    order=[('l',i) for i in range(5,-1,-1)]+[('k',i) for i in range(n-1,-1,-1)]
    cur=dict(f)
    for kind,i in order:
        pairs={}
        for (k,l),v in cur.items():
            bit=(l>>i&1) if kind=='l' else (k>>i&1); base=(k,l&~(1<<i)) if kind=='l' else (k&~(1<<i),l)
            pairs.setdefault(base,[ZERO,ZERO])[bit]=v
        m0=m2=ZERO
        for (k,l),(f0,f1) in pairs.items():
            w0=wt(k,l,xl,xk); w1=wt(k,l|1<<i,xl,xk) if kind=='l' else wt(k|1<<i,l,xl,xk)
            m0=add(m0,mul(f0,w0)); m2=add(m2,mul(sub(f1,f0),sub(w1,w0)))
        x=F(); claim=add(m0,mul(x,add(sub(sub(claim,sc(2,m0)),m2),mul(x,m2))))
        (xl if kind=='l' else xk)[i]=x
        cur={b:add(f0,mul(x,sub(f1,f0))) for b,(f0,f1) in pairs.items()}
    fs=cur[(0,0)]
    # the verifier's last test, from the rows' power columns alone
    us=dot(eqt(xk),eh); R6=ONE; z=r
    for k in range(6): R6=mul(R6,add(sub(ONE,xl[k]),mul(xl[k],z))); z=mul(z,z)
    tabs=[eqt(xl[:3]),eqt(xl[3:]),eqt(xk[:h]),eqt(xk[h:])]; acc=ZERO
    for cq,(p,_) in zip(co,rows):
        X=ONE
        for tb,g in zip(tabs,p): X=mul(X,dot(tb,[K(v) for v in g]))
        acc=add(acc,mul(cq,X))
    return claim==mul(fs,add(mul(us,R6),acc))
if __name__=='__main__':
    rnd=random.Random(11)
    for n,mode,runs in ((6,'const',5),(6,'tail',5),(10,'const',1),(10,'tail',1),(6,'control',5)):
        r=[run(n,mode,rnd) for _ in range(runs)]; print('2^%d slots, rows %s:'%(n,mode),r,flush=True)
        assert all(r) if mode!='control' else not any(r)
