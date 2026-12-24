# layouts.py: succinct evaluation of the folded weights in characteristic 2, B=GF(2^8) inside F=GF(2^16); Phi by true sigma-adic division; two layouts, the second in two ways; product counts
import random
R=random.Random(7);E=[1]*131072;L=[0]*65536
x=1
for i in range(65535):
    E[i]=E[i+65535]=x;L[x]=i;x<<=1
    if x>>16:x^=0x1100B
C=[0]
def m(a,b):
    C[0]+=1;return E[L[a]+L[b]] if a and b else 0
inv=lambda a:E[65535-L[a]]
rB=lambda:R.choice([0]+[E[257*i] for i in range(255)]);rF=lambda:R.randrange(65536)
def pm(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            for j,v in enumerate(b):o[i+j]^=m(u,v)
    return o
def dm(a,b): # b monic
    a=a[:];q=[0]*max(1,len(a)-len(b)+1)
    for i in range(len(a)-len(b),-1,-1):
        c=a[i+len(b)-1];q[i]=c
        if c:
            for j,v in enumerate(b):a[i+j]^=m(c,v)
    return q,(a+[0]*len(b))[:len(b)-1]
def ev(a,x):
    s=0
    for c in reversed(a):s=m(s,x)^c
    return s
def comp(r,s,b): # coordinates of r (deg<2^b) in the product basis
    if b==0:return [r[0] if r else 0]
    q,r0=dm(r+[0]*(2**b-len(r)),s[b-1]);return comp(r0,s,b-1)+comp(q[:2**(b-1)],s,b-1)
eq=lambda r,i:__import__('functools').reduce(m,[(v if i>>b&1 else 1^v) for b,v in enumerate(r)],1)
def tab(f):
    t=[1]
    for a,b in f:t=[m(x,a) for x in t]+[m(x,b) for x in t]
    return t
def low(f,r,rem): # full product and cut at rem
    g=[(m(1^v,a),m(v,b)) for v,(a,b) in zip(r,f)];p=[1]
    for a,b in g:p.append(m(p[-1],a^b))
    s=0;u=1
    for b in range(len(r)-1,-1,-1):
        if rem>>b&1:s^=m(m(u,g[b][0]),p[b]);u=m(u,g[b][1])
        else:u=m(u,g[b][0])
    return p[-1],s
dot=lambda a,b:__import__('functools').reduce(lambda s,z:s^m(*z),zip(a,b),0)
def W(f,J):
    u=1
    for b,z in enumerate(f):u=m(u,z[J>>b&1])
    return u if J>>len(f)==0 else 0
bad=[0]*4;n=[0]*4;mx=[0]*3
for it in range(400):
    M=R.randint(4,7);N=R.randint(2**(M-1)+1,2**M);lm=R.randint(1,M-1);q=[(rB(),rB()) for _ in range(M)];s=[[rB(),1]]
    for a,b in q[:-1]:
        z=pm(s[-1],s[-1])
        for i,v in enumerate(s[-1]):z[i]^=m(a,v)
        z[0]^=b;s.append(z)
    ze=rF();x=rB();y=[rF() for _ in range(lm)];yy=[eq(y,u) for u in range(2**lm)];sz=[ze]
    for a,b in q[lm:-1]:sz.append(m(sz[-1],sz[-1])^m(a,sz[-1])^b)
    w0=[];w1=[]
    for I in range(N):
        P=[1]
        for b in range(M):
            if I>>b&1:P=pm(P,s[b])
        w0.append(ev(P,x));t=0;zp=1
        while any(P):
            P,r0=dm(P+[0]*max(0,2**lm+1-len(P)),s[lm]);t^=m(zp,dot(yy,comp(r0,s,lm)));zp=m(zp,ze)
        w1.append(t)
    for wt,f in ((w0,[(1,ev(z,x)) for z in s]),(w1,[(1^v,v) for v in y]+[(1,v) for v in sz])):
        lu=R.randint(0,M-3);mu=2**lu;ru=[rF() for _ in range(lu)]
        a=R.randint(0,M-1-lu);w=2**a;H=-(-N//(w*mu));ri=[rF() for _ in range(a)];h=[rF() for _ in range(H)]
        d=0
        for I in range(N):d^=m(m(wt[I],h[I//(w*mu)]),m(eq(ri,I%w),eq(ru,I//w%mu)))
        C[0]=0;p,c=low(f,ri+ru,N%(w*mu));t=tab(f[a+lu:]);j0=N//(w*mu);v=m(p,dot(t[:j0],h))^(m(c,m(t[j0],h[j0])) if N%(w*mu) else 0)
        bad[0]+=v!=d;n[0]+=1;mx[0]=max(mx[0],C[0]/(M+H))
        H=R.randint(1,max(1,N//mu//2));w=-(-N//(mu*H));a=(w-1).bit_length();ri=[rF() for _ in range(a)];h=[rF() for _ in range(H)];e=tab([(1^v,v) for v in ri])
        d=0
        for I in range(N):d^=m(m(wt[I],h[I//mu%H]),m(eq(ri,I//mu//H),eq(ru,I%mu)))
        V=[m(e[J//H],h[J%H]) for J in range(w*H)]
        C[0]=0;p,c=low(f,ru,N%mu);t=tab(f[lu:]);j0=N//mu;v=m(p,dot(t[:j0],V))^(m(c,m(t[j0],V[j0])) if N%mu else 0)
        bad[1]+=v!=d;n[1]+=1;mx[1]=max(mx[1],C[0]/(M+w*H))
        # carries: weights on missing rows are free (their cells are zero); unused cells of the last row are taken off
        g=f[lu:]+[(1,0)]*8;d2=d
        for i in range(w,2**a):
            for j in range(H):d2^=m(m(p,W(g,j+H*i)),m(e[i],h[j]))
        C[0]=0;p,c=low(f,ru,N%mu);st=h[:]
        for b in range(a):
            k=[[m(g[b][o],z) for o in (0,1)] for z in (1^ri[b],ri[b])];ns=[0]*H
            for j,z in enumerate(st):
                for bit in (0,1):u=j+H*bit;ns[u>>1]^=m(z,k[bit][u&1])
            st=ns
        hb=(H-1).bit_length();top=W(g[a+hb:],0);v=m(top,dot(tab(g[a:a+hb]),st));tl=tab(g[:hb]);hi={z:W(g[hb:],z) for z in {J>>hb for J in range(j0,w*H)}};sp=0
        for J in range(j0,w*H):sp^=m(m(tl[J&(2**hb-1)],hi[J>>hb]),h[J%H])
        v=m(p,v^m(sp,e[w-1]))^(m(c,m(W(g,j0),m(e[w-1],h[j0%H]))) if N%mu else 0)
        bad[2]+=v!=d2;n[2]+=1;mx[2]=max(mx[2],C[0]/(M+8+H*(a+1)))
    # M.U(x)=[sum y'U](sigma(x)), c=2
    if m(ze,1) and L[ze]%257:
        cj=lambda v:E[L[v]*256%65535] if v else 0
        def br(v): b=m(v^cj(v),inv(ze^cj(ze)));return [v^m(b,ze),b]
        yi=[rF() for _ in range(5)];U=[rB() for _ in range(5)];sx=ev(s[lm],x)
        bad[3]+=dot([ev(br(v),sx) for v in yi],U)!=ev(br(dot(yi,U)),sx);n[3]+=1
print('cases',n,'mismatches',bad,'products over (log k+H), (log k+wH), (log k+H log w): %.1f %.1f %.1f'%tuple(mx))
assert not any(bad)
