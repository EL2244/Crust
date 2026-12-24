# Protocol J (no value at level 0, 7 folds then 3, challenges in GF(2^256)) on groups of 16 slots, at its own coding time. Sizes are means.
# The opening is counted. The front is a fitted constant: 17,510 bytes at 1,024 slots, less 505 for each halving.
from math import log2,ceil,sqrt
def path(t,n):  # mean siblings and distinct leaves; a node at height h covers its true number of leaves
    s=0;h=0;m=n
    hit=lambda c:1-(1-c/n)**t
    while m>1:
        full=1<<h;lastc=n-(m-1)*full;pairs=m//2
        f=lambda a,b:2*hit(a+b)-hit(a)-hit(b)
        s+=(pairs*f(full,full) if m&1 else (pairs-1)*f(full,full)+f(full,lastc));m=(m+1)//2;h+=1
    return s,n*hit(1)
lam=134
def tcol(l,k): return (7 if l==0 else 4)*33e-9+(128 if l==0 else 64)*log2(k)*.097e-9
def tq(N,k,g,m):
    A=ceil((1+1/(2*m))*sqrt(k*N));return ceil((lam-g)/-log2((A-1)/N)),A
def lev(l,k,N,g,m):
    t,A=tq(N,k,g,m);s,u=path(t,N);L=N*(A-k+1)//(A*A-N*(k-1));T=N*tcol(l,k)+33e-9*2**g
    if l==0: T+=33e-9*1000*2**(lam-129+ceil(log2(3*L)))
    return 32+u*(512 if l==0 else 256)+32*s+(7 if l==0 else 3)*65+(33 if l else 0)+3,T,t
def tot(k,S):
    B=T=0;ts=[]
    for l,(N,g,m) in enumerate(S): b,x,t=lev(l,-(-k//8**l),N,g,m);B+=b;T+=x;ts.append(t)
    return B+32*-(-k//8**(len(S)-1)),T,ts
def opt(k,nl,bud,lk):
    C=[]
    for l in range(nl):
        kl=-(-k//8**l);gr=1<<lk-3*l;c=[]
        for g in range(16,25):
          for m in ((4,8,16,32,64) if l==0 else (256,)):
            for t in range(14,80):
                N=ceil(kl*(1+1/(2*m))**2*4**((lam-g)/t)/gr)*gr
                if N*tcol(l,kl)>bud or N<4*kl: continue
                b,x,tt=lev(l,kl,N,g,m);c.append((x,b,(N,g,m,tt)))
        c.sort();p=[]
        for x in c:
            if not p or x[1]<p[-1][1]: p.append(x)
        C.append(p)
    F=[(0,0,())]
    for p in C:
        G=sorted((a+x,b+y,s+(z,)) for a,b,s in F for x,y,z in p if a+x<=bud);F=[]
        for x in G:
            if not F or x[1]<F[-1][1]-1: F.append(x)
    a,b,s=F[-1];return b+32*-(-k//8**(nl-1)),a,s
if __name__=='__main__':
    S1=[(114<<17,23,32),(432<<14,22,256),(1600<<11,22,48),(8080<<8,21,256),(23056<<5,21,32)]
    b,T,ts=tot(1159168,S1);f1=17510;print('1024, fixed levels',round(b),round(T,2),ts,'front',round(f1))
    fr=lambda n:f1-(10-(n-1).bit_length())*505
    for n,bud,lk in ((1024,11.14,17),(912,11.14,17),(768,11.14,17),(640,11.14,17),(512,5.44,16),(384,5.44,16),(128,3.81,14),(80,3.81,14),(128,1.28,14),(80,1.28,14)):
        k=n//16*71*256;r=min(opt(k,nl,bud,lk) for nl in (3,4,5));print(n,bud,'levels B %.0f s %.2f'%r[:2],'with front %.1f KB'%((r[0]+fr(n))/1e3),r[2],flush=True)
    print('same N, g, m at 912',tot(57*71*256,S1)[0]+f1)
