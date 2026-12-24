# For each shape with a seeded last level: agreement, list bound, integer certificate of the fold count, bits of each round.
# Run: python3 shape_certificates.py
from math import comb, log2, isqrt
S=["12,52,1,1,8,1,496,6,13,48,21,5,13,16,16/102,862,4","13,52,1,1,8,1,1024,6,14,49,19,5,13,18,16/180,1690,5","12,52,1,0,0,1,288,6,14,37,21,5,14,13,21/75,547,4","11,52,1,0,0,1,496,6,14,36,21,4,14,14,20/113,895,4"]
def cert(n,D,A,m,B,H):
    return D*B<=m*A and B<=H and m<=H and 3*n*m*(m+1)*(H+1)+n*m+3*D*B*(B+1)*(H+1)+3*(m*A)*B*(B+1) < 6*(B+1)*(m*A)*(H+1)+D*B*(B+1)*(2*B+1)+n*m**3
def bound(n,D,A,B,H): return (H*((A-D)*(2*B)+(n-D)*(1+4*D*B))+B*((A-D)*(n-D)+(n-D)))//(A-D)
def lg(x): return (x-1).bit_length()
for s in S:
    a,p=s.split('/'); a=list(map(int,a.split(','))); rho,As,mm=map(int,p.split(','))
    nb,R,ln,zk,ns,_,nf,k0,d0,t0,g0,kk,d1,t1,g1=a
    n=t0<<d0; k=nf<<kk; D=k-1; q=2**192
    ok=lambda A,n,t,g:((A-1)**t*q+t*n**t)*2**132<=2**g*n**t*q
    lo,hi=1,n
    while hi-lo>1:
        md=(lo+hi)//2
        if ok(md,n,t0,g0): lo=md
        else: hi=md
    A=lo
    L=(n*(A-D))//(A*A-n*D) if A*A>n*D else None
    best=None
    if L is not None:
      for m in list(range(1,400))+list(range(400,6000,7)):
        for B in (m*A//D, m*A//D-1):
            if B<0: continue
            c=6*(B+1)*m*A-3*n*m*(m+1)-3*D*B*(B+1)
            if c<=0: continue
            r=n*m+3*m*A*B*(B+1)-D*B*(B+1)*(2*B+1)-n*m**3
            H=max(r//c,B,m)
            if not cert(n,D,A,m,B,H): H+=1
            if cert(n,D,A,m,B,H):
                b=bound(n,D,A,B,H)
                if best is None or b<best[0]: best=(b,m,B,H)
    n1=t1<<d1; r=rho-1; mu=2**mm; k2=nf+3*mu-1; M=max(As,k2+r); w=3<<kk
    sd=log2(2**64/w)*rho+log2(comb(As-rho,nf+r))-log2(comb(n1,nf+2*r+1))
    m1=nb+8-k0-kk; mp=max(lg(max(nf+rho-1,k2)),m1)
    print(s,'n',n,'k',k,'A',A,'sqrt',isqrt(n*D),'L',L,'mca',best,'fold bits %.2f'%(192-log2(best[0]+2*L)) if best else None,'ring bits %.2f'%(192-31-log2(L)),'q1 %.3f'%(g1-t1*log2((M-1)/n1)),ok(M,n1,t1,g1),'seed %.2f'%sd,'As ok',nf+3*r+1<=As,'mh',m1-mm,'mq',mp-mm,'li',lg(w),'H',nf//mu, nf+r+1<=2**mp,'N0',(g0+t0*d0+63)//64,'N1',(g1+t1*d1+63)//64)
