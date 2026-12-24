# Bits of one level (classical and quantum), hiding term, and classical sums over the levels, the batch level charged 3c^2 p/4 unless said
# Bits are rounded down.
from math import sqrt, log2, floor, expm1
dn=lambda x,k:'%.*f'%(k,floor(x*10**k)/10**k)
p=2.0**-256
def parts(q,c,nu,n,eps,d0=None,k=1,mu=1):
    Q=q+c; eta=k*Q*p; v=mu*n*p
    if d0 is None: d0=sqrt(32*nu)*min(Q,q+sqrt((q+1)*c))
    d1=4*q*sqrt(eta)+4.3*sqrt((q+1)*c*eta); d2=4*q*sqrt(v)+2.9*sqrt((q+1)*c*v)
    g=1+2*(d0+d1+sqrt(eta)); gp=g+4*d2+4*sqrt(v)
    return d0,d1,d2,d0+d1+g*(2*q+sqrt(c))*sqrt(eps),d0+d1+gp*(2*q+sqrt(c))*sqrt(eps)
def root(f,lo,hi):
    for _ in range(200):
        m=(lo+hi)/2
        if f(2.0**m)<1: lo=m
        else: hi=m
    return lo
e=2.0**-132
for nu,nm in ((0,'G'),(2.0**-264,'leaf'),(2.0**-248,'nu 2^-248')):
    print(nm,'classical',dn(root(lambda c:c*(e+nu)+c*c*p/2,1,140),2),
      'Phi',dn(root(lambda q:parts(q,2.0**80,nu,0,e)[3],1,90),3),
      'online n=2^40',dn(root(lambda q:(lambda t:t[0]+2*t[2]+t[4])(parts(q,2.0**80,nu,2.0**40,e)),1,90),3))
print('batch classical',dn(root(lambda c:c*(e+2.0**-248)+.75*c*c*p,1,140),2))
print('2 delta2',round(log2(2*parts(2.0**64,2.0**80,0,2.0**40,e)[2]),2),'batch',round(log2(2*parts(2.0**64,2.0**80,0,2.0**40,e,mu=2.0**27)[2]),2))
m,q,c,l=2.0**31,2.0**64,2.0**80,16
for d,(a,b) in enumerate(((1,1.0),(2,1.5),(3,2.25)),1):
    print('depth',d,dn(root(lambda c:a*c*e+b*c*c*p,1,140),2),'history',dn(root(lambda c:a*c*e+c*2.0**-140+(b+1)*c*c*p,1,140),2))
print('depth 3, batch level charged c^2 p/2',dn(root(lambda c:3*c*e+2*c*c*p,1,140),2),'history',dn(root(lambda c:3*c*e+c*2.0**-140+3*c*c*p,1,140),2))
print('delta_h',round(log2(2*(l+4)*m*sqrt(q*p)+4*q*sqrt(m*p)+sqrt((l+7)*m*c*p)),2))
print('leaf, two shapes',dn(root(lambda c:2*c*e+c*c*p,1,140),2),dn(root(lambda q:parts(q,2.0**80,2.0**-264,0,2*e,k=2)[3],1,90),3))
for d,(a,b) in enumerate(((1,1.0),(2,1.5),(3,2.25)),1):
    print('depth',d,'two shapes',dn(root(lambda c:(a+1)*c*e+(b+.5)*c*c*p,1,140),3),'with history',dn(root(lambda c:(a+1)*c*e+c*2.0**-140+(b+1.5)*c*c*p,1,140),3))
def full(q,c,calls):
    if calls: t=parts(q,c,2.0**-248,2.0**40,e); return t[0]+2*t[2]+t[4]
    Q=q+c; d0=sqrt(32*2.0**-248)*Q; d1=4*Q*sqrt(Q*p); v=2.0**40*p; d2=4*Q*sqrt(v)
    return 2*d0+2*d2+d1+(1+2*(d0+d1+sqrt(Q*p))+4*d2+4*sqrt(v))*(2*q+sqrt(c))*sqrt(e)
print('largest c at q=2^64: calls as queries, call terms',[dn(root(lambda c:full(2.0**64,c,k),60,130),2) for k in (0,1)])
print('log q c^2 at the limit',[(x,dn(x+2*root(lambda c:full(2.0**x,c,1),60,130),2)) for x in (0,10,20,40,60,64)])
# collision weights of the Lean proofs (TowerProofs in lean/shared/recursive-ledger): 5/6 for batch and leaves, 1/2 for top and child. Batch, leaves, then sums: three steps; with the child and one or two generic collision terms
print('Lean constants',dn(root(lambda c:c*e+5/6*c*c*p,1,140),2),dn(root(lambda c:2*c*e+5/6*c*c*p,1,140),2),[dn(root(lambda c:4*c*e+c*2.0**-140*h+(.5+5/3+.5*h+.5*k)*c*c*p,1,140),3) for h,k in ((0,0),(1,1),(1,2))])
print('Lean constant of the history proof',dn(root(lambda c:c*2.0**-140+c*c*p/2,1,140),2))
print('Lean bound against quantum queries (FinQ)',dn(root(lambda q:8*q*q*(e+q*p),1,90),3))
# Section 5: sizes at which Sigma_j and the birthday search reach 1/2 and 2^-20
for j in (1,2,3):
    S=lambda c:2.0**-132*j*c+2.0**-140*c+(j+3)*c*c*p/2+2.0**-200*c
    print('depth',j,'gap between Sigma_j and the birthday search at 1/2, 2^-20',['%.2f'%(root(lambda c:-expm1(-c*c*p/2)/b,1,140)-root(lambda c:S(c)/b,1,140)) for b in (.5,2.0**-20)])
