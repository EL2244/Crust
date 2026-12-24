# Calls of FIPS 205 Verify; worst case, pooled tape, staircase (digits uniform and independent: ideal-model count)
import numpy as np, math, sys
S={'128f':(16,66,22,6,33,34),'128s':(16,63,7,12,14,30),'192f':(24,66,22,8,33,42),'192s':(24,63,7,14,17,39),'256f':(32,68,17,9,35,49)}
def powc(p,d):
    o=np.array([1.0])
    for _ in range(d): o=np.convolve(o,p)
    return o
def tail(p): return np.concatenate([np.cumsum(p[::-1])[::-1][1:],[0]])  # P(X>i)
def cs(c): return [c>>8&15,c>>4&15,c&15]
def layer(l1,s):  # law of #(len>=s) over the routed chains (all but the top checksum digit)
    m=np.zeros((l1+1,15*l1+1)); m[0,0]=1
    for _ in range(l1):
        n=np.zeros_like(m)
        for L in range(16):
            a=int(L>=s); n[a:,L:]+=m[:l1+1-a,:15*l1+1-L]/16
        m=n
    o=np.zeros(l1+3)
    for c in range(15*l1+1):
        k=sum(15-x>=s for x in cs(c)[1:]); o[k:k+l1+1]+=m[:,c]
    return o
def stair(nm,eps,step=2):
    n,h,d,a,k,m=S[nm]; l1=2*n; T=[tail(powc(layer(l1,s),d)) for s in range(1,16)]; tot=d*(l1+2)
    lo,hi=-200.,0.
    for _ in range(50):
        x=(lo+hi)/2; N=[tot]+[min(tot,next(i for i in range(0,len(t)+2,step) if i>=len(t)-step or t[i]-t[i+step]<=2**x and t[i]<.3)) for t in T[1:]]
        e=sum(t[i] for t,i in zip(T,N))
        if e<=eps: lo=x;B=(N,e)
        else: hi=x
    return B
if __name__=='__main__':
  for nm,(n,h,d,a,k,m) in S.items():
    l1=2*n; ln=l1+3; p=powc(np.ones(16)/16,l1); q=np.zeros(15*ln+1)
    for c,x in enumerate(p): q[c+sum(15-y for y in cs(c))]+=x
    w=max(i for i,x in enumerate(q) if x>0); t=tail(powc(q,d)); mean=d*sum(i*x for i,x in enumerate(q))
    H=k*a+h; b=lambda x,B,p:-(-(x+p)//B)
    if n==16: g=(k+H+b(22+k*n,64,9)+d*b(22+ln*n,64,9)+1+2+2+(m>32),0)
    else: g=(k+1,H+b(22+k*n,128,17)+d*b(22+ln*n,128,17)+1+b(3*n+40,128,17)+b(2*n+68,128,17))
    gk=k+H+b(n+32+k*n,136,1)+d*b(n+32+ln*n,136,1)+b(3*n+40,136,1)
    print(nm,'sig',n*(1+k*(1+a)+h+d*ln),'chains',d*ln,'fixed',15*d*ln,'worst',w*d,'mean %.0f'%mean,'other sha256,sha512',g,'keccak',gk)
    for e in (4,10,20,30,40,64):
        N,x=stair(nm,2.**-e); print('  2^-%d tape'%e,next(i for i,y in enumerate(t) if y<=2.**-e),'stair',sum(N)+15*d,N if e in(20,30) else '')
