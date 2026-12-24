# Charges of the rewinding read of the logged design.
import math
q=2.0**128
def So(p):   # largest s with s+ceil(s/32) <= p
    s=p*32//33
    while s+1+-(-(s+1)//32)<=p: s+=1
    while s+-(-s//32)>p: s-=1
    return s
def read(al,k1,k2,cz,cn):   # least charge over list lengths and shares of al, by coordinate search; cz weighs point collisions, cn draws
    ks=(k1,k2,k1*k2)
    def cost(ms,sh):
        ls=[max(k,math.ceil(k*m)) for k,m in zip(ks,ms)]
        ps=[l/(l-k+1) for l,k in zip(ls,ks)]
        nu=[max(6,math.ceil(.84*p/(s*al))+3) for p,s in zip(ps,sh)]
        return cz*sum(p*v*v for p,v in zip(ps,nu))/(2*q)+cn*sum(l*v for l,v in zip(ls,nu))
    x=[8,4,2,.05,.1]
    f=lambda x: cost(x[:3],(x[3],x[4],1-x[3]-x[4])) if x[3]>0 and x[4]>0 and x[3]+x[4]<1 and min(x[:3])>1 else 1e300
    best=f(x); st=1.6
    while st>1.004:
        imp=False
        for i in range(5):
            for m in (st,1/st):
                y=x[:]; y[i]=(y[i]-1)*m+1 if i<3 else y[i]*m
                c=f(y)
                if c<best: best,x,imp=c,y,True
        if not imp: st=st**.5
    return best
