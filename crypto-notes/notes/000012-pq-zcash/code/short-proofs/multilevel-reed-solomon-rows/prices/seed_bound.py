# seed_bound.py: exact check of the seed bound: eps <= (d2+1) d1 d2 c^(rho-1) max(c, w^rho) / Q^rho,
# c = max(2 N d2 n/(A-N+1), n w), under the integer interpolation count; rows are (n, N, A, w, rho) of the levels of seeded_levels.py; lgc = log2 c, once = log2((d2+1) d1 d2)
from math import comb, log2
def ok(n,N,A,w,kap,om,d1,d2):
    d0=N-1
    return d1*w<=d2 and sum(max(0,om*A-d0*j)*comb(d2-w*j+kap,kap) for j in range(d1+1))>n*(om*(om+1)//2)*comb(d2+kap,kap)
def best(n,N,A,w,rho,Qb=64):
    kap=2*rho; d0=N-1; res=None
    for om in range(1,120):
        full=(om*A-1)//d0
        if sum(om*A-d0*j for j in range(full+1))<=n*(om*(om+1)//2): continue
        for d1 in {full, full*19//20, full*9//10}:
            if sum(om*A-d0*j for j in range(d1+1))<=n*(om*(om+1)//2): continue
            lo,hi=d1*w-1,d1*w
            while not ok(n,N,A,w,kap,om,d1,hi): lo,hi=hi,hi*2
            while hi-lo>max(1,hi>>8):
                mid=(lo+hi)//2
                if ok(n,N,A,w,kap,om,d1,mid): hi=mid
                else: lo=mid
            d2=hi; c=max(-(-2*N*d2*n//(A-d0)),n*w)
            e=log2((d2+1)*d1*d2)+(rho-1)*log2(c)+max(log2(c),rho*log2(w))-Qb*rho
            if res is None or e<res[0]: res=(e,om,d1,d2,log2(c),log2((d2+1)*d1*d2))
        if res and om>res[1]+4: break
    return res
if __name__=='__main__':
    rows=[(2818048,55296,407254,32,12),(475136,1079,25729,54,8),(5636096,110592,814507,64,14),(851968,1131,32954,108,12)]
    for n,N,A,w,rho in rows:
        b=best(n,N,A,w,rho)
        r=next(r for r in range(2,30) if best(n,N,A,w,r)[0]<=-140)
        br=best(n,N,A,w,r)
        print(n,N,A,w,'rho',rho,'bits %.1f om %d d1 %d d2 %d lgc %.1f once %.1f'%((-b[0],)+b[1:]),'| least rho for 140:',r,'bits %.1f om %d d1 %d d2 %d lgc %.1f'%((-br[0],)+br[1:5]),flush=True)
    k,w,n,de=32768,50,45<<15,768
    for a in (1.14,1.07,1.04):
        A=int(a*(n*k)**.5)
        out=[]
        for r in range(3,30):
            b=best(n,k+de+r-1,A,w,r)
            if b and b[0]<=-132: out=(r,b); break
        print('A/sqrt(nk)',a,'least rho for 132:',out[0],'bits %.1f om %d d1 %d d2 %d'%((-out[1][0],)+out[1][1:4]),flush=True)
