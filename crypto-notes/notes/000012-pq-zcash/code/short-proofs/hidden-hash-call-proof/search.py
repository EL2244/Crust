# Candidate commitment parameters: the least modeled size with the errors of Lemma 1 ("pin") and of the queries at most 2^-128.
# The bytes count the commitment alone, with about the mean number of path nodes. shapes.txt fixes that number, and bits.py gives the errors.
from math import lgamma,log,log2
def lc(n,k): return (lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2) if 0<=k<=n else -1e9
def nodes(n,t):  # expected number of co-path nodes
    e=0;w=1
    while (n//16)%(2*w)==0:
        e+=(n/w)*(2**(lc(n-w,t)-lc(n,t))-2**(lc(n-2*w,t)-lc(n,t)));w*=2
    return e+n/w*2**(lc(n-w,t)-lc(n,t))
def best(kd,NC,n,g):
    b=None
    for s in range(1,5):
      for mu in (8,16):
        lo=int((128-g)/log2(n/kd))-6
        for t,dl in ((t,dl) for t in range(lo,200) for dl in (0,8,24,48)):
            k=(kd+t+16)&~15;ok=None
            for rho in range(int(lc(n,k)/(16*s)*.7),700):
                r=rho-1;A=k+2*r+1;As=max(A+dl,k+8*mu-1+r)
                if As>=n: break
                e=lc(n,A)-16*s*rho-lc(As-rho,k+r)
                if e<=-128: ok=(rho,As,e);break
            if not ok: continue
            rho,As,e=ok;q=lc(As-1,t)-lc(n,t)-g
            if q<=-128:
                T=int(nodes(n,t))-2
                by=96+2*s*(k+rho-1-t)+34*int(log2(mu))+16*k//mu+8+2*(k+8*mu-1-t)+t*(16*(NC-1)+2*s)+32*T
                if not b or by<b[0]: b=(by,n,kd,t,NC,s,rho,g,mu)
                break
    return b
print('bytes n kd queries cells s rho grind mu')
for kd,NC,n,g in ((668,16,2560,8),(452,16,2560,8),(506,16,3072,9),(690,17,6144,8),(1010,48,4096,12)): print(*best(kd,NC,n,g))
