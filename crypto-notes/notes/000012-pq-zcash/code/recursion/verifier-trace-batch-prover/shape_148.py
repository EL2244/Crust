import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from certificates import *
# 148-bit shape for 2^17 blocks: least t per level at the given grinding
def least(N,d,g,l,mult,target=148):
    D=N-1
    for t in range(2,(65536>>d)+1):
        n=t<<d
        if n<1.2*N: continue
        A=isqrt(n*D)+1
        if Fr(A,n)**t/2**g>=Fr(999,1000*2**target): continue
        lo,hi=A,n
        while lo+1<hi:
            mid=(lo+hi)//2
            if Fr(mid-1,n)**t/2**g<Fr(999,1000*2**target): lo=mid
            else: hi=mid
        if lo*lo-n*D < n*D//2000: continue
        if lg(Fr(mult*cert(n,D,lo,l)[0],q))>target+.01: return t
t0,t1,t2,t3=least(26624,8,17,255,16),least(26624,8,15,1,1),least(1664,9,14,1,1),least(104,7,12,1,1)
print('queries per level',t0,t1,t2,t3)
shape('148 bits',3,2,21,[(0,8,t0,17),(4,8,t1,15),(4,9,t2,14),(4,7,t3,12)],512,148)
