# Bytes of one clear prefix ask on a sorted 4-ary epoch tree. Random words at true sizes; tree shape exact; hashes counted.
# Yearly figures multiply by 102.7, the number of epochs in a year: 365 days / (4096 blocks * 75 s).
import numpy as np
def shape(m):
    mp=m//3; lam=0
    while not mp<4**(lam+1): lam+=1
    return mp,lam
def ask(z,w,b,R,rec=164):
    m=len(z); mp,lam=shape(m); p=R.integers(0,1<<b,w,dtype=np.uint64); sh=np.uint64(64-b)
    lo=np.searchsorted(z,p<<sh,'left'); hi=np.searchsorted(z,((p+np.uint64(1))<<sh)-np.uint64(1),'right')
    S=set()
    for a,c in zip(lo,hi): S|=set(range(int(a)//3,int(c)//3+1))   # gaps a..c (z_0=0), gap i lies in leaf i//3
    words=set()
    for l in S: words|=set(range(3*l,3*l+4))
    n=0; cur=S
    for l in range(lam):
        par={x//4 for x in cur}
        n+=sum(1 for q in par for k in range(4) if 4*q+k not in cur and (4*q+k)*4**l<=mp)
        cur=par
    return 32*len(words)+32*n+4*w+rec
R=np.random.default_rng(1)
print('rate words MB lam | row B | down B a file at w=1,2,8,16,32,128,512 (b=24) | MB a year, down and up (3w B), w=8,16,128,512 | b=12 one cell KB')
for rate in (.1,1,6.7,10,30,100):
    m=int(rate*75*4096*4); z=np.sort(R.integers(0,1<<63,m,dtype=np.uint64)*np.uint64(2))
    mp,lam=shape(m); d={w:np.mean([ask(z,w,24,R) for _ in range(200)]) for w in(1,2,8,16,32,128,512)}
    print(rate,m,round(m*32/1e6),lam,'|',128+96*lam,'|',[int(x) for x in d.values()],'|',[round(float(d[w]+3*w)*102.7/1e6,2) for w in(8,16,128,512)],'|',round(np.mean([ask(z,1,12,R) for _ in range(20)])/1e3,1), '| b=32 w=16',int(np.mean([ask(z,16,32,R) for _ in range(200)])))
