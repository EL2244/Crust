# Hypertrees of WOTS+C and FORS+C, counted in the same unit as the ladders (one compression: 4 labels per block, chaining value in key slot, 4-ary trees, 4 secrets per PRF call; 3.76 for the ladders below).
# Mode 'plain' is the WOTS+C encoding, and 'tsl' is the top-layer encoding of Khovratovich, Kudinov and Wagner (ePrint 2025/889).
# A line of output has log2 of the messages, the signing and setup budgets, the mode, and the best set found:
# (calls to verify, calls to sign, one-time parameters, top height, other heights, total height, FORS+C parameters).
from math import log2, lgamma, log, ceil
def ls(x):
    m=max(x);return m+log2(sum(2**(y-m) for y in x))
def cnt(v,w):
    p=[1]
    for _ in range(v):
        q=[0]*(len(p)+w-1)
        for i,a in enumerate(p):
            for k in range(w): q[i+k]+=a
        p=q
    return p
ots=[]
for mode in('plain','tsl'):
  for w in(2,3,4,8,16):
    for v in range(30,200,1):
        if mode=='plain':
            if w==3 or v*log2(w)>128: continue
        if v*(w-1)>600: continue
        p=cnt(v,w)
        for d in range(len(p)//2+1):
            tr=2**128/p[d]
            if tr<=4096:
                rows=d+ceil((v-1)/4)+1   # chain steps, key compression, message hash with counter
                calls=v*(w-1)+ceil((v-1)/4)+ceil(v/4)
                ots.append((mode,w,v,d,rows,calls,max(tr,1)))
                if tr<64: break
def fors(H,lq=64):
    lam=2.**(lq-H);R=range(1,int(lam*8+80));lp={r:(-lam+r*log(lam)-lgamma(r+1))/log(2) for r in R};o=[]
    for a in range(4,15):
      for g in(8,10):
        for k in range(5,90):
            if g-ls([lp[r]+k*log2(1-(1-2.**-a)**r) for r in R])>=128:
                s=(a+1)//2; nodes=sum(2**max(0,a-2*j) for j in range(s+1)); dg=ceil((g+H+k*a)/512)
                o.append((k*(1+s)+ceil((k-1)/4)+dg,k*(nodes+2**a/4)+2**g,a,k,g));break
    return o
lq=64
F={H:fors(H,lq) for H in range(lq-8,lq+7)}
for S,K in((105e3,231e3),(138e3,231e3)):
 for mode in('plain','tsl'):
   best=None
   cand=[o for o in ots if o[0]==mode]
   cand=[o for o in cand if not any(p[4]<=o[4] and p[5]<=o[5] and p[6]<=o[6] and p!=o and (p[4],p[5],p[6])!=(o[4],o[5],o[6]) for p in cand)]
   for o in cand:
       h0=int(log2(K/(o[5]+.34)))
       for H in F:
           for n in range(4,16):
             for n6 in range(n+1):
              for base in (3,4,5,6,7):
               hs=[base+1]*n6+[base]*(n-n6)
               if sum(hs)+h0!=H: continue
               sg=sum(2**h*(o[5]+.34) for h in hs)+o[5]+(n+1)*o[6]; rw=(n+1)*o[4]+sum((h+1)//2 for h in hs)+(h0+1)//2
               for f in F[H]:
                   if sg+f[1]<=S and (best is None or rw+f[0]<best[0]): best=(rw+f[0],round(sg+f[1]),o,h0,hs,H,f)
   print(lq,S,K,mode,best,flush=True)
# ladder scheme at smaller budgets
lP=lambda r,L,w:min(0,log2(r)-2*w+(L-w)*log2(.25+.75*(r-1)/4**w))
for lq in(24,32,40):
  best=None
  for n in range(0,12):
   for base in(4,5,6,7,8):
    for n6 in range(n+1):
     hs=[base+1]*n6+[base]*(n-n6);H=10+sum(hs);lam=2.**(lq-H)
     if not 2**-4<=lam<=64: continue
     R=range(1,int(lam*8+80));lp={r:(-lam+r*log(lam)-lgamma(r+1))/log(2) for r in R}
     for w in(3,4):
      for L in range(58,110):
        mu=ls([lp[r]+lP(r,L,w) for r in R]);
        if 8-mu-30>=128:
            if 8+H+2*L<=256:
                sg=sum(2**h*225.3 for h in hs)+225+752*(n+1)+4**w*(L-3)*1.27+1000; rw=2+L+53+sum(48+(h+1)//2 for h in hs)
                if sg<=110e3 and(best is None or rw<best[0]):best=(rw,sg,hs,w,L)
            break
  print('ladder, union bound over 2^30 keys',lq,best,flush=True)
