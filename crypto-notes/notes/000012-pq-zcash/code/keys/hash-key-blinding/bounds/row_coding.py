# Bits that cited proximity bounds give for the row, and the size of the form with several mask polynomials (after 2025/1085).
import json,os
from math import log2,sqrt,ceil,isqrt,comb
def Eord(D,A,n,B,H,l,L): return (2*B-1)*H+(n-L+1)/(A-L+1)*(l*B+H*(1+(2*D-1)*(2*B-1)+2*max(B-2*D-1,0)))+l*(n-L)*B   # after 2026/2056
def line(n,N,A):   # bad challenges on a line, after 2026/2056
    D=N-1; s=sqrt(D/n); e=A/n-s
    if e<=0: return None
    t=max(ceil(s/(2*e)),3)+.5; return Eord(D,A,n,ceil(t/s)-1,ceil(t*t/(3*D/n))-1,1,D+1)
Jn=lambda n,k,A: n*(A-k+1)//(A*A-n*(k-1))
# best agreement threshold: (bits, A, list size). gf: ground bits of the coin; mul: degree of the combination in its coins (2 for the last one, w+2 for a seed pair); ex: bad values from the list
def bal(n,k,t,gq,gf,mul,ex):
    lo,hi=isqrt(n*(k-1))+1,n-1; b=(0,)
    while hi-lo>1:
        A=(lo+hi)//2; e=line(n,k,A); s=gf+128-log2(mul*e+ex(Jn(n,k,A))) if e else 0; p=gq+t*log2(n/(A-1)); b=max(b,(min(s,p),A,Jn(n,k,A)))
        if s<p: lo=A
        else: hi=A
    return b
lg=lambda x:(x-1).bit_length()
def qbits(a,t,d):
  q,r=divmod(a,t); return t*d-(t-r)*log2(q)-r*log2(q+1)
def bits(d,t,w,m,rho,eta,gq):  # best agreement threshold A: (min, seeds, queries, A)
  k=m+t+1;dl=rho-1;N=t<<d;c=rho*eta*(128-log2(w+2))-log2(comb(N,k+2*dl+1))
  return max((min(e,q),e,q,A) for A in range(k+3*dl+1,k+3*dl+60) for e,q in [(c+log2(comb(A-dl-1,k+dl)),qbits(A-1,t,d)+gq)])
def size(j,d,t,w,m,rho,eta):  # bytes of the row on binary trees
  nu=6+lg(-(-j['NR']//64));k=m+t+1
  return 268+16*eta*(k+rho-1)+36*(nu+13+lg(w))+16*k+t*(16*w+16+32*d)
# given shapes (d,t,w,m,rho,gq), x ground bits a coin
for nm,(d,t,w,m,rho,gq),x in (('Keccak d5',(5,34,5,41,5,9),4),('BLAKE3 d6',(6,28,5,41,5,8),4),('BLAKE3 d7',(7,24,4,49,6,10),4)):
    n=t<<d;k=t+1+m;a=bal(n,k,t,gq,x+1,2,lambda L:3*L);y=bal(n,k+rho-1,t,gq,0,w+2,lambda L:0);J=[isqrt(n*D) for D in(k+rho-2,k-1)]
    print(nm,'by folds %.1f by seeds %.1f unique decoding %.1f; target %d, rest %.1f-%.1f;'%(a[0],y[0],gq+t*log2(n/((n+k+1)//2-1)),128+x,128+x-a[0],128+x-y[0]),'last coin at Johnson agreement',', '.join('%d: %.2f'%(A,gq+t*log2(n/A)) for A in J))
j=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../row/prog/blind.json')))
def call(d,t,w,m,rho,eta,per):  # verifier calls: columns, paths, clear words
    k=m+t+1;sym=w+2+eta;wd=eta*(k+rho-1)+k+71
    return (t*(ceil(sym/4)+d)+ceil(wd/4)+35+t//2+8) if per==4 else (t*(ceil(sym/8)+ceil(d/2))+ceil(wd/8)+35+t//4+4)
def plain(d,t,w,m,eta,gq):  # plain union bound: all (k+1)-sets, no ratio; queries unstratified at agreement k
    k=m+t+1;N=t<<d;return min(eta*(128-log2(w+2))-log2(comb(N,k+1)),gq+t*log2(N/k))
# shortest shape that meets the target: (bytes, verifier calls, column calls, shape)
for nm,d,w,m,tg,per in(('BLAKE3',6,5,41,132,4),('BLAKE3',7,4,49,132,4),('Keccak',5,5,41,132,8),('Keccak',5,5,41,134,8)):
  for pin in(1,0):
    o=[]
    for t in range(20,50):
      for gq in range(3,11):
        r=next((r for r in range(2,16) if (bits(d,t,w,m,r,1,gq)[0] if pin else plain(d,t,w,m,r,gq))>=tg),0)
        if r:s=(d,t,w,m)+((r,1) if pin else(1,r))+(gq,);by=size(j,*s[:6])+(per==8)*t*(16*(1+s[5])+32*(3*ceil(d/2)-d-(d&1)*2));o.append((by,call(*s[:6],per),(t<<d)*ceil((w+2+s[5])/per),s));break
    print(nm,tg,'polynomial multipliers' if pin else 'mask polynomials',min(o))
