# The bound of Theorem E in bits, and the round errors, bytes and hash calls of the short batch proof.
# Bits are log2 T where the bound reaches 1/2, with Q = T. The two exponentially small terms of the bound are left out.
from math import comb, log2, e
ep=[201.5,128-log2(1671),128-log2(64*93+512+188),-16*log2(860/65536)];b=[0,0,0,16];l=65536  # the wallet proof's round errors (in bits), grinding bits and columns
def bits(K,n,n0,rh,b0=20,eps=112.95,f=5,x=0):
    """(bits, K, log W_K, log C/QT, log extractor time/QT, bits with 256-bit hashes in the statement);
    f is the factor in C; with x, T is 2^x times Q, and bits are log2 Q"""
    k=K+1; Wk=log2(k/e)+256*(1-1/k)-1-1/k if K>1 else 126.5; W2=254.5; iw=2**-Wk+2**-W2
    M=4*n0;M1=6*(K*l+1);c=f*n*M*2.**-b0
    lin=5*2**-eps+4*K*sum(2**-(u+y) for u,y in zip(ep,b))
    q=1.5*2.**-224+4*2.**-256+2.**x*(4*((M+8)*2.**-b0+128*rh)*2**-W2+(c+M1*(4+c))*2**-W2+2*(c+16*k*(4+c))*2**-Wk+8*(2*c+4+24*K*(4*sum(2.**-y for y in b[1:])+3*c))*iw)
    Q=(-lin+(lin*lin+2*q)**.5)/(2*q)
    ext=log2((M1+1)*(c+5))
    return round(log2(Q),2),K,round(Wk,1),round(log2(c),2),round(ext,1),round((126.5-1-ext-x)/2,1)
print('columns: bits, K, log W_K, log C/QT, log extractor time/QT, bits with 256-bit hashes in the statement')
for n,n0 in((1024,229376),(4096,917504)):
  for rh in(25,49):
    for K in (1,11,15): print('n',n,'hidden words',rh,bits(K,n,n0,rh))
  for K in (1,15): print('n',n,'first coin ground 24 bits',bits(K,n,n0,25,24))
for K in (1,11,15): print('long proof, no inner fork',bits(K,1024,229376,25,99,130.3))
for K in (1,15): print('n 1024 with the factor 5 in C set to 1 (hypothetical)',bits(K,1024,229376,25,f=1))
for n,n0 in((1024,229376),(4096,917504)):
  for K in (1,15): print('n',n,'in the time of the attacker, with T = 2^10 Q',bits(K,n,n0,25,x=10))
k,rho,N=1024,326,65536;r=rho-1;top=comb(N,k+2*r+1)
a=k+2*r+1
while top*2**113>2**(32*rho)*comb(a-rho,k+r):a+=1
print('outer: A* %d, pin %.2f, positions %.2f, zeta %.2f, degree bound %d'%(a,32*rho-log2(top)+log2(comb(a-rho,k+r)),22-18*log2((a-1)/18)+14*12+4*11,128-log2(32+r),k+224+r))
for rate,nn,t,g in((.5,229376,224,3),(.125,28672,112,0),(.5,917504,224,5),(.125,57344,112,1)):print('inner level with %d leaves: positions %.2f, folds %.2f'%(nn,-t*log2((1+rate)/2+1/nn)+20,128-log2(nn+2)+g))
print('bytes: outer root and pin %d, outer opening %d, inner layer %d, inner opening %d'%(28+4*(k+r),18*1184+212*28+2*(1248-8)+496+240+480+4,16*(7+30+20+2+1)+128,16*(31+12+4+10)+128+40))
print('outer calls',224*6+224*8//17+1+112*4+112*8//17+1+7168//17+1+12*(762//17+1)+12*(508//17+1)+2240+896)
print('outer decoder, log2 of products in B: finding S %.1f, 592 A0^2 %.1f; log2 of queries for a batch %.1f'%(log2(2*592*N*16/2),log2(592*(k+2*r+1)**2),log2(2**22+3*2**20+N*(1184//64+1)+N)))

# The term (608 K + 50) c Q T / W_K at n = 1024, for the honest parties alone and at quantum collision costs.
n, n0 = 1024, 229376
cq = 5 * n * 4 * n0  # an honest batch adds one first state, so C grows by 5 n M T
decoder = 2 * 592 * N * 16 / 2 + 592 * (k + 2 * r + 1) ** 2
wallets = n * (2**16 * 7 + 2 * (3 + 2**16))  # calls and queries, as in limits.py of the batching page
unit = decoder + wallets + 2**22 + 3 * 2**20 + N * (1184 // 64 + 1) + N
print(
    'honest batch of 1024, log2: adds %.1f to cQ and %.1f to T (outer decoder %.1f)'
    % (log2(cq), log2(unit), log2(decoder))
)
for years, rate in ((10, 10), (30, 100)):
    m = years * 365.25 * 86400 * rate / n
    print(
        '%d years at %d proofs per second, log2 of the term: %.1f at K = 1, %.1f at K = 15'
        % (years, rate, log2(658 * m * cq * m * unit) - 126.5, log2(9170 * m * cq * m * unit) - 241.5)
    )
for K in (1, 15):
    w = 128 * (1 - 1 / (2 ** (K + 1) - 1))  # Liu and Zhandry, as on the batching page
    ceiling = (w - 1 - log2((608 * K + 50) * (4 + cq / 2**20))) / 2
    print('quantum ceiling at K = %d: W = 2^%.1f, %.1f bits' % (K, w, ceiling))
print('quantum search for a lucky challenge, log2 of queries: %.1f' % (112.95 / 2))
