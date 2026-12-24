# The thresholds of Theorem 9 in exact integers (K is the page's Gamma, and (w,u) its size (a,b)),
# then the constant term fl ('floor'), the oracle terms and the key terms of Theorems 13 and 15.
from fractions import Fraction as Fr
from math import log2,comb
B=3471
def eps(w,u):
    P=15*comb(2**18+w+512*u,2);return max(Fr(comb(P+1,2)*576,2**256),Fr(P+19*2**64,2**198),Fr(1,2**128))
nx=lambda l,w,u:(w+4**(l-5)*2**l+u*2**(l-1),u) if l>=5 else (w,u+2**l+(u*2**(l-1) if l else 0))
s0=lambda w,u:max((B*(w+u)+200)//8+1,768*(int(eps(w,u)*2**128)+1))
s1=lambda w,u:(B*(w+u)+200)//56+6
K=lambda j,w,u:0 if j==0 else s0(w,u)+s1(w,u)*(K(j-1,*nx(4,w,u))+K(j-1,*nx(9,w,u)))
for l in range(10):
    c=nx(l,0,0);print(l,c,'s0',s0(*c),'s1',s1(*c),'nx4',nx(4,*c),'nx9',nx(9,*c),'K1',K(1,*nx(4,*c)),K(1,*nx(9,*c)),'log eps',round(log2(max(eps(*nx(4,*c)),eps(*nx(9,*c)))),2),'log mK',round(log2(2**(9-l)*K(2,*c)),2))
print('log wildcards %.2f pairs %.2f round errors: first %.2f second %.2f fifth %.2f'%(log2(3840*6)+3456,log2(15*comb(2**18,2)),log2(Fr(comb(15*comb(2**18,2)+1,2)*576,2**256)),log2(19)-134,log2(18)-135))
U,q,q1=2.**30,2.**94,2.**64;M=2*q/2**36+256
fl=q*q1/2**293+3*U*U/2**256+2**-164
print('log small floor terms %.2f floor %.9f'%(log2(75*q*M*M/2**384+q*q/2**356+q*q/2**470+2**-220+90/2**200+348/2**256),log2(fl)))
lin=lambda Q:Q**3/24/2**549+(3*U+q)/2**256+2**-192+2.01*q/2**292+(Q*M/2+75*q*M)/2**384
print('log small terms per query at Q=2^128 %.2f'%log2(lin(2.**128)))
o=lambda Q:Q/2**128+Q*Q/2**257+Q**3/6/2**384
f=lambda Q:o(Q)+Q/2**161+fl
g=lambda T:(2.6*T/2**96+(6.01*T*T/2**128+fl)**.5)**2
def bits(f,lo,hi):
    for _ in range(60):
        x=(lo+hi)/2
        if f(2**x)>1:hi=x
        else:lo=x
    return lo
print('oracle terms: classical bits %.2f, value at 2^127.4 %.2f, quantum bits %.2f, amplitude constant %.2f'%(bits(f,60,128),f(2**127.4),bits(g,30,63),(4*(U/2**256)**.5+4.1*(q/2**292)**.5+2/2**96)*2**96))
print('zero-free fraction: union bound %.4f, independent bytes %.4f'%(1-10*(1-(255/256)**16),(255/256)**160))
# Key terms: the bits that our reduction guarantees if inverting in time t has advantage c*t/2^128
# (quantum: gates times depth over 2^128, as for Grover search). Simulating a signature costs 2^8.
for p in(.39,.535):
    for c in(1,2):print('p',p,'c',c,'key term: one key %.2f, 2^30 keys %.2f; one key with oracle terms %.2f; void above log q %.2f'%(128-log2(c/p),98-log2(c/p),bits(lambda Q:o(Q)+c*Q/p/2**128,100,128),98-log2(c/p)-8))
    print('p',p,'quantum key term: table reads charged %.2f; free %.2f (one key) %.2f (2^30 keys)'%((128+log2(p)-72)/2,(128+log2(p))/3,(98+log2(p))/3))
p=(255/256)**448
print('Rijndael-256, p %.3f, 2^30 keys, 2^94 signatures, table reads charged: quantum key term %.2f'%(p,(256-30+log2(p)-102)/2))
