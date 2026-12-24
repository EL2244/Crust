# Constants of the code and of the bound on two owners of one ciphertext (Lemma 1 in D.2 of the sealed-cell design).
from fractions import Fraction as R
from math import log2
from collections import Counter
from reference import *
lg=lambda x:log2(x.numerator)-log2(x.denominator)
c11=Counter(((l<<11)+q//2)//q%2048 for l in range(q)); c5=Counter(((l<<5)+q//2)//q%32 for l in range(q))
print('Cp is Compress to 11 bits',all(Cp(l)==((l<<11)+q//2)//q%2048 for l in range(q)),'| preimages',sorted(Counter(c11.values()).items()),'| f counts preimages at 5 bits',all(c5[v]==f(v) for v in range(32)))
B,eta=1<<192,R(0)
for i in range(256): eta+=R(M,B<<52); B=104*((B<<52)//M)
print('lg eta %.2f | lg least bound %.2f | lg greatest bound %.2f'%(lg(eta),log2(B),log2(bound([0]*256))))
z=(1<<192)-1
for i in range(256): z=105*(((z<<52)+(1<<52)-1)//M)+104
print('lg greatest state of Unc %.2f'%log2(z))
N={-2:R(1,16),-1:R(4,16),0:R(6,16),1:R(4,16),2:R(1,16)}; light=fixu=fixl=half=0
for c in range(q):
    U=Counter()
    for e,p in N.items(): U[Cp((c+e)%q)]+=p
    light=max(light,sum(p for u,p in U.items() if not heavy(u))); fixu=max(fixu,max(U.values()))
    fixl=max(fixl,max(p/2 if heavy(u) else p for u,p in U.items())); half=max(half,sum(p/2 if heavy(u) else p for u,p in U.items()))
print('over all centres, noise of width 2: light value',light,'| fixed u',fixu,'| fixed l',fixl,'| mean of 2^-heavy',half)
print('lg of the 1024th powers: u %.1f, l %.1f, mean %.1f'%tuple(1024*lg(x) for x in(fixu,fixl,half)))
p=R(1,2**256); zm=(1+R(1,2**202))/B
a=(2**896*p+2**640*2*p)*zm*(fixl**1024+p*half**1024)
two=R(2**1024,q**128)+2**64*R(3,8)**904
b=2**640*2*p*p*(fixu**1024+p*(p+two))
print('a pair of wallets, lg: distinct points %.1f, equal points %.1f, sum %.2f (two matrices, one randomness: %.1f)'%(lg(a),lg(b),lg(a+b),lg(two)))
print('a draw of the compressed uniform law is an encryption under one key: lg %.0f'%lg(R(2,q)**1024*R(105,q)**256*2**256))
k=lambda n,o:1+n//136+1+(o-1)//136      # Keccak-f calls of cSHAKE256, one for the customization block
b2=lambda n,o,key:-(-o//64)*(key+max(1-key,-(-n//128)))
print('added over plain, Keccak-f: lift coins',k(144,184),'| a whole filler takes',k(32,1736))
print('added over plain, BLAKE2b compressions: lift coins',b2(112,184,1),'| digest of y',b2(1688,32,0)-b2(1568,32,0),'| a whole filler takes',b2(0,1752,1))
print('bytes of working memory: word',2048+256+32,'| string 1688 | coins 184 | sum',2048+256+32+1688+184)
# The division of Möller and Granlund ends with a second correction. With B = 2^64 and k = B^2 - d floor((B^2-1)/d), the first remainder r and the low word q0 of
# the first product satisfy B r = hi k + lo (B-d) - B d + q0 d. If hi k + lo (B-d) < B d for all hi < d and lo < B, then r < q0 and r < d, and that correction does nothing.
B=1<<64; print('the second correction of the division is never needed for the three divisors',all((d-1)*(B*B-(B*B-1)//d*d)+(B-1)*(B-d)<B*d for d in(3329**5<<5,104<<57,105<<57)))
