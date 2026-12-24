# log2 of the probability bound that an eq table in b challenges does not span GF(2^q) over GF(2); columns q, b, bound.
from fractions import Fraction as Fr
from math import log2
print('q, b, log2 of the bound')
for q in (192,320):
    f=[Fr(0) if v==q else Fr(1) for v in range(q+1)]
    for b in range(1,11):
        g=[Fr(0)]*(q+1)
        for v in range(1,q):
            top=min(2*v,q); s=f[top]+f[v]/2**q
            for w in range(v,top):
                p=min(Fr(1),Fr(2**(2*v),2**q*(2**(2*v-w)-1)),Fr(2**(2*(q-v)),2**q*(2**(q-w)-1)))
                s+=p*f[w]
            s=min(Fr(1),s); g[v]=Fr(-(-s.numerator*2**700//s.denominator),2**700)
        f=g; print(q, b, log2(f[1].numerator)-log2(f[1].denominator))
