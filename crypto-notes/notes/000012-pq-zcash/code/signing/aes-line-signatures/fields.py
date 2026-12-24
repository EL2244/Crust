# Field facts, and a sample of the fraction of AES-128 encryptions whose 160 S-box inputs are all nonzero.
import random
MK=(1<<64)|27
def pm(a,b):
    while a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
    return a
def mul(a,b,m):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    return pm(r,m)
km=lambda a,b:mul(a,b,MK)
# K: X^(2^64)=X and gcd(X^(2^32)+X, modulus)=1
a=2
for i in range(32):a=km(a,a)
x,y=MK,a^2
while y:x,y=y,pm(x,y)
for i in range(32):a=km(a,a)
print('X^64+X^4+X^3+X+1 irreducible',x==1 and a==2)
# E: z^2+z+c is irreducible over K exactly if c has trace 1
t,a=0,1<<61
for i in range(64):t^=a;a=km(a,a)
print('z^2+z+X^61 irreducible',t==1)
th=0x033ce8beddc8a656;p=[1]
for i in range(8):p.append(km(p[-1],th))
print('embedding: root of the AES polynomial',p[8]^p[4]^p[3]^p[1]^p[0]==0)
gm=lambda a,b:mul(a,b,0x11b)
inv=[0]+[next(b for b in range(256) if gm(a,b)==1) for a in range(1,256)]
SB=[0x63^v^(v<<1|v>>7)&255^(v<<2|v>>6)&255^(v<<3|v>>5)&255^(v<<4|v>>4)&255 for v in inv]
ev=lambda c,y:0 if not c else gm(c[0],y)^ev(c[1:],gm(y,y))
N,M=(0x35,0x8e,0x0e,1,1),(0xcd,0x70,0x4b,0x0a,0xcc)
print('N is a bijection',len({ev(N,y) for y in range(256)})==256,'and N(L(y)) = M(y)',all(ev(N,SB[inv[y]]^0x63)==ev(M,y) for y in range(256)))
X2=[gm(a,2) for a in range(256)]
def aes(k,s):  # returns the ciphertext and the ten S-box input states
    k=list(k);s=[a^b for a,b in zip(s,k)];tr=[];rc=1
    for r in range(10):
        tr.append(s);s=[SB[s[(i+4*(i%4))%16]] for i in range(16)]
        if r<9:s=[X2[s[i]]^X2[s[i&12|(i+1)&3]]^s[i&12|(i+1)&3]^s[i&12|(i+2)&3]^s[i&12|(i+3)&3] for i in range(16)]
        w=[SB[k[13]]^rc,SB[k[14]],SB[k[15]],SB[k[12]]];rc=X2[rc]
        for i in range(16):k[i]^=w[i] if i<4 else k[i-4]
        s=[a^b for a,b in zip(s,k)]
    return s,tr
print('AES test vector',bytes(aes(bytes.fromhex('2b7e151628aed2a6abf7158809cf4f3c'),bytes.fromhex('3243f6a8885a308d313198a2e0370734'))[0]).hex()=='3925841d02dc09fbdc118597196a0b32')
random.seed(1);n=4000;rb=lambda:[random.getrandbits(8) for _ in range(16)]
print('zero-free fraction in',n,'samples',sum(all(all(s) for s in aes(rb(),rb())[1]) for _ in range(n))/n)
