# upload.py: bytes and verifier calls of the flat design's seven-round wallet proof, for B circuit blocks, ct bytes of ciphertext and po bytes of other ports.
# The round errors 119.46, 113.2 and 110.95 bits are those of the ledger's set W (quantum-ledger-reductions-set, S13, which rounds them down).
# Multipliers are in three variables, with exponents on the index bits.
# The signer's blocks and ciphertext bytes are inputs. sets.py counts the blocks of the hash signers, and R13 is laid out in one; for ML-DSA they are those of systems/flat-ledger-theorems-details/mldsa-rows.
from math import *; from functools import lru_cache
lC=lambda n,j:(lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1))/log(2)
def deg(M): b=ceil(log2(M)); return sum(2**((b+i)//3)-1 for i in range(3))
@lru_cache(None)
def least_m(mu,t,l,s,d,k0=1664):
    k=k0*mu;A=int(l*2**(-110.9501/t))+1
    m=next((m for m in range(1,(A-k)//3+1) if (m+1)*(16*s-log2(d+1))-lC(l,k+2*m+1)+lC(A-m-1,k+m)>=119.46),None)
    return m if m and A>=k+128*mu+m and 128-log2(k0+16*m)>=113.195 else None
def body(B,ct,po,mu,s,t,w,m3,k0=1664):
    k=k0*mu;wide=ceil(136/(mu-1));Mc=512*B//mu;m=least_m(mu,t,t*w,s,deg(Mc+64*ceil((wide+18+s)/64)))
    if not m: return None
    ms=[64,32,m3];lv=ceil(log2(w));msg=[32+po+ct+64*t,2*s*(k+m)]+[16*(5*x-4) for x in ms]+[16*k0+16*sum(x-1 for x in ms),2*(k+128*mu)]
    c0=32+2*(wide+2+s);calls=sum((y+(64 if i else 0))//136+1 for i,y in enumerate(msg))+t*(ceil(c0/128)+ceil(Mc/64)+lv)+5
    return sum(msg)-64*t+28+t*(c0+2*Mc+64*lv),calls,mu,s,t
def best(B,ct,po=1088,tuned=0):   # tuned = 0: mu 8, 32-bit multipliers, last round padded to a power of two; 1: best mu, width and exact last round
    m3=4*B+1 if tuned or B>31 else max(64,1<<(4*B).bit_length())
    return min(x for mu in((8,4,2) if tuned else (8,)) for s in((2,3) if tuned else (2,)) for t in range(20,72) for w in{8*(8192//t),1024,2048} if 40000<=w*t<=65536 for x in[body(B,ct,po,mu,s,t,w,m3)] if x)
def cells(b,ct,po=1088): return ' '.join('%.1f/%.1f'%(best(b+K//32,ct,po)[0]/1e3,best(b+K//32,ct,po,1)[0]/1e3) for K in(128,256,512))
if __name__=='__main__':
    print('set, signer blocks; KB at mu 8 / tuned for 128, 256, 512 eras; calls at 256')
    for nm,b,ct,po in(('128f',13,17088,1088),('128s',5,7856,1088),('ML-DSA-44',1,2464,1088),('ML-DSA-65',2,3440,1088),('ML-DSA-87',2,4800,1088),('All 20',3,28224,1088),('P0',2,23808,1088),('SE',2,896,1088),('S0',2,18384,1088),('R13',1,17600,1088),('S18',3,23040,1088),('S18x11',2,20000,1088),('A18',2,21680,1088),('F21',3,28240,1088),('S0 with Z',2,32,1024),('R13 with Z',1,32,1024)): print(nm,b,cells(b,ct,po),best(b+8,ct,po)[1])
