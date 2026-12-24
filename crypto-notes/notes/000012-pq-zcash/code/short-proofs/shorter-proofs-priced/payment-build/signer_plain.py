# signer_plain.py: signer S0 by stock TurboSHAKE256 calls (slow; the reference). seed = SK 32 | prf 32 | P 32
import os
from Crypto.Hash import TurboSHAKE256 as TS
NL,FK=13,int(os.environ.get('FK',22)); le=lambda v,n=8:v.to_bytes(n,'little'); SS=int(os.environ.get('SS',16))
H=lambda d,w,n=16:TS.new(data=d+le(w,7),domain=0x1f).read(n)
W=lambda ty,l,k,h=0,i=0:ty<<44|l<<40|k<<32|h<<24|i
F=lambda A,w,x,y=bytes(16):H(x.ljust(24,b'\0')+A+y+bytes(8)+A,w,SS if w>>44>4 or w>>44==0 and w%4<2 else 16)
T=lambda A,w,d:H((A+le(w)+d).ljust(1216,b'\0'),w>>44<<44)
def sec(sd,A,w,i): c=(SS+7)//8*8; g=128//c; return H((sd[:32]+A[32:]).ljust(128,b'\0'),w|i//g,128)[i%g*c:][:SS]
ci=lambda c:c//10<<6|c%10<<2
def ch(A,l,k,c,x,a,b):
    for s in range(a,b): x=F(A,W(0,l,k,0,ci(c)|s),x)
    return x
def dg(x): v=int.from_bytes(x,'little'); d=[v>>2*i&3 for i in range(64)]; s=sum(3-y for y in d); return d+[s>>2*i&3 for i in range(4)]
def tree(A,L,w,o,i):      # root, path of leaf i; o = first index
    p=b''; h=0
    while len(L)>1: p+=L[i^1]; h+=1; o>>=1; i>>=1; L=[F(A,w|h<<24|o+j,L[2*j],L[2*j+1]) for j in range(len(L)//2)]
    return L[0],p
def lay(sd,l,t,k): A=sd[64:]+le(t); sk=lambda k,c:sec(sd,A,W(5,l,k),c); return A,sk,tree(A,[T(A,W(1,l,j),b''.join(ch(A,l,j,c,sk(j,c),0,3) for c in range(68))) for j in range(32)],W(2,l,0),0,k)
pub=lambda sd:sd[64:]+lay(sd,NL-1,0,0)[2][0]
def dig(R,vk,m): D=H(R+vk+m+bytes(16),7<<44,64); return D,int.from_bytes(D[32:],'little')%2**(5*NL)
def sign(sd,vk,m):
    s=H((sd[32:64]+vk[32:]+m).ljust(128,b'\0'),8<<44,32); D,I=dig(s,vk,m); k=I&31; A=sd[64:]+le(I>>5); r=b''
    for t in range(FK): sk=[sec(sd,A,W(6,0,k),t<<8|j) for j in range(256)]; x,p=tree(A,[F(A,W(3,0,k,0,t<<8|j),sk[j]) for j in range(256)],W(3,0,k),t<<8,D[t]); s+=sk[D[t]]+p; r+=x
    x=T(A,W(4,0,k),r)
    for l in range(NL): k=I>>5*l&31; A,sk,(y,p)=lay(sd,l,I>>5*l+5,k); s+=b''.join(ch(A,l,k,c,sk(k,c),0,d).ljust(SS,b'\0') for c,d in enumerate(dg(x)))+p; x=y
    return s
