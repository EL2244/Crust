# signer_searched.py: set A18 by stock TurboSHAKE256 calls (slow; the reference). seed = K1 32 | K2 32 | P 32; vk = P | root (50 B)
import signer_plain as sg; from signer_plain import *
sg.F=F=lambda A,w,x,y=b'':H(A+x.ljust(24,b'\0')+A+y.ljust(24,b'\0'),w,18)
T=lambda A,w,d,n:H((A+le(w)+d).ljust(136*n-8,b'\0'),w>>44<<44,18)
sec=lambda sd,A,w,i:H((sd[:32]+A[32:]).ljust(128,b'\0'),w|i//5,128)[i%5*24:][:18]
def dg(y): v=int.from_bytes(y,'little'); d=[v>>2*i&3 for i in range(70)]; return sum(d)==105 and v>>140==0 and d
def lay(sd,l,t,k):
    A=sd[64:]+le(t); sk=lambda k,c:sec(sd,A,W(5,l,k),c); L=[T(A,W(1,l,j),b''.join(ch(A,l,j,c,sk(j,c),0,3) for c in range(70)),10) for j in range(32)]
    r=[tree(A,L[o:o+16],W(2,l,0),o,k&15) for o in(0,16)]; return A,sk,lambda c:F(A,W(2,l,0,5,c),r[0][0],r[1][0]),r[k>>4][1]+r[1-(k>>4)][0]
pub=lambda sd:sd[64:]+lay(sd,NL-1,0,0)[2](0)
def sign(sd,vk,m):
    R=H((sd[32:64]+vk[32:50]+m).ljust(128,b'\0'),8<<44,32); D=H(vk.ljust(64,b'\0')+R+m,7<<44,64); I=int.from_bytes(D[32:],'little')%2**65; k=I&31; A=sd[64:]+le(I>>5); r=s=b''
    for t in range(FK): sk=[sec(sd,A,W(6,0,k),t<<8|j) for j in range(256)]; x,p=tree(A,[F(A,W(3,0,k,0,t<<8|j),sk[j]) for j in range(256)],W(3,0,k),t<<8,D[t]); s+=sk[D[t]]+p; r+=x
    x=T(A,W(4,0,k),r,4); y=lambda c:F(A,W(9,0,k,0,c),x)
    for l in range(NL): c=next(c for c in range(1<<24) if dg(y(c))); d=dg(y(c)); R+=le(c,3); k=I>>5*l&31; A,sk,y,p=lay(sd,l,I>>5*l+5,k); s+=b''.join(ch(A,l,k,c,sk(k,c),0,a) for c,a in enumerate(d))+p
    return R+bytes(9)+s
