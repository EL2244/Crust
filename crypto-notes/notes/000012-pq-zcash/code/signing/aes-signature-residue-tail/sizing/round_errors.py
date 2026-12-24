# per format: degrees, bits of the test round (G) and the opening round (J), rounded down, bytes, entropy of an unopened column
from math import log2,comb,perm,floor
for s in open('../reference/formats.txt'):
  rel,f,N,ht,k,j,tb,r,eta,sh,l,g1,g,cap,nz=map(int,s.split());m=k//8;e=k//j-1;d=k+l+e-1+tb;hb=(N-1).bit_length()
  ne,T=(31,4) if rel==1 else (100,3);npad=T+10+2*nz;rows=-(-(ne+npad)//m);n=rows+j;rs=1<<r.bit_length()
  if r:s_=d+2+2*r;ds=max(d+1+2*r,d+e+r);G=(r+1)*(128-log2(rs*n))-log2(comb(N,s_))-sh*s_+g1
  else:ds=d+e;G=16*eta-log2(comb(N,d+2))+g1
  J=hb*l+g-log2(perm(ds,l));ln=32+8*(sh>0)+2*eta*(d+r+1)+16*(npad+1)+2*j*(k+l+e+1)-16+7+3*(g1>0)+nz+2*rows*l+8*cap
  print(f,'d',d,'d*',ds,'G %.2f J %.2f'%(floor(100*G)/100,floor(100*J)/100),'len',ln,'rows',rows,'h*',16*(rows-(0 if tb else j)),'leaf B',2*(n+eta)+8*(sh>0),'R words',eta*(d+r+1)//4)
